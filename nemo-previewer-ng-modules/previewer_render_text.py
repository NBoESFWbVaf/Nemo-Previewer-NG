#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_render_text.py – Version 1.28.5

Text renderers: plain text and source code, structured data
(JSON/YAML/XML/TOML), Markdown, e-mail, e-books, vCards and the font
waterfall preview.
"""

import os
import sys
import re
import atexit
import base64
import csv
import ctypes
import ctypes.util
import datetime
import hashlib
import html
import io
import json
import shutil
import sqlite3
import stat
import struct
import tarfile
import tempfile
import time
import zipfile
import zlib
import email
import math
import quopri
import urllib.parse
from email import policy
import xml.etree.ElementTree as ElementTree

import gi

gi.require_version('Gtk', '3.0')
gi.require_version('Gdk', '3.0')
gi.require_version('GdkPixbuf', '2.0')
gi.require_version('Pango', '1.0')

from gi.repository import Gtk, Gdk, GdkPixbuf, Gio, GLib, Pango

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from previewer_util import (
    _,
    dbg,
    MAX_TEXT_BYTES, MAX_TEXT_LINE_CHARS, MAX_IMAGE_HEIGHT,
    read_text_bounded,
    pick_icon, human_size,
    _zf_read_capped, _pixbuf_from_bytes,
    _xml_dtd_rejected,
    pack_hint,
    pack_meta_grid,
    META_SIZE_CSS_CLASS,
    center_window,
    cover_round_path,
    effective_text_font,
)

# --- Optional modules (missing ones just reduce the previews) ---

# PangoCairo + pycairo to pre-render the font waterfall with its own
# FRESH Pango font map – GTK's default map is built at startup.
HAVE_PANGOCAIRO = False
try:
    import cairo  # pycairo
    gi.require_version('PangoCairo', '1.0')
    from gi.repository import PangoCairo
    HAVE_PANGOCAIRO = True
except Exception as e:
    dbg("text/module-level: suppressed: %s" % e)

# F67: markdown-it-py – CommonMark/GFM engine for the Markdown
# preview (→ REF TXT-DOC-101). Pure Python; missing packages keep
# the built-in line parser below as the fallback.
HAVE_MDIT = False
try:
    from markdown_it import MarkdownIt
    from mdit_py_plugins.dollarmath import dollarmath_plugin
    from mdit_py_plugins.footnote import footnote_plugin
    from mdit_py_plugins.front_matter import front_matter_plugin
    HAVE_MDIT = True
except Exception as e:
    dbg("text/module-level: markdown-it-py missing (%s) - "
        "legacy Markdown parser stays" % e)

HAVE_LINKIFY = False
try:
    from linkify_it import LinkifyIt
    HAVE_LINKIFY = True
except Exception:
    pass

# Isolated import: a missing single plugin may not kill the whole
# engine (1.12.1 – definitions lists via the deflist plugin).
HAVE_DEFLIST = False
try:
    from mdit_py_plugins.deflist import deflist_plugin
    HAVE_DEFLIST = True
except Exception:
    pass

# F83: WebKit2 (GTK3, API 4.1) renders the Markdown preview as a
# real HTML document – a missing GIR keeps the Pango text
# approximation below (→ REF TXT-DOC-110).
HAVE_WEBKIT = False
try:
    gi.require_version('WebKit2', '4.1')
    from gi.repository import WebKit2
    HAVE_WEBKIT = True
except Exception as e:
    dbg("text/module-level: WebKit2 missing (%s) - Markdown "
        "preview stays Pango text" % e)

# 1.13.1 (B15, deploy feedback): VirtualBox guests hit a known
# WebKit2GTK rendering bug – the page paints once and scrolling
# never repaints (stale DMABUF frames). The switches force the
# classic painting path; setdefault keeps a user override possible.
if HAVE_WEBKIT:
    os.environ.setdefault("WEBKIT_DISABLE_DMABUF_RENDERER", "1")
    os.environ.setdefault("WEBKIT_DISABLE_COMPOSITING_MODE", "1")

# F83: Pygments colors the fenced code blocks in the HTML preview
# (optional – without it the blocks stay plain).
HAVE_PYGMENTS = False
try:
    from pygments import highlight as _pyg_highlight
    from pygments.lexers import get_lexer_by_name as _pyg_lexer
    from pygments.formatters import HtmlFormatter as _PygFormatter
    HAVE_PYGMENTS = True
except Exception as e:
    dbg("text/module-level: pygments missing (%s) - code blocks "
        "stay plain" % e)

# 1.27.0: optional TOML / YAML parsers for structured data preview.
# tomllib is in the Python 3.11+ standard library; tomli covers 3.8–3.10.
_TOML_MOD = None
try:
    import tomllib as _TOML_MOD
except Exception:
    try:
        import tomli as _TOML_MOD
    except Exception:
        _TOML_MOD = None

HAVE_YAML = False
_YAML_MOD = None
try:
    import yaml as _YAML_MOD
    HAVE_YAML = True
except Exception:
    _YAML_MOD = None

# Built once per process. The "gfm-like" preset needs linkify-it-py;
# without it the commonmark preset plus the built-in table and
# strikethrough rules cover the same ground minus link detection.
_MDIT = None
if HAVE_MDIT:
    try:
        if HAVE_LINKIFY:
            _MDIT = MarkdownIt("gfm-like")
        else:
            _MDIT = MarkdownIt("commonmark")
            _MDIT.enable(["table", "strikethrough"])
        _MDIT.use(front_matter_plugin)
        _MDIT.use(footnote_plugin)
        _MDIT.use(dollarmath_plugin)
        if HAVE_DEFLIST:
            _MDIT.use(deflist_plugin)
    except Exception as e:
        dbg("text/module-level: markdown-it init failed (%s) - "
            "legacy Markdown parser stays" % e)
        _MDIT = None

# 0.9.2 (audit "buffer overflow/OOM"): caps against decompression
# and decoding bombs – crafted files must never blow up Nemo.
# The .eml caps are GONE (user request: a big mail stays big) –
# the whole file is parsed (→ REF TXT-EML-ATT-1).
_VCARD_FILE_CAP = 8 * 1024 * 1024    # vCard: properties + base64 photo
_FB2_FILE_CAP = 8 * 1024 * 1024      # R11: FB2 read cap – the cover sits
                                     # as base64 in the file; oversized
                                     # FB2s get truncated and are then
                                     # not parsed at all

# --- Markdown -> Pango markup (preview quality, not a full parser) ---

# → REF TXT-DOC-1
def _pango_escape(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


_MD_BULLETS = ("\u2022", "\u25e6", "\u25aa")   # • ◦ ▪ per list level

# GFM tables: total budget in display columns – sized for the
# 300 px default panel (monospace); wide tables wrap inside cells.
_MD_TABLE_BUDGET = 44
_MD_TABLE_MIN = 4      # minimum width per column
_MD_TABLE_FIT = 24    # columns up to here preferably stay unwrapped


# P2: precompiled Markdown inline regexes (linear link URL pattern –
# zero nested-quantifier backtracking) with fast char guards.
_MD_RE_BS = re.compile(r"\\(\W)")
_MD_RE_BI_STAR = re.compile(r"\*\*\*(.+?)\*\*\*")
_MD_RE_BI_UND = re.compile(r"___(.+?)___")
_MD_RE_B_STAR = re.compile(r"\*\*(.+?)\*\*")
_MD_RE_B_UND = re.compile(r"__(.+?)__")
_MD_RE_I_STAR = re.compile(r"(?<!\w)\*([^*\n]+?)\*(?!\w)")
_MD_RE_I_UND = re.compile(r"(?<!\w)_([^_\n]+?)_(?!\w)")
_MD_RE_STRIKE = re.compile(r"~~(.+?)~~")
_MD_RE_CODE = re.compile(r"`([^`]+?)`")
_MD_RE_IMG = re.compile(
    r"!\[([^\]]*)\]\(([^()\s]+(?:\([^()\s]*\)[^()\s]*)*)\)")
_MD_RE_LINK = re.compile(
    r"\[([^\]]+)\]\(([^()\s]+(?:\([^()\s]*\)[^()\s]*)*)\)")
_MD_RE_AUTOLINK = re.compile(r"&lt;(https?://[^&\s]+)&gt;")

# → REF TXT-DOC-2
def _md_inline(t):
    # Backslash escapes first (CommonMark): \[ becomes [ – the
    # rest of this function runs on escaped text anyway.
    if "\\" in t:
        t = _MD_RE_BS.sub(r"\1", t)
    if "*" in t:
        if "***" in t:
            t = _MD_RE_BI_STAR.sub(r"<b><i>\1</i></b>", t)
        if "**" in t:
            t = _MD_RE_B_STAR.sub(r"<b>\1</b>", t)
        if "*" in t:
            t = _MD_RE_I_STAR.sub(r"<i>\1</i>", t)
    if "_" in t:
        if "___" in t:
            t = _MD_RE_BI_UND.sub(r"<b><i>\1</i></b>", t)
        if "__" in t:
            t = _MD_RE_B_UND.sub(r"<b>\1</b>", t)
        if "_" in t:
            t = _MD_RE_I_UND.sub(r"<i>\1</i>", t)
    if "~~" in t:
        t = _MD_RE_STRIKE.sub(r"<s>\1</s>", t)
    if "`" in t:
        t = _MD_RE_CODE.sub(r"<tt>\1</tt>", t)
    if "[" in t and "](" in t:
        if "![" in t:
            t = _MD_RE_IMG.sub(
                r"<span size='small'>[Image: \1]</span>", t)
        t = _MD_RE_LINK.sub(
            r"\1 <span size='small' foreground='grey'>\2</span>", t)
    if "&lt;http" in t:
        t = _MD_RE_AUTOLINK.sub(
            r"\1 <span size='small' foreground='grey'>[Link]</span>", t)
    return t


# → REF TXT-DOC-3
def _md_heading_markup(depth, markup):
    if depth == 1:
        tag = ("<span size='x-large' weight='bold' "
               "underline='single'>", "</span>")
    elif depth == 2:
        tag = ("<span size='large' weight='bold' "
               "underline='single'>", "</span>")
    else:
        tag = "<span weight='bold'>", "</span>"
    return tag[0] + markup + tag[1]


def _md_heading(depth, text):
    return _md_heading_markup(depth, _md_inline(_pango_escape(text)))


def _md_hr():
    # → REF TXT-HR-1
    return ("<span size='small' foreground='grey'>"
            + "\u2500" * 12 + "</span>")


def _md_char_w(c):
    if c == "\ufe0f":
        return 0
    o = ord(c)
    if (0x2600 <= o <= 0x27bf or 0x2b00 <= o <= 0x2bff
            or o >= 0x1f000):
        return 2
    return 1


# → REF TXT-DOC-4
def _md_w(s):
    return sum(_md_char_w(c) for c in s)


# → REF TXT-DOC-5
_MD_RE_ESC_BAR = re.compile(r"\\(\|)")
_MD_RE_SPLIT_BAR = re.compile(r"(?<!\\)\|")
_MD_RE_PLAIN_LINK = re.compile(r"\[([^\]]+)\]\(([^()\s]+)\)")
_MD_RE_PLAIN_MARK = re.compile(r"[*_`~]")


def _md_split_cells(row):
    s = row.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    # GFM: \| is an escaped bar, NOT a column separator
    return [_MD_RE_ESC_BAR.sub(r"\1", c).strip()
            for c in _MD_RE_SPLIT_BAR.split(s)]


def _md_plain(cell):
    # Width measuring only: strip link syntax and emphasis – the
    # cell itself keeps its markup until _md_inline.
    s = _MD_RE_PLAIN_LINK.sub(r"\1 (\2)", cell) if "](" in cell else cell
    return _MD_RE_PLAIN_MARK.sub("", s)


# → REF TXT-DOC-6
def _md_wrap_cell(cell, w):
    w = max(1, w)
    if _md_w(_md_plain(cell)) <= w:
        return [cell]
    segs = []
    cur = ""
    cur_w = 0
    for word in cell.split(" "):
        ww = _md_w(word)
        if ww > w:
            if cur:
                segs.append(cur)
                cur = ""
                cur_w = 0
            # P2: linear O(N) character-width split for long unbroken tokens.
            acc = []
            acc_w = 0
            for ch in word:
                cw = _md_char_w(ch)
                if acc and acc_w + cw > w:
                    segs.append("".join(acc))
                    acc = [ch]
                    acc_w = cw
                else:
                    acc.append(ch)
                    acc_w += cw
            if acc:
                cur = "".join(acc)
                cur_w = acc_w
            continue
        if cur and cur_w + 1 + ww <= w:
            cur = cur + " " + word
            cur_w += 1 + ww
        else:
            if cur:
                segs.append(cur)
            cur = word
            cur_w = ww
    if cur or not segs:
        segs.append(cur)
    return segs


# → REF TXT-DOC-7
def _md_fmt_row(r, widths, right, bold=False):
    cols = len(widths)
    wrapped = [_md_wrap_cell(r[k] if k < len(r) else "", widths[k])
               for k in range(cols)]
    height = max(len(w) for w in wrapped)
    rows_out = []
    for y in range(height):
        cells = []
        for k in range(cols):
            seg = wrapped[k][y] if y < len(wrapped[k]) else ""
            pad = max(0, widths[k] - _md_w(_md_plain(seg)))
            if right[k]:
                seg = " " * pad + seg
            else:
                seg = seg + " " * pad
            esc = _md_inline(_pango_escape(seg))
            if bold:
                esc = "<b>%s</b>" % esc
            cells.append(esc)
        rows_out.append("<tt>%s</tt>" % " \u2502 ".join(cells))
    return rows_out


# → REF TXT-DOC-8
def _md_widths(demand):
    cols = len(demand)
    sep_w = 3 * (cols - 1)          # " │ " between the columns
    avail = max(0, _MD_TABLE_BUDGET - sep_w)
    widths = [min(d, _MD_TABLE_MIN) for d in demand]
    bigs = [k for k in range(cols)
            if demand[k] > _MD_TABLE_MIN]
    if sum(demand[k] for k in range(cols)
           if demand[k] <= _MD_TABLE_FIT) <= avail:
        for k in range(cols):
            if demand[k] <= _MD_TABLE_FIT:
                widths[k] = demand[k]
        bigs = [k for k in bigs if demand[k] > _MD_TABLE_FIT]
    base = _MD_TABLE_MIN
    if bigs and base * len(bigs) > avail:
        base = 1
    if bigs:
        taken = sum(widths[k] for k in range(cols)
                    if k not in bigs)
        extra = max(0, avail - taken - base * len(bigs))
        rest = [demand[k] - base for k in bigs]
        rsum = sum(rest) or 1
        for pos, k in enumerate(bigs):
            widths[k] = base + rest[pos] * extra // rsum
        left = avail - taken - sum(widths[k] for k in bigs)
        order = sorted(bigs,
                       key=lambda k: (demand[k] - base) * extra
                       % rsum,
                       reverse=True)
        for k in order[:left]:
            widths[k] += 1
    for k in range(cols):
        widths[k] = min(widths[k], demand[k])
    # Safety net: even with absurdly many columns, shrink the
    # widest until the budget holds.
    while (sum(widths) + sep_w > _MD_TABLE_BUDGET
           and max(widths) > 1):
        widths[widths.index(max(widths))] -= 1
    return widths


# → REF TXT-DOC-9
def _md_table(lines, i):
    if i + 1 >= len(lines):
        return None
    if not re.search(r"(?<!\\)\|", lines[i]):
        return None
    sep_cells = _md_split_cells(lines[i + 1])
    if not sep_cells:
        return None
    for c in sep_cells:
        if not re.fullmatch(r":?-{2,}:?", c):
            return None
    head = _md_split_cells(lines[i])
    body = []
    j = i + 2
    while j < len(lines):
        s = lines[j]
        if not s.strip() or not re.search(r"(?<!\\)\|", s):
            break
        body.append(_md_split_cells(s))
        j += 1
    cols = len(sep_cells)
    right = [c.endswith(":") and not c.startswith(":")
             for c in sep_cells]
    demand = [0] * cols
    for r in [head] + body:
        for k in range(cols):
            if k < len(r):
                demand[k] = max(demand[k], _md_w(_md_plain(r[k])))
    widths = _md_widths(demand)
    rows = _md_fmt_row(head, widths, right, bold=True)
    rows.append("<tt><span foreground='grey'>%s</span></tt>"
                % "\u253c".join("\u2500" * (w + 2) for w in widths))
    for r in body:
        rows.extend(_md_fmt_row(r, widths, right))
    return rows, j


# → REF TXT-DOC-102
def _mdit_tree(tokens):
    # Flat token stream -> node tree: {"open": tok, "children":
    # [...]} for containers, {"tok": tok} for atoms.
    root = []
    stack = [root]
    for tok in tokens:
        if tok.nesting == 1:
            node = {"open": tok, "children": []}
            stack[-1].append(node)
            stack.append(node["children"])
        elif tok.nesting == -1:
            if len(stack) > 1:
                stack.pop()
        else:
            stack[-1].append({"tok": tok})
    return root


# → REF TXT-DOC-103
def _mdit_text(t):
    # Obsidian dialect on plain text runs: wikilinks, embeds,
    # ==highlight== and %%comments%%. Code spans arrive as their
    # own token type and are never touched.
    t = _pango_escape(t)
    t = re.sub(r"!\[\[([^\]|]+)(?:\|([^\]]*))?\]\]",
               lambda m: "<span size='small'>[Embed: %s]</span>"
               % (m.group(2) or m.group(1)), t)
    t = re.sub(r"(?!!)\[\[([^\]|]+)(?:\|([^\]]*))?\]\]",
               lambda m: ("%s <span size='small' foreground='grey'>%s</span>"
                          % (m.group(2), m.group(1))) if m.group(2)
               else m.group(1), t)
    t = re.sub(r"==([^=\n]+)==",
               r"<span background='yellow'>\1</span>", t)
    t = re.sub(r"%%(.+?)%%", "", t)
    # Extended dialect: subscript/superscript (H~2~O, X^2^) –
    # double tildes/carets are strikethrough territory and never
    # reach this function as text (1.12.1).
    t = re.sub(r"(?<!~)~([^~\n]+)~(?!~)", r"<sub>\1</sub>", t)
    t = re.sub(r"(?<!\^)\^([^\^\n]+)\^(?!\^)", r"<sup>\1</sup>", t)
    return t


# → REF TXT-DOC-104
def _mdit_inline(children):
    # Inline token children -> Pango markup, same look as the
    # legacy parser: link targets in small grey after the text,
    # images as "[Image: alt]" placeholders.
    out = []
    links = []
    for tok in children:
        t = tok.type
        if t == "text":
            out.append(_mdit_text(tok.content))
        elif t == "code_inline":
            out.append("<tt>%s</tt>" % _pango_escape(tok.content))
        elif t == "strong_open":
            out.append("<b>")
        elif t == "strong_close":
            out.append("</b>")
        elif t == "em_open":
            out.append("<i>")
        elif t == "em_close":
            out.append("</i>")
        elif t == "s_open":
            out.append("<s>")
        elif t == "s_close":
            out.append("</s>")
        elif t == "link_open":
            href = ""
            try:
                href = str(tok.attrs.get("href") or "")
            except Exception:
                pass
            links.append(href)
        elif t == "link_close":
            if links:
                href = links.pop()
                if href:
                    out.append(" <span size='small' foreground='grey'>%s</span>"
                               % _pango_escape(href))
        elif t == "image":
            if tok.children:
                alt = _mdit_inline(tok.children)
            else:
                alt = _pango_escape(tok.content or "")
            out.append("<span size='small'>[Image: %s]</span>" % alt)
        elif t in ("softbreak", "hardbreak"):
            out.append("\n")
        elif t == "math_inline":
            out.append("<tt>%s</tt>" % _pango_escape(tok.content.strip()))
        elif t == "footnote_ref":
            n = 1
            try:
                n = int(tok.meta.get("id", 0)) + 1
            except Exception:
                pass
            out.append("[%d]" % n)
        elif t == "html_inline":
            m = re.fullmatch(r"<kbd>(.*?)</kbd>", tok.content.strip())
            if m:
                out.append("<tt>%s</tt>" % _pango_escape(m.group(1)))
            elif re.fullmatch(r"<br\s*/?>", tok.content.strip()):
                out.append("\n")
            else:
                out.append(_pango_escape(re.sub(r"<[^>]*>", "",
                                                tok.content)))
        elif t == "footnote_anchor":
            # Backref arrow of a footnote definition – noise in the
            # text preview; the "[n]" label comes from the block
            # renderer (1.12.1).
            pass
        else:
            # Unknown token shape: render children or content, so
            # plugin output degrades instead of vanishing.
            if tok.children:
                out.append(_mdit_inline(tok.children))
            elif tok.content:
                out.append(_pango_escape(tok.content))
    return "".join(out)


# → REF TXT-DOC-105
def _mdit_strip_task(children):
    # GFM task list: "[ ] "/"[x] " at the start of the item's
    # first paragraph -> checkbox symbol, done items struck
    # through. Returns None when the item is no task.
    for node in children:
        if "open" in node:
            if node["open"].type != "paragraph_open":
                return None
            if not node["children"]:
                return None
            inline = node["children"][0].get("tok")
            if inline is None:
                return None
            m = re.match(r"^\[([ xX])\]\s+", inline.content)
            if not m:
                return None
            done = m.group(1).lower() == "x"
            inline.content = inline.content[m.end():]
            if inline.children and inline.children[0].type == "text":
                c0 = inline.children[0]
                m2 = re.match(r"^\[([ xX])\]\s+", c0.content)
                if m2:
                    c0.content = c0.content[m2.end():]
            return done
        return None
    return None


# → REF TXT-DOC-106
def _mdit_table_lines(node):
    # Rebuild raw GFM table lines from the tokens and hand them to
    # the legacy ASCII table renderer (_md_table) - the column
    # budget, cell wrapping and alignment logic stay unchanged.
    head = None
    styles = []
    rows = []
    for sec in node.get("children") or []:
        if "open" not in sec:
            continue
        for tr in sec.get("children") or []:
            if "open" not in tr:
                continue
            cells = []
            aligns = []
            for cell in tr.get("children") or []:
                st = ""
                op = cell.get("open")
                if op is not None and op.attrs:
                    st = str(op.attrs.get("style") or "")
                aligns.append(st)
                c_kids = cell.get("children") or []
                inline = (c_kids[0].get("tok")
                          if c_kids else None)
                raw = inline.content if inline is not None else ""
                cells.append(raw.replace("|", "\\|"))
            if head is None:
                head = cells
                styles = aligns
            else:
                rows.append(cells)
    if head is None:
        return None
    sep = []
    for k in range(len(head)):
        st = styles[k] if k < len(styles) else ""
        if "center" in st:
            sep.append(":---:")
        elif "right" in st:
            sep.append("---:")
        else:
            sep.append("---")
    lines = ["| " + " | ".join(head) + " |",
             "| " + " | ".join(sep) + " |"]
    for r in rows:
        lines.append("| " + " | ".join(r) + " |")
    return lines


# → REF TXT-DOC-107
def _md_gap(out):
    if out and out[-1] != "":
        out.append("")


def _mdit_para_empty(node):
    if "open" not in node or node["open"].type != "paragraph_open":
        return False
    ch = node["children"]
    return (not ch or ch[0].get("tok") is None
            or not ch[0]["tok"].content.strip())


def _mdit_footnote_id(children):
    # Definition paragraphs end with a footnote_anchor token – its
    # id becomes the "[n]" label of the definition line (1.12.1).
    for tok in children or []:
        if tok.type == "footnote_anchor":
            try:
                return int(tok.meta.get("id", 0)) + 1
            except Exception:
                return None
    return None


def _mdit_blocks(nodes, out, lvl=0, quote=0, tight=False):
    # Block token tree -> Pango lines. tight=True (list items)
    # suppresses the blank line between blocks; quote>0 indents
    # and italicizes the lines like the legacy quote rendering.
    for node in nodes:
        seg = []
        if "tok" in node:
            tok = node["tok"]
            t = tok.type
            if t in ("fence", "code_block", "math_block"):
                if not tight:
                    _md_gap(seg)
                lines = tok.content.replace("\t", "    ").split("\n")
                if lines and lines[-1] == "":
                    lines.pop()
                for ln in lines:
                    seg.append("<tt>%s</tt>" % _pango_escape(ln))
            elif t == "hr":
                if not tight:
                    _md_gap(seg)
                seg.append(_md_hr())
            elif t == "front_matter":
                if not tight:
                    _md_gap(seg)
                for ln in tok.content.rstrip("\n").split("\n"):
                    seg.append("<tt><span foreground='grey'>%s</span></tt>"
                               % _pango_escape(ln))
            elif t == "html_block":
                # Raw HTML blocks (e.g. <details>): the summary line
                # renders bold, other tags are stripped (1.12.1).
                if not tight:
                    _md_gap(seg)
                content = tok.content or ""
                m = re.search(r"<summary>(.*?)</summary>", content,
                              re.DOTALL)
                if m:
                    seg.append("<b>%s</b>" % _pango_escape(m.group(1)))
                rest = re.sub(r"<[^>]*>", "", content).strip()
                for ln in rest.split("\n"):
                    if ln.strip():
                        seg.append(_pango_escape(ln))
            elif t == "inline":
                if not tight:
                    _md_gap(seg)
                seg.append(_mdit_inline(tok.children or []))
            else:
                # Unknown atom: keep the raw text visible.
                if tok.content:
                    seg.append(_pango_escape(tok.content))
        else:
            op = node["open"]
            ot = op.type
            if ot in ("bullet_list_open", "ordered_list_open"):
                ordered = ot == "ordered_list_open"
                num = 1
                if ordered and op.attrs:
                    try:
                        num = int(op.attrs.get("start", 1))
                    except Exception:
                        num = 1
                if not tight:
                    _md_gap(seg)
                for item in node.get("children") or []:
                    if "open" not in item:
                        _mdit_blocks([item], seg, lvl + 1, quote,
                                     tight=True)
                        continue
                    item_kids = item.get("children") or []
                    done = _mdit_strip_task(item_kids)
                    body = []
                    _mdit_blocks(item_kids, body, lvl + 1,
                                 quote, tight=True)
                    if body:
                        if done is None:
                            if ordered:
                                mark = "%d." % num
                            else:
                                mark = _MD_BULLETS[lvl % len(_MD_BULLETS)]
                            body[0] = ("    " * lvl + mark + " "
                                       + body[0])
                        else:
                            sym = "\u2611" if done else "\u2610"
                            if done:
                                body[0] = ("    " * lvl + sym
                                           + " <s>" + body[0] + "</s>")
                            else:
                                body[0] = ("    " * lvl + sym + " "
                                           + body[0])
                    if ordered:
                        num += 1
                    seg.extend(body)
            elif ot == "blockquote_open":
                if not tight:
                    _md_gap(seg)
                kids = node["children"]
                body = []
                if kids and "open" in kids[0] \
                        and kids[0]["open"].type == "paragraph_open" \
                        and kids[0]["children"]:
                    inline = kids[0]["children"][0].get("tok")
                    if inline is not None:
                        m = re.match(r"^\[!(\w+)\]\s*([^\n]*)",
                                     inline.content)
                        if m:
                            # Obsidian callout: [!note] Title ->
                            # bold marker line, rest as quote body.
                            line = "<b>" + _pango_escape(m.group(1))
                            if m.group(2).strip():
                                line += ": " + _mdit_text(m.group(2).strip())
                            body.append(line + "</b>")
                            inline.content = inline.content[m.end():]
                            if inline.children \
                                    and inline.children[0].type == "text":
                                c0 = inline.children[0]
                                m2 = re.match(r"^\[!\w+\]\s*([^\n]*)",
                                              c0.content)
                                if m2:
                                    c0.content = c0.content[m2.end():]
                            if _mdit_para_empty(kids[0]):
                                kids = kids[1:]
                _mdit_blocks(kids, body, lvl, quote + 1, tight=tight)
                for ln in body:
                    if ln == "":
                        seg.append("")
                    else:
                        seg.append("    " * quote + "<i>%s</i>" % ln)
            elif ot == "heading_open":
                if not tight:
                    _md_gap(seg)
                depth = 6
                try:
                    depth = int(op.tag[-1])
                except Exception:
                    pass
                inline = (node["children"][0].get("tok")
                          if node["children"] else None)
                markup = (_mdit_inline(inline.children or [])
                          if inline is not None else "")
                seg.append(_md_heading_markup(depth, markup))
            elif ot == "paragraph_open":
                inline = (node["children"][0].get("tok")
                          if node["children"] else None)
                if inline is not None:
                    if not tight:
                        _md_gap(seg)
                    line = _mdit_inline(inline.children or [])
                    fid = _mdit_footnote_id(inline.children)
                    if fid is not None:
                        line = "[%d] %s" % (fid, line)
                    seg.append(line)
            elif ot == "table_open":
                if not tight:
                    _md_gap(seg)
                lines = _mdit_table_lines(node)
                if lines is not None:
                    tbl = _md_table(lines, 0)
                    if tbl is not None:
                        seg.extend(tbl[0])
            elif ot in ("deflist_open", "dl_open"):
                # Definitions list (1.12.1; B22 in 1.28.5): mdit-py-plugins
                # places dt_open / dd_open directly under dl_open (no
                # wrapper item). Unwrap one level only if a foreign wrapper
                # holds dt/dd containers; never index ["children"] on atoms.
                if not tight:
                    _md_gap(seg)
                parts = []
                for item in node.get("children") or []:
                    it = item["open"].type if "open" in item else ""
                    item_kids = item.get("children") or []
                    if ("open" in item
                            and it not in ("dt_open", "dd_open",
                                           "deflist_title_open",
                                           "deflist_desc_open")
                            and "title" not in it
                            and any(
                                "open" in c and (
                                    c["open"].type in (
                                        "dt_open", "dd_open",
                                        "deflist_title_open",
                                        "deflist_desc_open")
                                    or "title" in c["open"].type)
                                for c in item_kids)):
                        parts.extend(item_kids)
                    else:
                        parts.append(item)
                for part in parts:
                    if "open" not in part:
                        body = []
                        _mdit_blocks([part], body, lvl + 1, quote,
                                     tight=True)
                        for ln in body:
                            seg.append("" if ln == "" else "    " + ln)
                        continue
                    pt = part["open"].type
                    p_kids = part.get("children") or []
                    first_tok = (p_kids[0].get("tok")
                                 if p_kids else None)
                    if (first_tok is not None
                            and first_tok.type == "inline"
                            and (pt in ("dt_open", "deflist_title_open")
                                 or "title" in pt)):
                        seg.append("<b>%s</b>" % _mdit_inline(
                            first_tok.children or []))
                        if len(p_kids) > 1:
                            body = []
                            _mdit_blocks(p_kids[1:], body, lvl + 1,
                                         quote, tight=True)
                            for ln in body:
                                seg.append("" if ln == "" else "    " + ln)
                    else:
                        body = []
                        sub = (p_kids
                               if (pt in ("dd_open", "deflist_desc_open")
                                   or "desc" in pt)
                               else [part])
                        _mdit_blocks(sub, body, lvl + 1, quote,
                                     tight=True)
                        for ln in body:
                            seg.append("" if ln == "" else "    " + ln)
            else:
                # Unknown container (e.g. the footnote block):
                # render the children like plain blocks.
                if not tight:
                    _md_gap(seg)
                _mdit_blocks(node["children"], seg, lvl, quote,
                             tight=tight)
        out.extend(seg)
    return out


# → REF TXT-DOC-108
def _markdown_mdit_to_pango(text):
    tree = _mdit_tree(_MDIT.parse(text))
    out = []
    _mdit_blocks(tree, out)
    return "\n".join(out)


# P2: precompiled block regexes for the legacy Markdown -> Pango parser.
_MD_BLK_NOT_SETEXT = re.compile(r"^(#|>|`|\||[-*+]\s|\d+[\x29.]\s)")
_MD_BLK_RULE_CHARS = re.compile(r"(?:[-=*_]\s*){3,}")
_MD_BLK_SETEXT_EQ = re.compile(r"=+\s*")
_MD_BLK_SETEXT_DASH = re.compile(r"-{2,}\s*")
_MD_BLK_HR = re.compile(r"((?:-\s*){3,}|(?:\*\s*){3,}|(?:_\s*){3,})")
_MD_BLK_ATX = re.compile(r"^(#{1,6})\s+(.*?)(?:\s+#+)?$")
_MD_BLK_QUOTE = re.compile(r"^(>+)(.*)$")
_MD_BLK_TASK = re.compile(r"^(\s*)([-*+])\s+\[([ xX])\]\s+(.*)$")
_MD_BLK_UL = re.compile(r"^(\s*)([-*+])\s+(.*)$")
_MD_BLK_OL = re.compile(r"^(\s*)(\d{1,3})([\x29.])\s+(.*)$")


# → REF TXT-DOC-10
def _markdown_to_pango(text):
    lines = text.split("\n")
    out = []
    in_code = False
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.strip()
        # --- Code fences (``` … ```) ---
        if stripped.startswith("```"):
            in_code = not in_code
            out.append("")
            i += 1
            continue
        if in_code:
            out.append("<tt>%s</tt>" % _pango_escape(line))
            i += 1
            continue
        if not stripped:
            out.append("")
            i += 1
            continue
        # --- Setext headings: text line + ===== / ------ ---
        # (\x29 = hex escape for the closing paren – keeps the
        # char class out of the paren-diff balance)
        if (i + 1 < n
                and not _MD_BLK_NOT_SETEXT.match(stripped)
                and not _MD_BLK_RULE_CHARS.fullmatch(stripped)):
            nxt = lines[i + 1].strip()
            if nxt.startswith("=") and _MD_BLK_SETEXT_EQ.fullmatch(nxt):
                if out and out[-1] != "":
                    out.append("")
                out.append(_md_heading(1, stripped))
                i += 2
                continue
            if nxt.startswith("-") and _MD_BLK_SETEXT_DASH.fullmatch(nxt):
                if out and out[-1] != "":
                    out.append("")
                out.append(_md_heading(2, stripped))
                i += 2
                continue
        # --- Horizontal rules (spaces allowed: - - - / * * *) ---
        if stripped[0] in ("-", "*", "_") and _MD_BLK_HR.fullmatch(stripped):
            if out and out[-1] != "":
                out.append("")
            out.append(_md_hr())
            i += 1
            continue
        # --- ATX headings (# … ######, trailing # allowed) ---
        if stripped[0] == "#":
            m = _MD_BLK_ATX.match(stripped)
            if m:
                if out and out[-1] != "":
                    out.append("")
                out.append(_md_heading(len(m.group(1)), m.group(2)))
                i += 1
                continue
        # --- GFM tables ---
        if "|" in line:
            tbl = _md_table(lines, i)
            if tbl is not None:
                if out and out[-1] != "":
                    out.append("")
                out.extend(tbl[0])
                if tbl[1] < n and lines[tbl[1]].strip():
                    out.append("")
                i = tbl[1]
                continue
        # --- Block quotes (nestable: >, >>, > >) ---
        if stripped[0] == ">":
            m = _MD_BLK_QUOTE.match(stripped)
            if m:
                depth = len(m.group(1))
                body = m.group(2).strip()
                while body.startswith(">"):
                    depth += 1
                    body = body[1:].lstrip()
                out.append("    " * (depth - 1) + "<i>%s</i>"
                           % _md_inline(_pango_escape(body)))
                i += 1
                continue
        # --- Task lists (GFM): - [x] done / - [ ] open ---
        if stripped[0] in ("-", "*", "+"):
            m = _MD_BLK_TASK.match(line)
            if m:
                lvl = len(m.group(1)) // 2
                done = m.group(3).strip().lower() == "x"
                body = _md_inline(_pango_escape(m.group(4)))
                if done:
                    body = "<s>%s</s>" % body
                out.append("    " * lvl + ("\u2611" if done else "\u2610")
                           + " " + body)
                i += 1
                continue
            # --- Unordered lists with levels ---
            m = _MD_BLK_UL.match(line)
            if m:
                lvl = len(m.group(1)) // 2
                out.append("    " * lvl
                           + _MD_BULLETS[lvl % len(_MD_BULLETS)] + " "
                           + _md_inline(_pango_escape(m.group(3))))
                i += 1
                continue
        # --- Ordered lists (1. / "1)") ---
        if stripped[0].isdigit():
            m = _MD_BLK_OL.match(line)
            if m:
                lvl = len(m.group(1)) // 2
                out.append("    " * lvl + m.group(2) + m.group(3) + " "
                           + _md_inline(_pango_escape(m.group(4))))
                i += 1
                continue
        out.append(_md_inline(_pango_escape(line)))
        i += 1
    return "\n".join(out)


# --- F83: HTML preview via WebKit2 (→ REF TXT-DOC-110) ---


# → REF TXT-DOC-110
def _md_html_render_front_matter(self, tokens, idx, options, env):
    # The front matter shows as a small monospace block – the
    # plugin alone renders nothing visible.
    return ("<pre class='md-frontmatter'>%s</pre>\n"
            % _pango_escape(tokens[idx].content))


# → REF TXT-DOC-110
def _md_html_render_math_inline(self, tokens, idx, options, env):
    # dollarmath ships no HTML render rules – without these the
    # built-in renderer would die on the token type. F89: with the
    # MathJax opt-in (env flag) the formula keeps its delimiters
    # in a span - MathJax finds and replaces them in the DOM;
    # without it the content stays an ordinary code element.
    tex = _pango_escape(tokens[idx].content.strip())
    if env.get("mathjax"):
        return "<span class=\"md-math\">$%s$</span>" % tex
    return "<code>%s</code>" % tex


# → REF TXT-DOC-110
def _md_html_render_math_block(self, tokens, idx, options, env):
    tex = _pango_escape(tokens[idx].content.strip())
    if env.get("mathjax"):
        return ("<div class=\"md-math\">$$%s$$</div>\n" % tex)
    return ("<pre><code>%s</code></pre>\n" % tex)


# → REF TXT-DOC-110
_MD_HTML_CODE_RE = re.compile(
    r"(<pre[\s\S]*?</pre>|<code[\s\S]*?</code>|"
    r"<span class=\"md-math\">[\s\S]*?</span>|"
    r"<div class=\"md-math\">[\s\S]*?</div>)")
_MDIT_CALLOUT_RE = re.compile(r"\[!(\w+)\]\s*")
_MD_HTML_FENCE_RE = re.compile(
    r"<pre><code class=\"language-([\w#+.-]+)\">([\s\S]*?)"
    r"</code></pre>")
_MD_EMBED_IMG_EXTS = (".png", ".jpg", ".jpeg", ".gif", ".webp",
                      ".svg", ".bmp", ".avif")


# F87: optional Mermaid rendering in the Markdown preview - the
# diagram engine ships as a vendor file (vendor/mermaid.min.js,
# mermaid-js 10.9.3, MIT license, see vendor/mermaid.LICENSE) and is
# served to the webview through the PRIVATE previewer-res: scheme.
# Everything here is opt-in: JavaScript in the webview stays off and
# the fences stay ordinary code blocks until the user enables the
# setting; the scheme is registered once per process. The print
# paths follow the same opt-in (1.18.0, F88): the print webview
# turns JavaScript on only when the setting is enabled, and a
# bounded poll waits for mermaid to swap the divs for SVGs before
# the dialog opens - on timeout the document prints as loaded.
# F89: the same opt-in pattern renders TeX formulas via MathJax 3
# (vendor/mathjax-config.js + vendor/mathjax-tex-svg.js) - the
# scheme whitelist below covers all three asset names.
_MERMAID_SCHEME = "previewer-res"
_MERMAID_VENDOR = "mermaid.min.js"
_MATHJAX_CONFIG = "mathjax-config.js"
_MATHJAX_VENDOR = "mathjax-tex-svg.js"
_MERMAID_ASSET_CAP = 8 * 1024 * 1024
_MERMAID_ASSET_DIR = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "vendor")
_MERMAID_FENCE_RE = re.compile(
    r"<pre><code class=\"language-mermaid\">([\s\S]*?)"
    r"</code></pre>")
_MERMAID_STATE = {"registered": False}


# → REF TXT-MERMAID-1
def _md_mermaid_body(body):
    # F87: markdown-it renders a ```mermaid fence as a code block;
    # with the opt-in the block becomes a mermaid div - the vendored
    # script auto-renders those on load. The source stays HTML-
    # escaped: the browser decodes the entities when mermaid reads
    # the div's text content.
    return _MERMAID_FENCE_RE.sub(
        lambda m: "<div class=\"mermaid\">%s</div>" % m.group(1),
        body)


# → REF TXT-MERMAID-1
def _mermaid_serve(request):
    # F87: the scheme handler serves only whitelisted file names
    # from the vendor directory - it can never become a local file
    # reader for the sandboxed webview (B27 lesson: subresource
    # loads bypass the navigation policy, so the handler itself
    # must be airtight). F89: the whitelist covers the MathJax
    # assets too (mathjax-config.js, mathjax-tex-svg.js).
    try:
        # 1.18.0: WebKit parses "previewer-res://mermaid.min.js"
        # with the file name as the HOST - get_path() came back
        # empty and every request died on "unknown asset". Parse
        # the URI tail ourselves; host form and path form both
        # resolve to the same single whitelisted name.
        uri = request.get_uri() or ""
        tail = uri.split("://", 1)[1] if "://" in uri else ""
        name = tail.lstrip("/").split("?", 1)[0].split("#", 1)[0]
        if name not in (_MERMAID_VENDOR, _MATHJAX_CONFIG,
                        _MATHJAX_VENDOR):
            raise ValueError("unknown asset: %s" % name)
        with open(os.path.join(_MERMAID_ASSET_DIR, name),
                  "rb") as fh:
            data = fh.read(_MERMAID_ASSET_CAP)
        stream = Gio.MemoryInputStream.new_from_data(data, None)
        request.finish(stream, len(data), "text/javascript")
        dbg("text/_mermaid_serve: served %s (%d bytes)"
            % (name, len(data)))
    except Exception as e:
        dbg("text/_mermaid_serve: suppressed: %s" % e)
        try:
            data = b"/* previewer-res: asset unavailable */"
            stream = Gio.MemoryInputStream.new_from_data(data, None)
            request.finish(stream, len(data), "text/javascript")
        except Exception as e2:
            dbg("text/_mermaid_serve: finish failed: %s" % e2)


# → REF TXT-MERMAID-1
def _mermaid_register_scheme():
    # F87: one-shot registration on the default web context; a
    # missing vendor file only means the fallback shows the diagram
    # source - it must never break the preview.
    if _MERMAID_STATE["registered"]:
        return True
    try:
        ctx = WebKit2.WebContext.get_default()
        ctx.register_uri_scheme(_MERMAID_SCHEME, _mermaid_serve)
        _MERMAID_STATE["registered"] = True
        dbg("text/mermaid: scheme %s registered"
            % _MERMAID_SCHEME)
        return True
    except Exception as e:
        dbg("text/mermaid: scheme registration suppressed: %s" % e)
        return False


# → REF TXT-DOC-110
def _md_html_file_uri(path):
    try:
        return GLib.filename_to_uri(path)
    except Exception:
        return None


# → REF TXT-DOC-110
def _md_safe_local_path(base_dir, rel):
    # S4: resolve a Markdown image/embed path and verify that its
    # real filesystem target stays strictly inside base_dir (blocks
    # ../ traversal, absolute paths, file:// escapes and symlinks
    # pointing outside base_dir).
    if not base_dir or not rel:
        return None
    raw = html.unescape(rel).strip()
    if not raw or "\x00" in raw:
        return None
    if raw.lower().startswith("file:"):
        parsed = urllib.parse.urlparse(raw)
        if parsed.netloc and parsed.netloc.lower() != "localhost":
            return None
        cand = urllib.parse.unquote(parsed.path or "")
        if not cand or "\x00" in cand:
            return None
    else:
        clean = urllib.parse.unquote(
            raw.split("#", 1)[0].split("?", 1)[0])
        if not clean or "\x00" in clean:
            return None
        if os.path.isabs(clean) or clean.startswith(("/", "\\")):
            return None
        cand = os.path.join(base_dir, clean)
    try:
        base_real = os.path.realpath(base_dir)
        cand_real = os.path.realpath(cand)
        if (os.path.commonpath([base_real, cand_real]) != base_real
                or cand_real == base_real):
            return None
        if not os.path.isfile(cand_real):
            return None
        return cand_real
    except (ValueError, OSError):
        return None


# → REF TXT-DOC-110
def _md_html_wikilink(m):
    target = m.group(1).strip()
    label = m.group(2)
    if label is None:
        label = target
    return ("<span class='md-wikilink' title='%s'>%s</span>"
            % (html.escape(html.unescape(target), quote=True),
               html.escape(html.unescape(label), quote=True)))


# → REF TXT-DOC-110
def _md_html_extras(markup, base_dir=None):
    # Obsidian dialect and Pandoc sub/sup on the RENDERED html –
    # the code-split keeps <pre>/<code> segments untouched, and
    # since 1.19.1 the md-math containers as well: the ^...^ and
    # ~...~ rules must never reach into TeX content (a formula with
    # two carets on one line was split by a <sup> tag, and MathJax
    # - which scans text nodes per element - no longer found the
    # closing $$ delimiter, so block math stayed raw text).
    parts = _MD_HTML_CODE_RE.split(markup)

    def _embed(m):
        target = m.group(1).strip()
        target_esc = html.escape(html.unescape(target), quote=True)
        if base_dir and target.lower().endswith(_MD_EMBED_IMG_EXTS):
            full = _md_safe_local_path(base_dir, target)
            if full:
                uri = _md_html_file_uri(full)
                if uri:
                    return ("<img src=\"%s\" alt=\"%s\">"
                            % (html.escape(uri, quote=True), target_esc))
        return "<span class='md-embed'>%s</span>" % target_esc

    def _local_img_attr(am):
        if am.group(1) is not None:
            quote, src = '"', am.group(1)
        elif am.group(2) is not None:
            quote, src = "'", am.group(2)
        else:
            quote, src = '"', am.group(3)
        low = re.sub(r"[\x00-\x20]+", "", html.unescape(src)).lower()
        if low.startswith("#"):
            return am.group(0)
        if low.startswith("data:"):
            if _EML_SAFE_DATA_IMG_RE.match(low):
                return am.group(0)
            return "src=%s%s" % (quote, quote)
        full = _md_safe_local_path(base_dir, src)
        if not full:
            return "src=%s%s" % (quote, quote)
        uri = _md_html_file_uri(full)
        if not uri:
            return "src=%s%s" % (quote, quote)
        return "src=%s%s%s" % (quote, html.escape(uri, quote=True), quote)

    def _local_img_tag(m):
        return _MD_IMG_LOCAL_SRC_RE.sub(_local_img_attr, m.group(0))

    for i in range(0, len(parts), 2):
        seg = parts[i]
        if "[[" in seg:
            if "![[" in seg:
                seg = _MD_HTML_EMBED_RE.sub(_embed, seg)
            seg = _MD_HTML_WIKI_RE.sub(_md_html_wikilink, seg)
        if "==" in seg:
            seg = _MD_HTML_MARK_RE.sub(r"<mark>\1</mark>", seg)
        if "%%" in seg:
            seg = _MD_HTML_COMMENT_RE.sub("", seg)
        if "~" in seg:
            seg = _MD_HTML_SUB_RE.sub(r"<sub>\1</sub>", seg)
        if "^" in seg:
            seg = _MD_HTML_SUP_RE.sub(r"<sup>\1</sup>", seg)
        parts[i] = seg
    # S4: enforce local-path containment on ALL literal <img> tags
    # (including raw HTML wrapped in <pre> or <code>; real Markdown
    # code blocks already escape '<img' as '&lt;img').
    joined = "".join(parts)
    if "<img" not in joined.lower():
        return joined
    return _MD_IMG_LOCAL_TAG_RE.sub(_local_img_tag, joined)


# → REF TXT-DOC-110
def _md_html_callouts(tokens):
    # GitHub/Obsidian alerts: a blockquote whose first OWN paragraph
    # starts with [!type] gets a class – the title comes from the
    # CSS ::before rule (no extra tokens needed).
    for i, tok in enumerate(tokens):
        if tok.type != "blockquote_open":
            continue
        depth = 0
        for j in range(i + 1, len(tokens)):
            t = tokens[j]
            if t.type == "blockquote_open":
                depth += 1
            elif t.type == "blockquote_close":
                if depth == 0:
                    break
                depth -= 1
            elif t.type == "inline":
                if depth:
                    continue
                m = _MDIT_CALLOUT_RE.match(t.content or "")
                if m and m.group(1).lower() in (
                        "note", "tip", "important", "warning",
                        "caution"):
                    tokens[i].attrSet(
                        "class",
                        "md-callout md-callout-"
                        + m.group(1).lower())
                    if t.children:
                        c0 = t.children[0]
                        if c0.type == "text":
                            c0.content = _MDIT_CALLOUT_RE.sub(
                                "", c0.content, count=1).lstrip()
                        if (len(t.children) > 1
                                and t.children[0].content == ""
                                and t.children[1].type == "softbreak"):
                            del t.children[1]
                break
    return tokens


# P2: precompiled Obsidian/Pandoc extra regexes and Pygments caches/caps.
_MD_HTML_EMBED_RE = re.compile(r"!\[\[([^\]|]+)\]\]")
_MD_HTML_WIKI_RE = re.compile(r"\[\[([^\]|]+)(?:\|([^\]]+))?\]\]")
_MD_HTML_MARK_RE = re.compile(r"==([^=\n]+)==")
_MD_HTML_COMMENT_RE = re.compile(r"%%[\s\S]*?%%")
_MD_HTML_SUB_RE = re.compile(r"(?<!~)~([^~\n]+)~(?!~)")
_MD_HTML_SUP_RE = re.compile(r"(?<!\^)\^([^\^\n]+)\^(?!\^)")

_PYG_FORMATTERS = {}
_PYG_LEXERS = {}
_PYG_LEXER_CACHE_MAX = 64
_PYG_MAX_BLOCK_CHARS = 32768
_PYG_MAX_LINE_CHARS = 4096
_PYG_MAX_TOTAL_CHARS = 65536
_PYG_TIME_BUDGET = 0.25


def _pyg_get_formatter(dark):
    key = bool(dark)
    fmt = _PYG_FORMATTERS.get(key)
    if fmt is None:
        fmt = _PygFormatter(noclasses=True,
                            style="monokai" if key else "default")
        _PYG_FORMATTERS[key] = fmt
    return fmt


def _pyg_get_lexer(lang):
    key = (lang or "").strip().lower()
    if not key or len(key) > 64:
        return None
    if key in _PYG_LEXERS:
        return _PYG_LEXERS[key]
    try:
        lexer = _pyg_lexer(key, stripall=False)
    except Exception:
        lexer = None
    if len(_PYG_LEXERS) >= _PYG_LEXER_CACHE_MAX:
        _PYG_LEXERS.clear()
    _PYG_LEXERS[key] = lexer
    return lexer


def _pyg_block_too_long(code):
    if len(code) > _PYG_MAX_BLOCK_CHARS:
        return True
    if len(code) > _PYG_MAX_LINE_CHARS:
        pos = 0
        n = len(code)
        while pos < n:
            nl = code.find("\n", pos)
            end = n if nl < 0 else nl
            if end - pos > _PYG_MAX_LINE_CHARS:
                return True
            pos = end + 1
    return False


# → REF TXT-DOC-110
def _md_html_highlight(body, dark):
    # F83/P2: fenced code with a language gets Pygments colors using
    # cached formatters/lexers plus per-block, per-line, total-char and
    # wall-clock caps so huge or minified fences never freeze the UI.
    if not HAVE_PYGMENTS or "<pre><code class=\"language-" not in body:
        return body

    state = {
        "total": 0,
        "deadline": time.monotonic() + _PYG_TIME_BUDGET,
        "fmt": None,
    }

    def _sub(m):
        if (state["total"] >= _PYG_MAX_TOTAL_CHARS
                or time.monotonic() >= state["deadline"]):
            return m.group(0)
        raw_code = m.group(2)
        if len(raw_code) > _PYG_MAX_BLOCK_CHARS * 6:
            return m.group(0)
        code = html.unescape(raw_code)
        if _pyg_block_too_long(code):
            return m.group(0)
        if state["total"] + len(code) > _PYG_MAX_TOTAL_CHARS:
            return m.group(0)
        lexer = _pyg_get_lexer(m.group(1))
        if lexer is None:
            return m.group(0)
        try:
            fmt = state["fmt"]
            if fmt is None:
                fmt = _pyg_get_formatter(dark)
                state["fmt"] = fmt
            state["total"] += len(code)
            return _pyg_highlight(code, lexer, fmt)
        except Exception as e:
            dbg("text/_md_html_highlight: suppressed: %s" % e)
            return m.group(0)

    return _MD_HTML_FENCE_RE.sub(_sub, body)


# → REF TXT-DOC-110
# B21: this CSS goes through %-string formatting (border, codebg,
# mark, link) – a literal percent sign must be escaped as %% (the
# img max-width rule); raw % killed preview AND print in 1.15.2.
_MD_HTML_CSS = (
    "body{margin:12px;line-height:1.45;}"
    "h1,h2{border-bottom:1px solid %(border)s;padding-bottom:3px;}"
    "a{color:%(link)s;}"
    "code,pre,kbd{font-family:monospace;}"
    "code{background:%(codebg)s;border-radius:3px;padding:1px 4px;"
    "overflow-wrap:anywhere;}"
    "pre{background:%(codebg)s;border-radius:6px;padding:8px;"
    "white-space:pre-wrap;overflow-wrap:anywhere;}"
    "pre code{background:none;padding:0;}"
    "img{max-width:100%%;height:auto;}"
    "kbd{border:1px solid %(border)s;border-radius:3px;"
    "padding:0 4px;background:%(codebg)s;}"
    "blockquote{border-left:3px solid %(border)s;margin-left:0;"
    "margin-right:0;padding-left:10px;}"
    "table{border-collapse:collapse;}"
    "th,td{border:1px solid %(border)s;padding:4px 10px;}"
    "th{background:%(codebg)s;}"
    "li.task-list-item{list-style:none;}"
    "summary{font-weight:600;cursor:pointer;}"
    "mark{background:%(mark)s;}"
    ".md-frontmatter{font-size:0.85em;}"
    ".md-wikilink{color:%(link)s;}"
    ".md-embed{font-family:monospace;font-size:0.85em;"
    "background:%(codebg)s;border-radius:3px;padding:1px 4px;}"
    ".md-callout{border-left-width:4px;}"
    ".md-callout::before{display:block;font-weight:600;"
    "margin-bottom:2px;}"
    ".md-callout-note{border-left-color:#4493f8;}"
    ".md-callout-note::before{content:'NOTE';color:#4493f8;}"
    ".md-callout-tip{border-left-color:#3fb950;}"
    ".md-callout-tip::before{content:'TIP';color:#3fb950;}"
    ".md-callout-important{border-left-color:#ab7df8;}"
    ".md-callout-important::before{content:'IMPORTANT';"
    "color:#ab7df8;}"
    ".md-callout-warning{border-left-color:#d29922;}"
    ".md-callout-warning::before{content:'WARNING';"
    "color:#d29922;}"
    ".md-callout-caution{border-left-color:#f85149;}"
    ".md-callout-caution::before{content:'CAUTION';"
    "color:#f85149;}"
)


# → REF TXT-DOC-110
def _md_html_color(c):
    # Gdk.RGBA to #rrggbb for the css body rule.
    return "#%02x%02x%02x" % (int(round(c.red * 255)),
                              int(round(c.green * 255)),
                              int(round(c.blue * 255)))


# → REF TXT-DOC-110
# B17: the WebView default font is a serif fallback – preview and
# print follow the GTK theme font instead (sans-serif fallback).
_MD_FONT_CACHE = None


def _md_font_family():
    global _MD_FONT_CACHE
    if _MD_FONT_CACHE is None:
        fam = ""
        try:
            fam = Gtk.Settings.get_default().get_property(
                "gtk-font-name") or ""
        except Exception:
            fam = ""
        fam = re.sub(r"\s+[\d.]+$", "", fam.strip()).strip()
        if fam:
            _MD_FONT_CACHE = ("'" + fam.replace("'", "")
                              + "',sans-serif")
        else:
            _MD_FONT_CACHE = "sans-serif"
    return _MD_FONT_CACHE


_HTML_ATTRS_PAT = r"(?:=\s*(?:\"[^\"]*\"|'[^']*')|=(?!\s*[\"'])|[^=>])*"
_ATTR_VAL_PAT = r"(?:\"([^\"]*)\"|'([^']*)'|([^\s\"'>][^\s>]*))"
_CSS_HEX_ESC_RE = re.compile(r"\\([0-9a-fA-F]{1,6})\s?")
_CSS_ESC_OTHER_RE = re.compile(r"\\([^\r\n\f0-9a-fA-F])")
_CSS_COMMENT_RE = re.compile(r"/\*[\s\S]*?(?:\*/|$)")
_CSS_IMPORT_RE = re.compile(r"(?is)@import[^;<>]*(?:;|$)")
_CSS_EXPR_RE = re.compile(
    r"(?is)\bexpression\s*\((?:[^()]|\([^()]*\))*\)|\bexpression\s*\(")
_CSS_QUOTED_STR_RE = re.compile(r"[\"'][^\"']*[\"']")
_CTRL_WS_RE = re.compile(r"[\x00-\x20]+")
_CSS_URL_RE = re.compile(
    r"(?is)url\s*\(\s*((?:\"[^\"]*\"|'[^']*'|[^()\"'])*)\)")
_CSS_IMGSET_RE = re.compile(
    r"(?is)(?:-[a-z0-9]+-)?image-set\s*\("
    r"(?:\"[^\"]*\"|'[^']*'|[^()\"']"
    r"|\((?:\"[^\"]*\"|'[^']*'|[^()\"'])*\))*\)")
_MD_BAD_HREF_RE = re.compile(
    r"^(?:javascript:|vbscript:|data:|file:)", re.IGNORECASE)
_MD_BAD_IMG_SRC_RE = re.compile(
    r"^(?:https?:|ftps?:|file:|javascript:|vbscript:|blob:|wss?:|about:"
    r"|previewer-res:|cid:|mailto:|//)", re.IGNORECASE)
# P2: precompiled HTML/EML sanitizer patterns (zero per-call compilation).
_HTML_COMMENT_RE = re.compile(r"<!--[\s\S]*?(?:-->|$)")
_HTML_ANY_TAG_RE = re.compile(
    r"(?is)<[a-z][a-z0-9:-]*(?=[\s/])" + _HTML_ATTRS_PAT + r">")
_HTML_TAG_ATTR_RE = re.compile(
    r"(?is)^(<[a-z][a-z0-9:-]*)|"
    r"([\s/]*)"
    r"([a-z][a-z0-9:_-]*)"
    r"(?:\s*=\s*(?:\"[^\"]*\"|'[^']*'|[^\s\"'>][^\s>]*))?"
)
_HTML_ON_NAME_RE = re.compile(r"^on[a-z]+$", re.IGNORECASE)
_STYLE_ATTR_RE = re.compile(r"(?is)\bstyle\s*=\s*" + _ATTR_VAL_PAT)
_MD_BLOCK_TAGS_RE = re.compile(
    r"(?is)<(/?)(script|iframe|object|style|embed|meta|base|link)"
    r"(?=[\s/>])" + _HTML_ATTRS_PAT + r">")
_MD_TAIL_TAG_RE = re.compile(
    r"(?is)<(?:script|iframe|object|style|embed|meta|base|link)"
    r"(?=[\s/]|$)[^<>]*$")
_MD_BAD_ATTRS_RE = re.compile(
    r"(?is)\b(srcset|poster|background|xlink:href|action|formaction"
    r"|ping)\s*=\s*" + _ATTR_VAL_PAT)
_MD_SUBRES_TAG_RE = re.compile(
    r"(?is)<(?:image|source|video|audio|track|use|feImage|input)"
    r"(?=[\s/>])" + _HTML_ATTRS_PAT + r">")
_MD_SUBRES_ATTR_RE = re.compile(
    r"(?is)\b(src|href)\s*=\s*" + _ATTR_VAL_PAT)
_MD_IMG_TAG_RE = re.compile(
    r"(?is)<img(?=[\s/])" + _HTML_ATTRS_PAT + r">")
_MD_IMG_SRC_RE = re.compile(r"(?is)\b(src)\s*=\s*" + _ATTR_VAL_PAT)
_MD_IMG_LOCAL_TAG_RE = _MD_IMG_TAG_RE
_MD_IMG_LOCAL_SRC_RE = re.compile(r"(?is)\bsrc\s*=\s*" + _ATTR_VAL_PAT)
_MD_ANCHOR_TAG_RE = re.compile(
    r"(?is)<(?:a|area)(?=[\s/])" + _HTML_ATTRS_PAT + r">")
_MD_ANCHOR_HREF_RE = re.compile(r"(?is)\b(href)\s*=\s*" + _ATTR_VAL_PAT)
_EML_BLOCK_TAGS_RE = re.compile(
    r"(?is)<(/?)(script|iframe|object|embed|base|link)"
    r"(?=[\s/>])" + _HTML_ATTRS_PAT + r">")
_EML_TAIL_TAG_RE = re.compile(
    r"(?is)<(?:script|iframe|object|embed|base|link)"
    r"(?=[\s/]|$)[^<>]*$")
_EML_META_TAG_RE = re.compile(
    r"(?is)<meta(?=[\s/])" + _HTML_ATTRS_PAT + r">")
_EML_META_HTTPEQ_RE = re.compile(r"(?i)\bhttp-equiv\b")
_EML_CID_ATTR_RE = re.compile(
    r"(?is)\b(src|href|background|poster|srcset|xlink:href|data)"
    r"\s*=\s*(?:\"cid:([^\"]+)\"|'cid:([^']+)')")
_EML_BAD_ATTRS_RE = re.compile(
    r"(?is)\b(src|href|background|poster|srcset|action|formaction"
    r"|ping|xlink:href|data)\s*=\s*" + _ATTR_VAL_PAT)
_EML_STYLE_TAG_RE = re.compile(
    r"(?is)(<style(?=[\s/>])" + _HTML_ATTRS_PAT + r">)([\s\S]*?)(</style\s*>|$)")
_EML_HEAD_RE = re.compile(r"(?i)(<head(?=[\s/>])" + _HTML_ATTRS_PAT + r">)")
_EML_HTML_RE = re.compile(r"(?i)(<html(?=[\s/>])" + _HTML_ATTRS_PAT + r">)")
_EML_HEAD_CLOSE_RE = re.compile(r"(?i)</head\s*>")
_MD_BLOCK_TAG_SET = frozenset(("script", "iframe", "object", "style"))
_EML_BLOCK_TAG_SET = frozenset(("script", "iframe", "object"))
_MD_DANGEROUS_HINTS = (
    "script", "iframe", "object", "style", "embed", "meta", "base", "link",
)
_MD_SUBRES_HINTS = (
    "<image", "<source", "<video", "<audio", "<track", "<use",
    "<feimage", "<input",
)
_EML_DANGEROUS_HINTS = (
    "script", "iframe", "object", "embed", "base", "link",
)


def _strip_html_block_tags(text, block_tags, void_tags=(),
                           compiled_pat=None, block_set=None):
    # S1/S2/P2: linear O(N) quote-aware single-pass stripper for dangerous
    # HTML container elements (script/iframe/object/style) and void tags
    # (embed/meta/base/link) – handles quoted < or > inside attributes
    # (e.g. <iframe srcdoc="<script>...">) and closing-tag whitespace.
    if compiled_pat is None:
        all_tags = tuple(block_tags) + tuple(void_tags)
        if not all_tags:
            return text
        block_set = frozenset(block_tags)
        compiled_pat = re.compile(
            r"(?is)<(/?)(" + "|".join(all_tags) + r")(?=[\s/>])"
            + _HTML_ATTRS_PAT + r">")
    elif block_set is None:
        block_set = frozenset(block_tags)
    out = []
    pos = 0
    active = None
    for m in compiled_pat.finditer(text):
        is_close = bool(m.group(1))
        name = m.group(2).lower()
        if active is None:
            out.append(text[pos:m.start()])
            out.append(" ")
            pos = m.end()
            if (not is_close and name in block_set
                    and not m.group(0).rstrip().endswith("/>")):
                active = name
        elif is_close and name == active:
            active = None
            pos = m.end()
    if active is None:
        if pos == 0:
            return text
        out.append(text[pos:])
    return "".join(out)


def _css_unescape(val):
    if "\\" not in val:
        return val

    def _hex(m):
        try:
            cp = int(m.group(1), 16)
            return chr(cp) if 0 < cp <= 0x10FFFF else ""
        except Exception:
            return ""

    s = _CSS_HEX_ESC_RE.sub(_hex, val)
    return _CSS_ESC_OTHER_RE.sub(r"\1", s)


def _css_decode(val):
    # S1/S2: decode HTML entities and CSS backslash escapes (e.g.
    # \68 ttps:// or &#100;ata:) and strip control chars/whitespace
    # before checking CSS url() targets.
    s = html.unescape(val) if "&" in val else val
    s = _css_unescape(s)
    return _CTRL_WS_RE.sub("", s).strip("\"'")


def _css_clean_urls(css_text, strict_local=False):
    if "url" not in css_text.lower():
        return css_text

    def _sub(m):
        target = _css_decode(m.group(1)).lower()
        if not target:
            return "url()"
        if target.startswith("#"):
            return m.group(0)
        if target.startswith("data:"):
            if (_EML_SAFE_DATA_IMG_RE.match(target)
                    or target.startswith(("data:font/",
                                          "data:application/font",
                                          "data:application/x-font"))):
                return m.group(0)
            return "url()"
        if strict_local or _EML_BAD_URI_RE.search(target):
            return "url()"
        return m.group(0)

    return _CSS_URL_RE.sub(_sub, css_text)


def _sanitize_css_text(css_text):
    # S1/S2/P2: strip CSS comments and decode CSS backslash escapes BEFORE
    # neutralizing url(), image-set(), @import and expression(), so
    # obfuscations like \75rl(...), u/*c*/rl(...) or -webkit-image-set()
    # cannot sneak remote or local-file references past the filter.
    s = _CSS_COMMENT_RE.sub(" ", css_text) if "/*" in css_text else css_text
    s = _css_unescape(s)
    low = s.lower()
    if "url" in low:
        s = _css_clean_urls(s, strict_local=True)
        low = s.lower()

    if "image-set" in low:
        def _clean_imgset(m):
            blk = m.group(0)
            low_blk = _CTRL_WS_RE.sub("", blk).lower()
            if (_EML_BAD_URI_RE.search(low_blk)
                    or _CSS_QUOTED_STR_RE.search(blk)):
                return "none"
            return blk

        s = _CSS_IMGSET_RE.sub(_clean_imgset, s)
        low = s.lower()
    if "@import" in low:
        s = _CSS_IMPORT_RE.sub(" ", s)
    if "expression" in low:
        s = _CSS_EXPR_RE.sub("none", s)
    return s


def _unpack_attr_match(match):
    attr = match.group(1)
    if match.group(2) is not None:
        return attr, '"', match.group(2)
    if match.group(3) is not None:
        return attr, "'", match.group(3)
    return attr, '"', match.group(4)


def _sanitize_style_attr(match):
    if match.group(1) is not None:
        quote, val = '"', match.group(1)
    elif match.group(2) is not None:
        quote, val = "'", match.group(2)
    else:
        quote, val = '"', match.group(3)
    raw_val = html.unescape(val) if "&" in val else val
    cleaned = _sanitize_css_text(raw_val)
    return "style=%s%s%s" % (quote, html.escape(cleaned, quote=True), quote)


def _md_href_clean(match):
    attr, quote, val = _unpack_attr_match(match)
    raw = html.unescape(val) if "&" in val else val
    decoded = _CTRL_WS_RE.sub("", raw)
    if _MD_BAD_HREF_RE.match(decoded):
        return "%s=%s%s" % (attr, quote, quote)
    return match.group(0)


def _md_img_src_clean(match):
    attr, quote, val = _unpack_attr_match(match)
    raw = html.unescape(val) if "&" in val else val
    low = _CTRL_WS_RE.sub("", raw).lower()
    if low.startswith("data:"):
        if _EML_SAFE_DATA_IMG_RE.match(low):
            return match.group(0)
        return "%s=%s%s" % (attr, quote, quote)
    if _MD_BAD_IMG_SRC_RE.match(low):
        return "%s=%s%s" % (attr, quote, quote)
    return match.group(0)


def _md_subres_clean(match):
    # S1/S4: Markdown non-<img> subresource attributes (SVG <image>,
    # <use>, <feImage>, <input>, srcset, poster, background,
    # xlink:href, action, formaction, ping) must never resolve
    # relative/absolute paths against base_uri or load remote/file
    # targets; only safe raster data: URIs and local #id fragments
    # are permitted here (local Markdown images go through <img src>).
    attr, quote, val = _unpack_attr_match(match)
    raw = html.unescape(val) if "&" in val else val
    low = _CTRL_WS_RE.sub("", raw).lower()
    if not low:
        return match.group(0)
    if low.startswith("#") and attr.lower() in ("href", "xlink:href"):
        return match.group(0)
    if low.startswith("data:") and _EML_SAFE_DATA_IMG_RE.match(low):
        return match.group(0)
    return "%s=%s%s" % (attr, quote, quote)


def _strip_event_handlers(text):
    # S1/S2/P2: defense-in-depth removal of inline on* JS event handler
    # attributes inside HTML tags (including HTML5 attributes placed
    # immediately after a closing quote without whitespace), without
    # touching quoted attribute values or prose text.
    if "<" not in text or "on" not in text.lower():
        return text

    def _clean_attr(am):
        if am.group(1) is not None:
            return am.group(0)
        name = am.group(3)
        if name and _HTML_ON_NAME_RE.match(name) and "=" in am.group(0):
            return " " if am.group(2) else ""
        return am.group(0)

    def _clean_tag(m):
        tag = m.group(0)
        if "on" not in tag.lower():
            return tag
        return _HTML_TAG_ATTR_RE.sub(_clean_attr, tag)

    return _HTML_ANY_TAG_RE.sub(_clean_tag, text)


def _md_html_sanitize(body):
    # S1/P2: markdown-it runs with html=True for benign inline HTML
    # (kbd, br, details); strip raw elements that could execute
    # scripts, redirect, embed frames/plugins, inject CSS/meta/link
    # directives, or load remote/file subresources outside base_dir.
    # Runs in O(N) linear time with precompiled patterns and fast-paths.
    text = body
    low = text.lower()
    if "<" not in text:
        return _css_clean_urls(text) if "url" in low else text
    if any(k in low for k in _MD_DANGEROUS_HINTS):
        text = _strip_html_block_tags(
            text,
            ("script", "iframe", "object", "style"),
            ("embed", "meta", "base", "link"),
            compiled_pat=_MD_BLOCK_TAGS_RE,
            block_set=_MD_BLOCK_TAG_SET,
        )
        text = _MD_TAIL_TAG_RE.sub(" ", text)
        low = text.lower()
    if "on" in low:
        text = _strip_event_handlers(text)
    if "style" in low:
        text = _STYLE_ATTR_RE.sub(_sanitize_style_attr, text)
    if "url" in low:
        text = _css_clean_urls(text)
    if "=" in text:
        text = _MD_BAD_ATTRS_RE.sub(_md_subres_clean, text)
    if any(k in low for k in _MD_SUBRES_HINTS):
        text = _MD_SUBRES_TAG_RE.sub(
            lambda m: _MD_SUBRES_ATTR_RE.sub(_md_subres_clean, m.group(0)),
            text)
    if "<img" in low:
        text = _MD_IMG_TAG_RE.sub(
            lambda m: _MD_IMG_SRC_RE.sub(_md_img_src_clean, m.group(0)),
            text)
    if "<a" in low or "<area" in low:
        text = _MD_ANCHOR_TAG_RE.sub(
            lambda m: _MD_ANCHOR_HREF_RE.sub(_md_href_clean, m.group(0)),
            text)
    return text


def _md_html_shell(body, bg, fg, dark, size_px, extra_css="",
                   mermaid=False, mathjax=False):
    fgc = "%d,%d,%d" % (int(round(fg.red * 255)),
                        int(round(fg.green * 255)),
                        int(round(fg.blue * 255)))
    css = _MD_HTML_CSS % {
        "border": "rgba(%s,0.35)" % fgc,
        "codebg": "rgba(%s,0.07)" % fgc,
        "mark": "rgba(255,210,0,0.45)" if dark
                else "rgba(255,220,0,0.6)",
        "link": "#6ea8fe" if dark else "#0645ad",
    }
    css += "body{background:%s;color:%s;}" % (_md_html_color(bg),
                                              _md_html_color(fg))
    css += "body{font-family:%s;}" % _md_font_family()
    if size_px:
        css += "body{font-size:%dpx;}" % size_px
    if extra_css:
        css += extra_css
    head = "<meta charset='utf-8'>"
    # S1/F87: ALWAYS emit a strict CSP – subresource loads bypass the
    # navigation policy (B27 lesson), so remote images/styles/frames
    # must be blocked even in default mode (JS off). Only when
    # Mermaid or MathJax is opted in may bundled previewer-res:
    # scripts run.
    if mermaid or mathjax:
        csp = ("default-src 'none'; script-src previewer-res:; "
               "object-src 'none'; base-uri 'none'; form-action 'none'; "
               "style-src 'unsafe-inline'; img-src file: data:; "
               "font-src data:")
    else:
        csp = ("default-src 'none'; script-src 'none'; object-src 'none'; "
               "base-uri 'none'; form-action 'none'; "
               "style-src 'unsafe-inline'; img-src file: data:; "
               "font-src data:")
    head += ("<meta http-equiv=\"Content-Security-Policy\" "
             "content=\"%s\">" % csp)
    if mermaid:
        head += ("<script src='previewer-res://mermaid.min.js'>"
                 "</script>")
        css += ".mermaid{text-align:center;}"
    if mathjax:
        # F89: the config file must load BEFORE the engine (it
        # carries the delimiters and the done marker); inline
        # scripts are CSP-blocked, so it ships as a vendor file.
        head += ("<script src='previewer-res://mathjax-config.js'>"
                 "</script>")
        head += ("<script src='previewer-res://mathjax-tex-svg.js'>"
                 "</script>")
    return ("<!DOCTYPE html><html><head>%s"
            "<style>%s</style></head><body>%s</body></html>"
            % (head, css, body))


# → REF TXT-DOC-110
def _markdown_html(text, base_dir=None, bg=None, fg=None, dark=False,
                   size_px=0, extra_css="", mermaid=False,
                   mathjax=False):
    # F83: markdown-it-py renders the document to HTML, the Obsidian
    # dialect, local images, code colors and the theme land on top –
    # WebKit only displays the result. F85: extra_css carries the
    # print additions (@page margins). F87: mermaid=True turns
    # ```mermaid fences into mermaid divs and arms the previewer-res:
    # script plus the CSP - opt-in setting, preview AND print
    # (1.18.0, F88). F89: mathjax=True arms the MathJax vendor
    # scripts and passes the flag to the math render rules via env.
    if _MDIT_HTML is None:
        raise RuntimeError("markdown-it-py missing")
    env = {}
    env["mathjax"] = bool(mathjax)
    tokens = _MDIT_HTML.parse(text)
    _md_html_callouts(tokens)
    body = _MDIT_HTML.renderer.render(tokens, _MDIT_HTML.options,
                                      env)
    body = _md_html_sanitize(body)
    body = _md_html_extras(body, base_dir)
    if mermaid:
        body = _md_mermaid_body(body)
    body = _md_html_highlight(body, dark)
    return _md_html_shell(body, bg, fg, dark, size_px, extra_css,
                          mermaid=mermaid, mathjax=mathjax)


# F83: a SECOND engine for the HTML preview – html=True passes the
# raw HTML of the document through (kbd, br, details), tasklists
# renders the checkboxes. The Pango engine above stays untouched.
# 1.19.2 (B30): breaks=True renders a single line break inside a
# paragraph as <br> - CommonMark would collapse it into a space,
# but the Pango paths and Obsidian keep the line ending, and files
# written without blank lines turned into one continuous block.
_MDIT_HTML = None
if HAVE_MDIT:
    tasklists_plugin = None
    try:
        from mdit_py_plugins.tasklists import tasklists_plugin
    except Exception as e:
        dbg("text/module-level: tasklists missing (%s)" % e)
    try:
        if HAVE_LINKIFY:
            _MDIT_HTML = MarkdownIt("gfm-like",
                                    {"html": True, "breaks": True})
        else:
            _MDIT_HTML = MarkdownIt("commonmark",
                                    {"html": True, "breaks": True})
            _MDIT_HTML.enable(["table", "strikethrough"])
        _MDIT_HTML.use(front_matter_plugin)
        _MDIT_HTML.use(footnote_plugin)
        _MDIT_HTML.use(dollarmath_plugin)
        if HAVE_DEFLIST:
            _MDIT_HTML.use(deflist_plugin)
        if tasklists_plugin is not None:
            _MDIT_HTML.use(tasklists_plugin)
        _MDIT_HTML.add_render_rule("front_matter",
                                   _md_html_render_front_matter)
        _MDIT_HTML.add_render_rule("math_inline",
                                   _md_html_render_math_inline)
        _MDIT_HTML.add_render_rule("math_block",
                                   _md_html_render_math_block)
    except Exception as e:
        dbg("text/module-level: markdown-it HTML init failed (%s) "
            "- Pango renderer stays" % e)
        _MDIT_HTML = None


# → REF TXT-DOC-109
def _markdown_markup(owner, text):
    # F67: markdown-it-py engine with the legacy line parser as
    # the fallback - on missing packages, the "legacy" config
    # switch (previewer/markdown_engine) or any render error.
    engine = "markdown-it"
    try:
        engine = getattr(owner, "_conf_markdown_engine",
                         "markdown-it") or "markdown-it"
    except Exception:
        pass
    if engine != "legacy" and _MDIT is not None:
        try:
            return _markdown_mdit_to_pango(text)
        except Exception as e:
            dbg("text/markdown-it: render failed (%s) - legacy "
                "parser" % e)
    return _markdown_to_pango(text)


# → REF TXT-DOC-11
def _html_to_text(text):
    text = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", text)
    text = re.sub(r"(?i)<br\s*/?>", "\n", text)
    text = re.sub(r"(?i)</p>", "\n\n", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = html.unescape(text)
    text = re.sub(r"[ \t]+", " ", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


# → REF TXT-EML-HTML-1
# F86: EML HTML body – sanitizing and CID resolution. Mail HTML is
# UNTRUSTED: every remote reference (http/https in src/href/...,
# CSS url(), meta refresh, <base>, <script>) is neutralized BEFORE
# the document reaches WebKit – no network request can even start
# (tracking pixels render as empty space). Inline images ride as
# data: URIs resolved from the cid: map.

_EML_CID_TOTAL_CAP = 24 * 1024 * 1024   # R4: cap for all inline parts together
# S2: only passive raster formats may be embedded from cid: parts
# (blocks active formats such as image/svg+xml or text/html).
_EML_SAFE_IMG_MIMES = frozenset((
    "image/png", "image/jpeg", "image/jpg", "image/gif",
    "image/webp", "image/bmp", "image/x-icon",
))
_EML_SAFE_DATA_IMG_RE = re.compile(
    r"^data:image/(?:png|jpeg|jpg|gif|webp|bmp|x-icon)\b", re.IGNORECASE)
_EML_BAD_URI_RE = re.compile(
    r"(?:https?:|file:|ftp:|javascript:|vbscript:|(?<![a-z0-9+.-])//|data:)",
    re.IGNORECASE)
_EML_CSP_META = (
    "<meta http-equiv=\"Content-Security-Policy\" "
    "content=\"default-src 'none'; script-src 'none'; object-src 'none'; "
    "base-uri 'none'; form-action 'none'; img-src data:; "
    "style-src 'unsafe-inline'; font-src data:\">"
)


def _eml_cid_map(msg):
    cidmap = {}
    total = 0
    try:
        for part in msg.walk():
            cid = part.get("Content-ID")
            if not cid:
                continue
            cid = str(cid).strip().strip("<>").strip()
            if not cid:
                continue
            try:
                mime = (part.get_content_type()
                        or "application/octet-stream").strip().lower()
            except Exception:
                mime = "application/octet-stream"
            if mime not in _EML_SAFE_IMG_MIMES:
                continue
            try:
                payload = part.get_payload(decode=True)
            except Exception:
                payload = None
            if not payload:
                continue
            total += len(payload)
            if total > _EML_CID_TOTAL_CAP:
                dbg("text/_eml_cid_map: inline cap reached")
                break
            cidmap[cid.lower()] = (mime, payload)
    except Exception as e:
        dbg("text/_eml_cid_map: suppressed: %s" % e)
    return cidmap


def _eml_cid_sub(match, cidmap):
    attr = match.group(1)
    if match.group(2) is not None:
        quote, cid = '"', match.group(2)
    else:
        quote, cid = "'", match.group(3)
    entry = cidmap.get(cid.strip().lower())
    placeholder = (
        attr + "=" + quote + "data:image/gif;base64,"
        "R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7"
        + quote)
    if entry is None:
        # Unknown inline part: a transparent placeholder instead of
        # a broken-image icon.
        return placeholder
    mime, payload = entry
    if (mime or "").strip().lower() not in _EML_SAFE_IMG_MIMES:
        dbg("text/_eml_cid_sub: blocked unsafe cid mime: %s" % mime)
        return placeholder
    return (attr + "=" + quote + "data:" + mime.strip().lower() + ";base64,"
            + base64.b64encode(payload).decode("ascii") + quote)


# → REF TXT-EML-HTML-1
def _eml_html_body(msg):
    # F86: the best HTML body part, decoded – None when the
    # mail has no HTML body. B28: module-level function – the
    # panel selftest imports it directly (→ REF TXT-EML-HTML-1).
    part = None
    try:
        part = msg.get_body(preferencelist=("html",))
    except Exception:
        part = None
    if part is None:
        return None
    try:
        ctype = (part.get_content_type() or "").lower()
        text = part.get_content()
    except Exception:
        try:
            raw = part.get_payload(decode=True)
            text = raw.decode(part.get_content_charset() or "utf-8",
                              "replace") if raw else ""
        except Exception as e:
            dbg("text/_eml_html_body: decode failed: %s" % e)
            return None
    if "html" not in ctype or not text.strip():
        return None
    return text


def _eml_attr_clean(match):
    # S2: decode HTML entities and strip control characters before
    # inspecting URI schemes so encodings like &#104;ttps:// or
    # protocol-relative //host cannot slip past regex filters.
    attr, quote, val = _unpack_attr_match(match)
    raw = html.unescape(val) if "&" in val else val
    low = _CTRL_WS_RE.sub("", raw).lower()
    if low.startswith("data:"):
        if _EML_SAFE_DATA_IMG_RE.match(low):
            return match.group(0)
        return "%s=%s%s" % (attr, quote, quote)
    if _EML_BAD_URI_RE.search(low):
        return "%s=%s%s" % (attr, quote, quote)
    return match.group(0)


def _eml_html_sanitize(raw_html, cidmap=None):
    # 0) strip HTML comments first (O(N)) so commented tags like
    # <!-- <head> --> cannot hijack CSP insertion in _eml_html_doc.
    text = (_HTML_COMMENT_RE.sub(" ", raw_html)
            if "<!--" in raw_html else raw_html)
    low = text.lower()
    # 1) dead markup in O(N): scripts, iframe/object/embed,
    # meta http-equiv (refresh, CSP), <base>, and <link> (B27/S2/P2).
    if any(k in low for k in _EML_DANGEROUS_HINTS):
        text = _strip_html_block_tags(
            text, ("script", "iframe", "object"), ("embed", "base", "link"),
            compiled_pat=_EML_BLOCK_TAGS_RE,
            block_set=_EML_BLOCK_TAG_SET)
        text = _EML_TAIL_TAG_RE.sub(" ", text)
        low = text.lower()
    if "<meta" in low:
        text = _EML_META_TAG_RE.sub(
            lambda m: " " if _EML_META_HTTPEQ_RE.search(m.group(0))
            else m.group(0),
            text)
    if "on" in low:
        text = _strip_event_handlers(text)
    # 2) inline images: cid: -> data: URIs (safe raster types only;
    # runs before the attribute filter so unsafe cid types never
    # pass through).
    if cidmap and "cid:" in low:
        text = _EML_CID_ATTR_RE.sub(
            lambda m: _eml_cid_sub(m, cidmap), text)
    # 3) remote, local, protocol-relative, entity-encoded and unsafe
    # data: references in HTML attributes (double/single/unquoted).
    # srcset carries SEVERAL candidates – one blocked scheme anywhere
    # empties the whole attribute (B27/S2).
    if "=" in text:
        text = _EML_BAD_ATTRS_RE.sub(_eml_attr_clean, text)
    # 4) remote/obfuscated CSS in style="..." (double/single/unquoted)
    # and <style> blocks: strips CSS comments, decodes HTML entities &
    # CSS hex escapes, neutralizes url(), image-set(), @import and
    # expression().
    if "style" in low:
        text = _STYLE_ATTR_RE.sub(_sanitize_style_attr, text)
        if "<style" in low:
            text = _EML_STYLE_TAG_RE.sub(
                lambda m: m.group(1) + _sanitize_css_text(m.group(2))
                + m.group(3),
                text)
    low_post = text.lower()
    if "url" in low_post:
        text = _css_clean_urls(text)
    if "@import" in low_post:
        text = _CSS_IMPORT_RE.sub(" ", text)
    return text


def _eml_html_doc(raw_html, extra_css=""):
    # F86/S2/P2: the mail HTML renders AS THE MAIL built it – on white
    # ground, wrapped with a strict CSP at the very start of <head>
    # so WebKit blocks any network or local-file subresource even if
    # obfuscated markup bypassed the sanitizer.
    css = ("body{background:#ffffff;color:#000000;}"
           "img,table{max-width:100%;height:auto;}"
           "p,li,td,th,dd,dt{overflow-wrap:anywhere;}"
           "pre{white-space:pre-wrap;overflow-wrap:anywhere;}")
    if extra_css:
        css += extra_css
    style = "<style>" + css + "</style>"
    # S2: strip HTML comments defensively even if called directly so
    # <!-- <head> --> or <!-- <html> --> can never trap the CSP meta.
    out = (_HTML_COMMENT_RE.sub(" ", raw_html)
           if "<!--" in raw_html else raw_html)
    if _EML_HTML_RE.search(out):
        if _EML_HEAD_RE.search(out):
            out = _EML_HEAD_RE.sub(
                lambda m: m.group(1) + _EML_CSP_META,
                out, count=1)
            if _EML_HEAD_CLOSE_RE.search(out):
                return _EML_HEAD_CLOSE_RE.sub(
                    lambda m: style + "</head>",
                    out, count=1)
            return out + style
        return _EML_HTML_RE.sub(
            lambda m: m.group(1) + "<head>" + _EML_CSP_META
            + style + "</head>",
            out, count=1)
    return ("<!DOCTYPE html><html><head><meta charset=\"utf-8\">"
            + _EML_CSP_META + style + "</head><body>"
            + out + "</body></html>")


def _same_file_uri(uri_a, uri_b):
    # S3/P2: compare two file:// URIs tolerating percent-encoding case
    # or localhost canonicalization differences across WebKit2 builds.
    if not uri_a or not uri_b:
        return False
    a = uri_a.rstrip("/")
    b = uri_b.rstrip("/")
    if a == b:
        return True
    if a.lower().startswith("file://") and b.lower().startswith("file://"):
        try:
            pa = urllib.parse.urlparse(a)
            pb = urllib.parse.urlparse(b)
            if (pa.netloc.lower() in ("", "localhost")
                    and pb.netloc.lower() in ("", "localhost")):
                return (urllib.parse.unquote(pa.path).rstrip("/")
                        == urllib.parse.unquote(pb.path).rstrip("/"))
        except Exception:
            return False
    return False


# --- E-books: EPUB, FictionBook, MOBI (stdlib only) -------------------------


# → REF TXT-DOC-12
def _xml_local(tag):
    return tag.rsplit("}", 1)[-1]


_EBOOK_CHUNK_CAP = 2 * 1024 * 1024     # R4: max bytes for OPF container documents
_EBOOK_COVER_CAP = 16 * 1024 * 1024    # R4: max bytes for cover images


# → REF TXT-DOC-13
def _meta_rows(pairs):
    return [(k, v) for k, v in pairs if v]


# → REF TXT-DOC-14
def _series_text(series, index):
    if not series:
        return None
    if index:
        return _("%s – Volume %s") % (series, index)
    return series


# → REF TXT-DOC-15
def _ebook_placeholder(w=240, h=360):
    if not HAVE_PANGOCAIRO:
        return None
    try:
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, w, h)
        cr = cairo.Context(surf)
        pat = cairo.LinearGradient(0.0, 0.0, 0.0, h)
        pat.add_color_stop_rgba(0.0, 0.90, 0.90, 0.92, 1.0)
        pat.add_color_stop_rgba(1.0, 0.76, 0.76, 0.80, 1.0)
        cr.set_source(pat)
        cr.paint()
        cr.set_source_rgba(0.62, 0.62, 0.66, 1.0)
        cr.rectangle(0, 0, w * 0.09, h)
        cr.fill()
        cr.rectangle(w * 0.18, h * 0.16, w * 0.64, h * 0.075)
        cr.fill()
        for i in range(4):
            cr.rectangle(w * 0.18, h * (0.30 + i * 0.055),
                         w * (0.64 - i * 0.06), h * 0.018)
            cr.fill()
        return Gdk.pixbuf_get_from_surface(surf, 0, 0, w, h)
    except Exception as e:
        dbg("E-book placeholder failed (%s)" % e)
        return None


# → REF TXT-DOC-16
def _epub_opf_path(zf, names):
    opf_path = None
    try:
        container = _zf_read_capped(
            zf, "META-INF/container.xml", _EBOOK_CHUNK_CAP).decode(
            "utf-8", "replace")
        m = re.search(r'full-path="([^"]+)"', container)
        if m:
            opf_path = m.group(1)
    except Exception as e:
        dbg("text/_epub_opf_path: suppressed: %s" % e)
    if not opf_path:
        for name in names:
            if name.lower().endswith(".opf"):
                opf_path = name
                break
    if not opf_path:
        raise ValueError("no OPF content file found")
    return opf_path


# → REF TXT-DOC-17
def _epub_metadata(root):
    title = author = lang = None
    manifest = {}          # id -> (href, media type)
    cover_id = None
    series = series_index = pages = None
    coll_id = None         # id of the belongs-to-collection meta (EPUB 3)
    for el in root.iter():
        tag = _xml_local(el.tag)
        if tag == "title" and title is None:
            title = (el.text or "").strip()
        elif tag == "creator" and author is None:
            author = (el.text or "").strip()
        elif tag == "language" and lang is None:
            lang = (el.text or "").strip()
        elif tag == "manifest":
            for item in el:
                if _xml_local(item.tag) != "item":
                    continue
                manifest[item.get("id")] = (
                    item.get("href"), item.get("media-type"),
                    item.get("properties") or "")
                if "cover-image" in (item.get("properties") or ""):
                    cover_id = item.get("id")
        elif tag == "meta":
            name = el.get("name") or ""
            prop = el.get("property") or ""
            if name == "cover" and cover_id is None:
                cover_id = el.get("content")
            elif name == "calibre:series" and series is None:
                series = (el.get("content") or "").strip()
            elif (name == "calibre:series_index"
                    and series_index is None):
                series_index = (el.get("content") or "").strip()
            elif prop == "belongs-to-collection" and series is None:
                series = (el.text or "").strip()
                coll_id = el.get("id")
            elif (prop == "group-position" and series_index is None
                    and (not el.get("refines") or not coll_id
                         or el.get("refines") == "#" + coll_id)):
                series_index = (el.text or "").strip()
            elif prop == "page-count" and pages is None:
                pages = (el.text or "").strip()
            elif name == "page-count" and pages is None:
                pages = (el.get("content") or "").strip()
    return (title, author, lang, manifest, cover_id,
            series, series_index, pages)


# → REF TXT-DOC-18
def _epub_cover(zf, names, base, manifest, cover_id):
    cover = None
    if cover_id in manifest:
        try:
            cover = _zf_read_capped(zf, base + manifest[cover_id][0],
                                    _EBOOK_COVER_CAP)
        except KeyError:
            cover = None
    if not cover:
        for name in names:
            low = name.rsplit("/", 1)[-1].lower()
            if "cover" in low and low.endswith(
                    (".jpg", ".jpeg", ".png", ".gif", ".webp")):
                try:
                    cover = _zf_read_capped(zf, name, _EBOOK_COVER_CAP)
                    break
                except KeyError as e:
                    dbg("text/_epub_cover: suppressed: %s" % e)
    return cover


# → REF TXT-DOC-19
def _epub_data(path):
    with zipfile.ZipFile(path) as zf:
        names = zf.namelist()
        # → REF TXT-EPUB-1
        opf_path = _epub_opf_path(zf, names)
        base = (opf_path.rsplit("/", 1)[0] + "/") if "/" in opf_path else ""
        opf_raw = _zf_read_capped(zf, opf_path, _EBOOK_CHUNK_CAP)
        # R10: OPF ships without DTD – entity guard before parsing.
        if _xml_dtd_rejected(opf_raw, "EPUB-OPF " + opf_path):
            raise ValueError("DOCTYPE in the OPF (R10 entity guard)")
        root = ElementTree.fromstring(opf_raw)
        (title, author, lang, manifest, cover_id,
         series, series_index, pages) = _epub_metadata(root)
        cover = _epub_cover(zf, names, base, manifest, cover_id)
    return (_meta_rows(((_("Book title"), title), (_("Author"), author),
                         (_("Part of a series"), _series_text(series,
                                                           series_index)),
                         (_("Number of pages"), pages),
                         (_("E-book format"), "EPUB"), (_("Language"), lang))),
            cover)


# → REF TXT-DOC-20
def _fb2_metadata(root):
    title = author = lang = None
    cover_ref = None
    series = seq_index = None
    for el in root.iter():
        tag = _xml_local(el.tag)
        if tag == "book-title" and title is None:
            title = (el.text or "").strip()
        elif tag == "author" and author is None:
            first = last = None
            for child in el:
                ct = _xml_local(child.tag)
                if ct == "first-name":
                    first = (child.text or "").strip()
                elif ct == "last-name":
                    last = (child.text or "").strip()
            author = " ".join(x for x in (first, last) if x)
        elif tag == "lang" and lang is None:
            lang = (el.text or "").strip()
        elif tag == "coverpage" and cover_ref is None:
            for child in el:
                if _xml_local(child.tag) == "image":
                    cover_ref = (child.get("l:href") or
                                 child.get("href") or "").lstrip("#")
        elif tag == "sequence" and series is None:
            series = (el.get("name") or "").strip() or None
            seq_index = (el.get("number") or "").strip() or None
    return title, author, lang, cover_ref, series, seq_index


# → REF TXT-DOC-21
def _fb2_cover(root, cover_ref):
    cover = None
    if cover_ref:
        for el in root.iter():
            if (_xml_local(el.tag) == "binary"
                    and el.get("id") == cover_ref):
                b64 = re.sub(r"\s+", "", "".join(el.itertext()))
                try:
                    cover = base64.b64decode(b64)
                except Exception:
                    cover = None
                break
    return cover


# → REF TXT-DOC-22
def _fb2_data(path):
    with open(path, "rb") as fh:
        raw = fh.read(_FB2_FILE_CAP)
    # R10: FB2 ships without DTD – entity guard before parsing.
    if _xml_dtd_rejected(raw, "FB2 " + path):
        raise ValueError("DOCTYPE in the FB2 file (R10 entity guard)")
    root = ElementTree.fromstring(raw)
    title, author, lang, cover_ref, series, seq_index = _fb2_metadata(root)
    cover = _fb2_cover(root, cover_ref)
    return (_meta_rows(((_("Book title"), title), (_("Author"), author),
                         (_("Part of a series"), _series_text(series,
                                                           seq_index)),
                         (_("E-book format"), "FB2"), (_("Language"), lang))),
            cover)


_MOBI_MAX_BYTES = 8 * 1024 * 1024   # B5: title and EXTH data sit at the file
                                    # start anyway – read only up to here


# → REF TXT-DOC-23
def _mobi_records(data):
    num_rec = struct.unpack(">H", data[76:78])[0]
    rec_offs = []
    for i in range(num_rec):
        p = 78 + 8 * i
        if p + 4 > len(data):
            break
        # PDB record entries store the offset as four big-endian
        # bytes; attributes and unique id follow after them.
        rec_offs.append(struct.unpack(">I", data[p:p + 4])[0])
    if not rec_offs:
        raise ValueError(_("no records"))
    recs = []
    for i, off in enumerate(rec_offs):
        end = rec_offs[i + 1] if i + 1 < len(rec_offs) else len(data)
        if off < end <= len(data):
            recs.append(data[off:end])
    return recs


# → REF TXT-DOC-24
def _mobi_header(recs):
    compression = 1
    encoding = "cp1252"
    first_non_book = len(recs)
    author = None
    r0 = recs[0] if recs else b""
    if len(r0) >= 24 and r0[16:20] == b"MOBI":
        compression = struct.unpack(">H", r0[0:2])[0]
        if len(r0) >= 32:
            encoding = ("utf-8"
                        if struct.unpack(">I", r0[28:32])[0] == 65001
                        else "cp1252")
        if len(r0) >= 84:
            first_non_book = struct.unpack(">I", r0[80:84])[0]
        first_non_book = max(1, min(first_non_book, len(recs)))
        # EXTH header: entry type 100 = author
        pos = r0.find(b"EXTH", 24)
        if pos >= 0 and len(r0) >= pos + 12:
            count = struct.unpack(">I", r0[pos + 8:pos + 12])[0]
            q = pos + 12
            for _i in range(count):
                if q + 8 > len(r0):
                    break
                etype, elen = struct.unpack(">II", r0[q:q + 8])
                if elen < 8 or q + elen > len(r0):
                    break
                if etype == 100:
                    author = r0[q + 8:q + elen].decode(encoding, "replace")
                q += elen
    return compression, encoding, first_non_book, author


# → REF TXT-DOC-25
def _mobi_data(path):
    with open(path, "rb") as fh:
        data = fh.read(_MOBI_MAX_BYTES)
    if len(data) < 88 or data[60:68] not in (b"BOOKMOBI", b"TEXtREAd"):
        raise ValueError("not a MOBI container")
    title = data[0:32].split(b"\x00")[0].decode("utf-8", "replace").strip()
    recs = _mobi_records(data)
    author = _mobi_header(recs)[3]
    return (_meta_rows(((_("Book title"), title), (_("Author"), author),
                         (_("E-book format"), "MOBI"))), None)


# --- Packages: DEB, RPM, Arch/Pacman (stdlib only) --------------------------

_PKG_CONTROL_CAP = 2 * 1024 * 1024      # F60: max bytes from control member
_PKG_HEADER_CAP = 4 * 1024 * 1024       # F60: max bytes from an rpm head zone
_PKG_ICON_SCAN_CAP = 8 * 1024 * 1024    # F60: decompression budget icon hunt
                                        # 0.45.1: 48 MB slowed huge packages
                                        # down – the info table does not wait
                                        # for the payload; 8 MB suffice for
                                        # the best-effort icon
_PKG_ICON_BYTES = 2 * 1024 * 1024       # F60: max bytes of one icon member
_PKG_DECOMP_CAP = 64 * 1024 * 1024      # S5: total decompressed tar scan cap
_PKG_CTRL_DECOMP_CAP = 8 * 1024 * 1024  # S5: decompressed cap for control.tar
_PKG_TAR_MEMBER_CAP = 5000              # S5: max tar members scanned
_PKG_AR_MEMBER_CAP = 64                 # S5: max ar members in a .deb


# → REF TXT-DOC-26
class _WindowReader:

    def __init__(self, fh, offset, budget, eof_on_end=False):
        self._fh = fh
        self._left = budget
        self._eof_on_end = eof_on_end
        fh.seek(offset)

    def read(self, size=-1):
        if self._left <= 0:
            if self._eof_on_end:
                return b""
            raise EOFError("F60: icon budget exhausted")
        if size < 0 or size > self._left:
            size = self._left
        data = self._fh.read(size)
        self._left -= len(data)
        return data

    def readable(self):
        return True


class _BoundedReader:
    # S5: caps DECOMPRESSED bytes read from a gzip/xz/raw stream so
    # tar bombs (including giant PAX/GNU extended headers read before
    # tarfile yields a member) cannot allocate unbounded memory.

    def __init__(self, stream, budget):
        self._stream = stream
        self._left = budget

    def read(self, size=-1):
        if size is None or size < 0:
            size = self._left + 1
        if size > self._left:
            raise EOFError("S5: decompression budget exhausted")
        data = self._stream.read(size)
        self._left -= len(data)
        return data

    def close(self):
        try:
            self._stream.close()
        except Exception:
            pass


def _tar_open_capped(raw_stream, magic, decomp_cap):
    # S5: wrap compressed streams (gz/xz) with a decompressed byte
    # budget BEFORE tarfile parses any headers (blocks PAX/tar bombs).
    if magic[:2] == b"\x1f\x8b":
        import gzip
        decomp = gzip.GzipFile(fileobj=raw_stream, mode="rb")
    elif magic[:6] == b"\xfd7zXZ\x00":
        import lzma
        decomp = lzma.LZMAFile(raw_stream, mode="rb")
    elif magic[:4] == b"\x28\xb5\x2f\xfd":
        return None, None
    else:
        decomp = raw_stream
    bounded = _BoundedReader(decomp, decomp_cap)
    try:
        return tarfile.open(fileobj=bounded, mode="r|"), bounded
    except Exception:
        bounded.close()
        raise


def _tar_strip_prefix(name):
    # Strip leading "./" path prefixes without eating dotfiles like
    # ".PKGINFO" (str.lstrip("./") stripped the dot from .PKGINFO).
    s = name or ""
    while s.startswith("./"):
        s = s[2:]
    return s.lstrip("/")


def _tar_read_member_capped(tf, member, limit):
    # S5: only extract regular files within limit bytes; prevents
    # NoneType crashes on symlinks/dirs and OOM on tar bombs.
    if not member.isfile() or member.size < 0 or member.size > limit:
        return None
    ef = tf.extractfile(member)
    if ef is None:
        return None
    try:
        raw = ef.read(limit + 1)
    finally:
        try:
            ef.close()
        except Exception:
            pass
    if len(raw) > limit:
        return None
    return raw


# → REF TXT-DOC-28
def _pkg_icon_score(name, size):
    low = name.lower()
    if size < 0 or size > _PKG_ICON_BYTES or not low.endswith(
            (".png", ".jpg", ".jpeg")):
        return None
    if "/icons/" not in low and "/pixmaps/" not in low:
        return None
    score = 0
    if "48x48" in low:
        score -= 2
    if "/apps/" in low:
        score -= 1
    return score


# → REF TXT-DOC-29
def _deb_control_fields(raw):
    fields = {}
    cur = None
    for line in raw.decode("utf-8", "replace").splitlines():
        if line[:1] in (" ", "\t"):
            if cur is not None:
                txt = line.strip()
                fields[cur] += "\n" + ("\n" if txt == "." else txt)
        elif ":" in line:
            key, _sep, val = line.partition(":")
            cur = key.strip()
            if cur:
                fields.setdefault(cur, val.strip())
    return fields


# → REF TXT-DOC-30
def _kb_size(kb):
    try:
        return human_size(int(kb) * 1024)
    except (TypeError, ValueError):
        return None


# → REF TXT-DOC-31
def _deb_rows(fields):
    short, sep, long = (fields.get("Description") or "").partition("\n")
    rows = [(_("Package name"), fields.get("Package")),
            (_("Version"), fields.get("Version")),
            (_("Architecture"), fields.get("Architecture")),
            (_("Package format"), "DEB"),
            (_("Section"), fields.get("Section")),
            (_("Short description"), short.strip()),
            (_("Description"), long.strip("\n").strip()),
            (_("Installed size"), _kb_size(fields.get("Installed-Size"))),
            (_("Dependencies"), fields.get("Depends")),
            (_("Recommendations"), fields.get("Recommends")),
            (_("Maintainer"), fields.get("Maintainer")),
            (_("Homepage"), fields.get("Homepage"))]
    return _meta_rows(rows)


# → REF TXT-DOC-32
def _deb_icon(path, member):
    offset, size, name = member
    if size <= 0:
        return None
    budget = min(size, _PKG_ICON_SCAN_CAP)
    with open(path, "rb") as fh:
        fh.seek(offset)
        magic = fh.read(min(6, budget))
        tf, bounded = _tar_open_capped(
            _WindowReader(fh, offset, budget,
                          eof_on_end=(size <= _PKG_ICON_SCAN_CAP)),
            magic, _PKG_DECOMP_CAP)
        if tf is None:
            return None
        best = None
        scanned = 0
        count = 0
        try:
            for m in tf:
                count += 1
                if count > _PKG_TAR_MEMBER_CAP:
                    break
                if m.size < 0 or m.size > _PKG_DECOMP_CAP - scanned:
                    break
                scanned += m.size
                if not m.isfile():
                    continue
                score = _pkg_icon_score(
                    _tar_strip_prefix(m.name), m.size)
                if score is None or (best is not None and score >= best[0]):
                    continue
                raw = _tar_read_member_capped(tf, m, _PKG_ICON_BYTES)
                if raw is None:
                    continue
                best = (score, raw)
                if best[0] <= -3:
                    break
        finally:
            try:
                tf.close()
            except Exception:
                pass
            bounded.close()
        return best[1] if best else None


# → REF TXT-DOC-33
def _deb_data(path):
    control = None
    data_member = None
    with open(path, "rb") as fh:
        if fh.read(8) != b"!<arch>\n":
            raise ValueError("not a Debian package (ar magic missing)")
        ar_count = 0
        while ar_count < _PKG_AR_MEMBER_CAP:
            head = fh.read(60)
            if len(head) < 60:
                break
            ar_count += 1
            # 0.45.1: IEEE ar names often end with a slash
            # ('control.tar.gz/') – rstrip("/") or no member
            # dispatch matches (compression: sniffing, not name).
            name = head[0:16].decode("ascii", "replace").strip()
            name = name.rstrip("/")
            try:
                size = int(head[48:58].decode("ascii", "replace").strip())
            except ValueError:
                raise ValueError("ar member header unreadable")
            if size < 0:
                raise ValueError("ar member size negative")
            body = fh.tell()
            if name.startswith("control.tar"):
                raw = fh.read(min(size, _PKG_CONTROL_CAP))
                tf = bounded = None
                try:
                    tf, bounded = _tar_open_capped(
                        io.BytesIO(raw), raw[:6], _PKG_CTRL_DECOMP_CAP)
                    if tf is None:
                        raise ValueError("control.tar.zst – zstd is not a "
                                         "stdlib capability")
                    scanned = 0
                    count = 0
                    for m in tf:
                        count += 1
                        if count > _PKG_TAR_MEMBER_CAP:
                            break
                        if (m.size < 0
                                or m.size > _PKG_CTRL_DECOMP_CAP - scanned):
                            break
                        scanned += m.size
                        if (m.isfile()
                                and _tar_strip_prefix(m.name) == "control"):
                            control = _tar_read_member_capped(
                                tf, m, _PKG_CONTROL_CAP)
                            if control is None:
                                raise ValueError(
                                    "control member exceeds size cap")
                            break
                except EOFError:
                    raise ValueError("control archive exceeds size cap")
                finally:
                    if tf is not None:
                        try:
                            tf.close()
                        except Exception:
                            pass
                    if bounded is not None:
                        bounded.close()
            elif name.startswith("data.tar"):
                data_member = (body, size, name)
            fh.seek(body + size + size % 2)
    if control is None:
        raise ValueError("no control file in the package")
    rows = _deb_rows(_deb_control_fields(control))
    icon = None
    if data_member is not None:
        try:
            icon = _deb_icon(path, data_member)
        except Exception as e:
            dbg("F60 deb icon: suppressed: %s" % e)
    return rows, icon


# → REF TXT-DOC-34
def _rpm_section(data, pos):
    if pos < 0 or pos + 16 > len(data) or data[pos:pos + 3] != b"\x8e\xad\xe8":
        raise ValueError(_("RPM header magic missing at offset %d") % pos)
    n, size = struct.unpack(">II", data[pos + 8:pos + 16])
    i0 = pos + 16
    if i0 + 16 * n + size > len(data):
        raise ValueError(_("RPM header larger than the read buffer"))
    index = [struct.unpack(">IIII", data[i0 + 16 * i:i0 + 16 * i + 16])
             for i in range(n)]
    store = data[i0 + 16 * n:i0 + 16 * n + size]
    return index, store, i0 + 16 * n + size


# → REF TXT-DOC-35
def _rpm_value(index, store, tag):
    for (t, typ, off, cnt) in index:
        if t != tag or off >= len(store):
            continue
        # RPM header types: 6 = STRING, 8 = STRING_ARRAY, 9 = I18NSTRING,
        # 4 = INT32 (unsigned uint32 in RPM spec). Bound decode slices to
        # avoid Pango/memory stalls on crafted NUL-less blobs.
        if typ in (6, 9):
            chunk = store[off:off + 65536]
            return chunk.split(b"\x00", 1)[0].decode("utf-8", "replace")[:16384]
        if typ == 8:
            if not cnt or cnt <= 0:
                return None
            cap = min(cnt, 4096)
            chunk = store[off:off + 262144]
            parts = chunk.split(b"\x00", cap)[:cap]
            out = [p.decode("utf-8", "replace")[:512] for p in parts if p]
            return out or None
        if typ == 4 and off + 4 <= len(store):
            return struct.unpack(">I", store[off:off + 4])[0]
    return None


# → REF TXT-DOC-36
def _rpm_rows(index, store):
    def s(tag):
        val = _rpm_value(index, store, tag)
        return val.strip() if isinstance(val, str) and val.strip() else None
    ver, rel = s(1001), s(1002)
    version = "%s-%s" % (ver, rel) if ver and rel else (ver or rel)
    size = _rpm_value(index, store, 1009)
    size = human_size(size) if (isinstance(size, int) and size >= 0) else None
    reqs = _rpm_value(index, store, 1049)
    if isinstance(reqs, list):
        reqs = ", ".join(r for r in reqs if not r.startswith(
            ("rpmlib(", "config(", "rtld(")))[:16384]
    else:
        reqs = None
    rows = [(_("Package name"), s(1000)),
            (_("Version"), version),
            (_("Architecture"), s(1022)),
            (_("Package format"), "RPM"),
            (_("Summary"), s(1004)),
            (_("Description"), s(1005)),
            (_("Group"), s(1016)),
            (_("License"), s(1014)),
            (_("Installed size"), size),
            (_("Dependencies"), reqs),
            (_("Maintainer"), s(1015)),
            (_("Homepage"), s(1020))]
    return _meta_rows(rows)


# → REF TXT-DOC-37
def _rpm_data(path):
    open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, open_flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError("not a regular RPM file")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            data = fh.read(_PKG_HEADER_CAP)
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
    if len(data) < 96 or data[0:4] != b"\xed\xab\xee\xdb":
        raise ValueError("not an RPM (lead magic missing)")
    _sig_idx, _sig_store, end = _rpm_section(data, 96)
    pos = end + (-end) % 8
    try:
        index, store, _end = _rpm_section(data, pos)
    except ValueError:
        index, store, _end = _rpm_section(data, end + (-end) % 16)
    return _rpm_rows(index, store), None


# → REF TXT-DOC-38
def _pkginfo_fields(raw):
    single = {}
    multi = {"depend": [], "optdepend": [], "makedepend": [],
             "license": [], "group": []}
    for line in raw.decode("utf-8", "replace").splitlines():
        if "=" not in line:
            continue
        key, _sep, val = line.partition("=")
        key, val = key.strip(), val.strip()
        if not key or not val:
            continue
        if key in multi:
            multi[key].append(val)
        else:
            single.setdefault(key, val)
    return single, multi


# → REF TXT-DOC-39
def _pkg_rows(single, multi):
    ver, rel = single.get("pkgver"), single.get("pkgrel")
    version = "%s-%s" % (ver, rel) if ver and rel else (ver or rel)
    try:
        size = human_size(int(single.get("size")))
    except (TypeError, ValueError):
        size = None
    rows = [(_("Package name"), single.get("pkgname")),
            (_("Version"), version),
            (_("Architecture"), single.get("arch")),
            (_("Package format"), "Pacman"),
            (_("Short description"), single.get("pkgdesc")),
            (_("Installed size"), size),
            (_("Dependencies"), ", ".join(multi["depend"])),
            (_("Optional dependencies"), ", ".join(multi["optdepend"])),
            (_("License"), ", ".join(multi["license"])),
            (_("Maintainer"), single.get("packager")),
            (_("Homepage"), single.get("url"))]
    return _meta_rows(rows)


# → REF TXT-DOC-40
def _pkg_data(path):
    if path.lower().endswith(".pkg.tar.zst"):
        raise ValueError("pkg.tar.zst – zstd is not a stdlib capability")
    single = None
    multi = {}
    best = None
    with open(path, "rb") as fh:
        magic = fh.read(6)
        tf = bounded = None
        scanned = 0
        count = 0
        try:
            tf, bounded = _tar_open_capped(
                _WindowReader(fh, 0, _PKG_ICON_SCAN_CAP),
                magic, _PKG_DECOMP_CAP)
            if tf is None:
                raise ValueError(
                    "pkg.tar.zst – zstd is not a stdlib capability")
            for m in tf:
                count += 1
                if count > _PKG_TAR_MEMBER_CAP:
                    break
                if m.size < 0 or m.size > _PKG_DECOMP_CAP - scanned:
                    break
                scanned += m.size
                if not m.isfile():
                    continue
                name = _tar_strip_prefix(m.name)
                if name == ".PKGINFO" and single is None:
                    raw = _tar_read_member_capped(
                        tf, m, _PKG_CONTROL_CAP)
                    if raw is None:
                        raise ValueError(".PKGINFO exceeds size cap")
                    single, multi = _pkginfo_fields(raw)
                else:
                    score = _pkg_icon_score(name, m.size)
                    if (score is None or (best is not None
                                         and score >= best[0])):
                        continue
                    raw = _tar_read_member_capped(
                        tf, m, _PKG_ICON_BYTES)
                    if raw is None:
                        continue
                    best = (score, raw)
                    if best[0] <= -3 and single is not None:
                        break
        except ValueError:
            raise
        except Exception as e:
            dbg("F60 pkg stream: suppressed: %s" % e)
        finally:
            if tf is not None:
                try:
                    tf.close()
                except Exception:
                    pass
            if bounded is not None:
                bounded.close()
    if single is None:
        raise ValueError("no .PKGINFO in the package")
    return _pkg_rows(single, multi), (best[1] if best else None)


# → REF TXT-DOC-41
def _package_placeholder(fmt, w=240, h=200):
    if not HAVE_PANGOCAIRO:
        return None
    try:
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, w, h)
        cr = cairo.Context(surf)
        pat = cairo.LinearGradient(0.0, 0.0, 0.0, h)
        pat.add_color_stop_rgba(0.0, 0.90, 0.90, 0.92, 1.0)
        pat.add_color_stop_rgba(1.0, 0.76, 0.76, 0.80, 1.0)
        cr.set_source(pat)
        cr.paint()
        cr.set_source_rgba(0.62, 0.62, 0.66, 1.0)
        cr.rectangle(w * 0.18, h * 0.22, w * 0.64, h * 0.10)
        cr.fill()
        cr.rectangle(w * 0.22, h * 0.32, w * 0.56, h * 0.46)
        cr.fill()
        pl = PangoCairo.create_layout(cr)
        pl.set_text(fmt, -1)
        pl.set_font_description(
            Pango.FontDescription.from_string("Sans Bold 28"))
        pw, ph = pl.get_size()
        cr.set_source_rgba(0.35, 0.35, 0.40, 1.0)
        cr.move_to((w - pw / 1024.0) / 2.0,
                   h * 0.55 - ph / 1024.0 / 2.0)
        PangoCairo.show_layout(cr, pl)
        return Gdk.pixbuf_get_from_surface(surf, 0, 0, w, h)
    except Exception as e:
        dbg("Package placeholder failed (%s)" % e)
        return None


# --- Fonts: waterfall for TrueType/OpenType (stdlib) -------------------------

_FONT_SIZES = (8, 11, 14, 18, 24, 36)
_FONT_SAMPLE_TEXT = ("The quick brown fox jumps over the "
                     "lazy dog")
# Process state (no global keyword, project convention): temp dir
# for the fontconfig takeover, taken-over paths, ordered copy list.
_FONT_STATE = {"tmpdir": None, "added": set(), "copies": [],
               "atexit": False}


def _font_cleanup_tmpdir():
    # B1: remove the per-process fontconfig scratch directory on exit
    # so Nemo restarts never leave orphaned /tmp/previewer-font-* dirs.
    td = _FONT_STATE.get("tmpdir")
    if td:
        _FONT_STATE["tmpdir"] = None
        _FONT_STATE["copies"] = []
        _FONT_STATE["added"].clear()
        try:
            shutil.rmtree(td, ignore_errors=True)
        except Exception:
            pass


def _font_ensure_tmpdir():
    state = _FONT_STATE
    if state["tmpdir"] is None:
        state["tmpdir"] = tempfile.mkdtemp(prefix="previewer-font-")
        if not state["atexit"]:
            atexit.register(_font_cleanup_tmpdir)
            state["atexit"] = True
    return state["tmpdir"]
# R5: cap the temp dir at 64 copies – fontconfig keeps deleted
# fonts in memory until the process ends; the dir must not grow forever.
_FONT_COPY_LIMIT = 64
# F11: collection cap – more faces would flood the preview.
_TTC_FACE_CAP = 8
# B26: font files are < 50 MB in practice – a larger "font" is not
# worth the memory (the read in _font_faces is capped accordingly).
_FONT_READ_CAP = 64 * 1024 * 1024
# B25/S5: per-table and total inflate caps for WOFF1 – a lying olen
# or many mid-sized tables inflating together must not exhaust RAM.
_WOFF_TABLE_CAP = 64 * 1024 * 1024
_WOFF_TOTAL_CAP = 64 * 1024 * 1024


# → REF TXT-FONT-4
def _zlib_decompress_capped(data, expected):
    # B25: bounded inflate – the decompressor stops at
    # expected+1 bytes, the length check in _woff1_to_sfnt rejects
    # everything that does not match exactly; zlib.error (corrupt
    # stream) propagates like zlib.decompress did.
    return zlib.decompressobj().decompress(data, max(expected, 1) + 1)


# → REF TXT-DOC-99
def _woff1_to_sfnt(data):
    # F11: WOFF1 (wOFF) packs zlib-compressed sfnt tables –
    # rebuild a plain sfnt (WOFF2/wOF2 is NOT supported).
    if len(data) < 44 or data[0:4] != b"wOFF":
        raise ValueError("not a WOFF1 file")
    if data[4:8] == b"ttcf":
        raise ValueError("WOFF1 cannot wrap a collection")
    flavor = data[4:8]
    num_tables = int.from_bytes(data[12:14], "big")
    if num_tables == 0 or 44 + 20 * num_tables > len(data):
        raise ValueError("WOFF directory broken")
    # S5: validate all directory entries and total decompressed size
    # BEFORE inflating any table so multi-table bombs abort in O(n).
    entries_meta = []
    total_out = 12 + 16 * num_tables
    if total_out > _WOFF_TOTAL_CAP:
        raise ValueError("WOFF total size too large")
    dir_end = 44 + 20 * num_tables
    for i in range(num_tables):
        p = 44 + 20 * i
        tag, toff, clen, olen, cks = struct.unpack(
            ">4sIIII", data[p:p + 20])
        if toff < dir_end or toff + clen > len(data):
            raise ValueError("WOFF table out of range")
        if clen > olen:
            raise ValueError("WOFF table lengths invalid")
        if olen > _WOFF_TABLE_CAP:
            raise ValueError("WOFF table too large")
        total_out += olen + ((-olen) % 4)
        if total_out > _WOFF_TOTAL_CAP:
            raise ValueError("WOFF total size too large")
        entries_meta.append((tag, toff, clen, olen, cks))
    tables = []
    for tag, toff, clen, olen, cks in entries_meta:
        raw = data[toff:toff + clen]
        if clen != olen:
            raw = _zlib_decompress_capped(raw, olen)
        if len(raw) != olen:
            raise ValueError("WOFF table broken")
        tables.append((tag, cks, raw))
    # Tables sorted by tag, data padded to 4 bytes each.
    tables.sort(key=lambda t: t[0])
    n = len(tables)
    sr = 1
    while sr * 2 <= n:
        sr *= 2
    out = bytearray(flavor)
    out += struct.pack(">HHHH", n, sr * 16, sr.bit_length() - 1,
                       n * 16 - sr * 16)
    pos = 12 + 16 * n
    entries = bytearray()
    body = bytearray()
    for tag, cks, raw in tables:
        entries += struct.pack(">4sIII", tag, cks, pos, len(raw))
        body += raw
        pad = (-len(raw)) % 4
        body += b"\x00" * pad
        pos += len(raw) + pad
    return bytes(out + entries + body)


# → REF TXT-DOC-100
def _sfnt_face_names(data, offset):
    # Name table of ONE sfnt face (TTC: every face has its own
    # directory at its own offset).
    if offset + 12 > len(data):
        raise ValueError("face offset broken")
    num_tables = int.from_bytes(data[offset + 4:offset + 6], "big")
    name_off = name_len = 0
    for i in range(num_tables):
        p = offset + 12 + 16 * i
        if p + 16 > len(data):
            break
        ttag, _cksum, toff, tlen = struct.unpack(">4sIII", data[p:p + 16])
        if ttag == b"name":
            name_off, name_len = toff, tlen
            break
    if not name_off:
        raise ValueError("name table missing")
    end = min(len(data), name_off + name_len)
    count = int.from_bytes(data[name_off + 2:name_off + 4], "big")
    stroff = int.from_bytes(data[name_off + 4:name_off + 6], "big")
    recs = {}
    for i in range(count):
        p = name_off + 6 + 12 * i
        if p + 12 > end:
            break
        plat, _enc, _lang, nid, ln, off2 = struct.unpack(
            ">6H", data[p:p + 12])
        s = name_off + stroff + off2
        if s + ln > end:
            continue
        raw = data[s:s + ln]
        try:
            if plat in (0, 3):            # Unicode or Windows: UTF-16BE
                text = raw.decode("utf-16-be", "replace")
            else:                          # Mac etc.: roughly Latin-1
                text = raw.decode("latin-1", "replace")
        except Exception:
            continue
        text = text.strip("\x00 ").strip()
        if text:
            recs.setdefault(nid, text)
    family = recs.get(1) or recs.get(16) or recs.get(4)
    style = recs.get(2) or recs.get(17)
    if not family:
        raise ValueError("no family name in the file")
    return family, style or "Regular"


# → REF TXT-DOC-42
def _font_faces(path):
    # F11: WOFF1 rebuilt to sfnt, collections list EVERY face.
    # B26: the read is capped – a multi-GB "font" file must not
    # land in memory in one piece.
    with open(path, "rb") as fh:
        data = fh.read(_FONT_READ_CAP + 1)
    if len(data) > _FONT_READ_CAP:
        raise ValueError("font file too large (cap 64 MB)")
    if len(data) < 12:
        raise ValueError("file too small")
    tag = data[0:4]
    reg = path
    if tag == b"wOFF":
        # F11: Fontconfig cannot read WOFF – the rebuilt sfnt is
        # parked in the font temp dir (→ REF TXT-FONT-3).
        sfnt = _woff1_to_sfnt(data)
        state = _FONT_STATE
        tmpdir = _font_ensure_tmpdir()
        stem = os.path.splitext(os.path.basename(path))[0]
        digest = hashlib.sha1(os.path.abspath(path).encode(
            "utf-8", "replace")).hexdigest()[:8]
        reg = os.path.join(tmpdir, "%s-%s.ttf" % (stem, digest))
        if not os.path.exists(reg):
            with open(reg, "wb") as fh:
                fh.write(sfnt)
            # → REF TXT-FONT-1 (R5 temp dir cap)
            state["copies"].append(reg)
            while len(state["copies"]) > _FONT_COPY_LIMIT:
                old = state["copies"].pop(0)
                try:
                    os.unlink(old)
                except Exception as e:
                    dbg("text/_font_faces: suppressed: %s" % e)
        data = sfnt
        tag = data[0:4]
        fmt = ("OpenType (CFF)" if tag == b"OTTO" else "TrueType")
        fmt += _(" (WOFF)")
        faces = [_sfnt_face_names(data, 0)]
    elif tag == b"wOF2":
        raise ValueError(_("WOFF2 is not supported"))
    elif tag == b"ttcf":
        num = int.from_bytes(data[8:12], "big")
        if num == 0:
            raise ValueError("collection without fonts")
        faces = []
        for i in range(num):
            p = 12 + 4 * i
            if p + 4 > len(data):
                raise ValueError("collection offset broken")
            off = int.from_bytes(data[p:p + 4], "big")
            try:
                faces.append(_sfnt_face_names(data, off))
            except Exception:
                pass          # one broken face does not kill all
        if not faces:
            raise ValueError("no readable font in the collection")
        first = int.from_bytes(data[12:16], "big")
        fmt = ("OpenType-Collection (CFF)"
               if data[first:first + 4] == b"OTTO"
               else "TrueType-Collection")
    elif tag == b"OTTO":
        fmt = "OpenType (CFF)"
        faces = [_sfnt_face_names(data, 0)]
    elif tag in (b"true", b"\x00\x01\x00\x00"):
        fmt = "TrueType"
        faces = [_sfnt_face_names(data, 0)]
    else:
        raise ValueError("not a TrueType/OpenType file")
    return reg, fmt, faces


# → REF TXT-DOC-43
def _fc_add_font_file(path):
    state = _FONT_STATE
    if path in state["added"]:
        return True
    try:
        tmpdir = _font_ensure_tmpdir()
        # F11: rebuilt WOFF sfnts already live in the temp dir –
        # no second copy of them.
        if os.path.dirname(os.path.abspath(path)) != tmpdir:
            # Target name with a hash of the SOURCE path: two fonts
            # with the same file name must not clash (B1) – first
            # copy would win.
            stem, ext = os.path.splitext(os.path.basename(path))
            digest = hashlib.sha1(os.path.abspath(path).encode(
                "utf-8", "replace")).hexdigest()[:8]
            dest = os.path.join(tmpdir, "%s-%s%s" % (stem, digest, ext))
            if not os.path.exists(dest):
                shutil.copy2(path, dest)
                # → REF TXT-FONT-1
                state["copies"].append(dest)
                while len(state["copies"]) > _FONT_COPY_LIMIT:
                    old = state["copies"].pop(0)
                    try:
                        os.unlink(old)
                    except Exception as e:
                        dbg("text/_fc_add_font_file: suppressed: %s" % e)
        lib = ctypes.CDLL(ctypes.util.find_library("fontconfig")
                          or "libfontconfig.so.1")
        res = lib.FcConfigAppFontAddDir(
            None, state["tmpdir"].encode("utf-8"))
        if res:
            state["added"].add(path)
            return True
        return False
    except Exception:
        return False


# → REF TXT-DOC-44
def _font_known(font_map, family):
    try:
        low = family.lower()
        for fam in font_map.list_families():
            if (fam.get_name() or "").lower() == low:
                return True
        return False
    except Exception:
        return True      # check impossible – do not block


# → REF TXT-DOC-97
def _font_waterfall_pixbuf(family, fctx, fg, text, target_w):
    # Waterfall surface at native 1x logical width – sharp Pango
    # hinting, 4x fewer pixels than 2x supersampling, and wrap
    # inset by 2*pad so right-edge glyphs never clip (F68).
    surf_w = max(160, int(target_w))
    pad = 8
    wrap_w = max(80, surf_w - 2 * pad)
    tag_fd = Pango.FontDescription()
    tag_fd.set_size(9 * Pango.SCALE)
    pairs = []
    total_h = 2 * pad
    for size in _FONT_SIZES:
        tag_l = Pango.Layout.new(fctx)
        tag_l.set_font_description(tag_fd)
        tag_l.set_text(_("%d pt") % size, -1)
        text_fd = Pango.FontDescription()
        text_fd.set_family(family)
        text_fd.set_size(size * Pango.SCALE)
        text_l = Pango.Layout.new(fctx)
        text_l.set_font_description(text_fd)
        # F12: the sample text comes from the configuration –
        # editable in the "Fonts" section (→ REF TXT-FONT-2).
        text_l.set_text(text, -1)
        text_l.set_width(wrap_w * Pango.SCALE)
        text_l.set_wrap(Pango.WrapMode.WORD_CHAR)
        pairs.append((tag_l, text_l))
        total_h += tag_l.get_pixel_size()[1]
        total_h += text_l.get_pixel_size()[1]
        total_h += 6
    surf_h = max(1, min(total_h, MAX_IMAGE_HEIGHT * 2))
    surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, surf_w, surf_h)
    cr = cairo.Context(surf)
    y = pad
    for tag_l, text_l in pairs:
        if y >= surf_h:
            break
        cr.set_source_rgba(fg[0], fg[1], fg[2], 0.55)
        cr.move_to(pad, y)
        PangoCairo.show_layout(cr, tag_l)
        y += tag_l.get_pixel_size()[1]
        if y >= surf_h:
            break
        cr.set_source_rgba(fg[0], fg[1], fg[2], 1.0)
        cr.move_to(pad, y)
        PangoCairo.show_layout(cr, text_l)
        y += text_l.get_pixel_size()[1] + 6
    return Gdk.pixbuf_get_from_surface(surf, 0, 0, surf_w, surf_h)


# ============================ Renderer: text ================================


# --- vCard (F7): parser and card helpers ------------------------------------

# → REF TXT-DOC-45
def _vcard_unfold(text):
    out = []
    for line in text.split("\n"):
        line = line.rstrip("\r")
        if not out:
            out.append(line)
        elif line[:1] in (" ", "\t"):
            out[-1] += line[1:]
        elif (out[-1].endswith("=")
                and "QUOTED-PRINTABLE" in out[-1].upper()):
            out[-1] = out[-1][:-1] + line
        else:
            out.append(line)
    return out


# → REF TXT-DOC-46
def _vcard_split(line):
    idx = line.find(":")
    if idx < 0:
        return None
    head, value = line[:idx], line[idx + 1:]
    parts = head.split(";")
    name = parts[0].strip().upper()
    if "." in name:
        # vCard 3.0 group prefix (item1.TEL): strip it
        name = name.split(".")[-1]
    params = {}
    for p in parts[1:]:
        p = p.strip()
        if not p:
            continue
        if "=" in p:
            key, raw = p.split("=", 1)
            params.setdefault(key.strip().upper(), []).extend(
                v.strip().upper() for v in raw.split(","))
        else:
            params.setdefault("TYPE", []).append(p.upper())
    return name, params, value


# → REF TXT-DOC-47
def _vcard_parse(text):
    cards, cur = [], None
    for line in _vcard_unfold(text):
        up = line.strip().upper()
        if up.startswith("BEGIN:VCARD"):
            cur = []
        elif up.startswith("END:VCARD"):
            if cur is not None:
                cards.append(cur)
            cur = None
        elif cur is not None and ":" in line:
            prop = _vcard_split(line)
            if prop is None:
                continue
            name, params, value = prop
            if "QUOTED-PRINTABLE" in params.get("ENCODING", []):
                charset = (params.get("CHARSET", ["utf-8"])[0]
                           or "utf-8").lower()
                try:
                    value = quopri.decodestring(
                        value.encode("latin-1", "replace")
                    ).decode(charset, "replace")
                except Exception as e:
                    dbg("text/_vcard_parse: suppressed: %s" % e)
            cur.append((name, params, value))
    return cards


# → REF TXT-DOC-48
def _vcard_unescape(v):
    return (v.replace("\\n", "\n").replace("\\N", "\n")
             .replace("\\,", ",").replace("\\;", ";")
             .replace("\\\\", "\\"))


# → REF TXT-DOC-49
def _vcard_props(card, name):
    return [(params, value) for (n, params, value) in card
            if n == name]


# → REF TXT-DOC-50
def _vcard_first(card, name):
    for params, value in _vcard_props(card, name):
        v = _vcard_unescape(value).strip()
        if v:
            return v
    return ""


# → REF TXT-DOC-51
def _vcard_display_name(card):
    v = _vcard_first(card, "FN")
    if v:
        return v
    for params, value in _vcard_props(card, "N"):
        parts = [_vcard_unescape(p).strip() for p in value.split(";")]
        parts += [""] * (5 - len(parts))
        name = " ".join(x for x in (parts[3], parts[1], parts[0]) if x)
        if name:
            return name
    return _vcard_first(card, "NICKNAME") or _("(no name)")


_VCARD_TEL_LABELS = (("CELL", "Mobile"), ("HOME", "Home"),
                     ("WORK", "Work"), ("FAX", "Fax"),
                     ("VOICE", "Phone"))


# → REF TXT-DOC-52
def _vcard_tel_label(params):
    types = set(params.get("TYPE", []))
    for key, label in _VCARD_TEL_LABELS:
        if key in types:
            return _(label)
    return _("Phone")


# → REF TXT-DOC-53
def _vcard_adr(value):
    parts = [_vcard_unescape(p).strip() for p in value.split(";")]
    parts += [""] * (7 - len(parts))
    street, city = parts[1], parts[3]
    region, zipcode, country = parts[4], parts[5], parts[6]
    line = ", ".join(x for x in (street, " ".join(
        y for y in (zipcode, city) if y)) if x)
    tail = ", ".join(x for x in (region, country) if x)
    return " – ".join(x for x in (line, tail) if x)


# → REF TXT-DOC-54
def _vcard_bday(value):
    v = value.strip()
    if re.fullmatch(r"\d{8}", v):
        return "%s.%s.%s" % (v[6:8], v[4:6], v[0:4])
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", v):
        return "%s.%s.%s" % (v[8:10], v[5:7], v[0:4])
    return v


# → REF TXT-DOC-55
def _vcard_photo(card):
    for params, value in _vcard_props(card, "PHOTO"):
        encs = params.get("ENCODING", []) + params.get("TYPE", [])
        if "B" in encs or "BASE64" in encs:
            try:
                return base64.b64decode(re.sub(r"\s+", "", value))
            except Exception:
                continue
        raw = value.strip()
        vals = params.get("VALUE", [])
        looks_uri = ("URI" in vals or "URL" in vals or "URI" in encs
                     or raw[:5].upper() == "FILE:" or raw[:1] == "/")
        if not looks_uri:
            continue
        try:
            path = (GLib.filename_from_uri(raw)[0]
                    if raw[:5].upper() == "FILE:" else raw)
            if path and os.path.isfile(path):
                with open(path, "rb") as fh:
                    return fh.read(16 * 1024 * 1024)
        except Exception:
            continue
    return None


# → REF TXT-DOC-56
def _vcard_circle(pb, size=160):
    try:
        w, h = pb.get_width(), pb.get_height()
        if w < 1 or h < 1:
            return None
        side = min(w, h)
        pb = pb.new_subpixbuf((w - side) // 2, (h - side) // 2,
                              side, side)
        pb = pb.scale_simple(size, size, GdkPixbuf.InterpType.BILINEAR)
        if pb is None or not HAVE_PANGOCAIRO:
            return pb
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, size, size)
        cr = cairo.Context(surf)
        cr.arc(size / 2.0, size / 2.0, size / 2.0 - 1.0,
               0.0, 2 * math.pi)
        cr.clip()
        Gdk.cairo_set_source_pixbuf(cr, pb, 0, 0)
        cr.paint()
        out = Gdk.pixbuf_get_from_surface(surf, 0, 0, size, size)
        return out if out is not None else pb
    except Exception as e:
        dbg("vCard circle mask failed (%s) – square photo" % e)
        return pb


# → REF TXT-DOC-57
def _vcard_placeholder(size=160):
    if not HAVE_PANGOCAIRO:
        return None
    try:
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, size, size)
        cr = cairo.Context(surf)
        half = size / 2.0
        cr.arc(half, half, half, 0.0, 2 * math.pi)
        cr.clip()
        pat = cairo.LinearGradient(0.0, 0.0, 0.0, size)
        pat.add_color_stop_rgba(0.0, 0.90, 0.90, 0.92, 1.0)
        pat.add_color_stop_rgba(1.0, 0.76, 0.76, 0.80, 1.0)
        cr.set_source(pat)
        cr.paint()
        cr.set_source_rgba(0.62, 0.62, 0.66, 1.0)
        cr.arc(half, half - size * 0.10, size * 0.19,
               0.0, 2 * math.pi)
        cr.fill()
        cr.arc(half, half + size * 0.42, size * 0.34,
               math.pi, 2 * math.pi)
        cr.fill()
        return Gdk.pixbuf_get_from_surface(surf, 0, 0, size, size)
    except Exception as e:
        dbg("vCard placeholder failed (%s) – icon fallback" % e)
        return None


# --- LDIF (F7): address book exports as cards --------------------------------

# → REF TXT-DOC-58
def _ldif_unfold(text):
    out = []
    for line in text.split("\n"):
        line = line.rstrip("\r")
        if not out:
            out.append(line)
        elif line[:1] == " ":
            out[-1] += line[1:]
        else:
            out.append(line)
    return out


# → REF TXT-DOC-59
def _ldif_record(attrs):
    def vals(key):
        return [v for (k, v) in attrs if k == key]

    fn = (vals("cn") + vals("displayname") + vals("fullname"))[:1]
    given = vals("givenname")[:1]
    family = vals("sn")[:1]
    if not (fn or given or family or vals("mail")):
        return None
    card = []
    if fn:
        card.append(("FN", {}, fn[0]))
    elif given or family:
        card.append(("FN", {},
                     " ".join(x for x in (given[0] if given else "",
                                         family[0] if family else "")
                              if x)))
    org = (vals("o") + vals("organization") + vals("company"))[:1]
    if org:
        card.append(("ORG", {}, org[0]))
    title = vals("title")[:1]
    if title:
        card.append(("TITLE", {}, title[0]))
    for v in vals("mail"):
        card.append(("EMAIL", {}, v))
    for v in vals("telephonenumber"):
        card.append(("TEL", {}, v))
    for v in vals("mobile"):
        card.append(("TEL", {"TYPE": ["CELL"]}, v))
    for v in vals("homephone"):
        card.append(("TEL", {"TYPE": ["HOME"]}, v))
    for v in vals("facsimiletelephonenumber"):
        card.append(("TEL", {"TYPE": ["FAX"]}, v))
    for v in (vals("labeleduri") + vals("url") + vals("mozillaworkurl")
              + vals("mozillahomeurl")):
        card.append(("URL", {}, v))
    for v in (vals("homepostaladdress") + vals("postaladdress")
              + vals("mozillahomepostaladdress")
              + vals("mozillaworkpostaladdress")):
        card.append(("ADR", {}, ";" + v.replace("$", ", ")))
    for v in vals("description") + vals("notes"):
        card.append(("NOTE", {}, v))
    for v in vals("nickname") + vals("mozillanickname"):
        card.append(("NICKNAME", {}, v))
    for v in vals("birthday"):
        card.append(("BDAY", {}, v))
    # jpegPhoto: the LDIF value is base64 and stays RAW text – the
    # card photo decodes it (ENCODING=B, as in vCard inline).
    for v in vals("jpegphoto"):
        card.append(("PHOTO", {"ENCODING": ["B"]}, v))
    return card or None


# → REF TXT-DOC-60
def _ldif_parse(text):
    cards, attrs = [], []

    def flush():
        if attrs:
            card = _ldif_record(attrs)
            if card is not None:
                cards.append(card)
            del attrs[:]

    for line in _ldif_unfold(text):
        s = line.strip()
        if not s or s == "-":
            # Blank line or LDIF change separator: record boundary
            flush()
            continue
        if s.startswith("#") or s.lower().startswith("version:"):
            continue
        idx = s.find(":")
        if idx < 0:
            continue
        attr = s[:idx].strip().lower()
        rest = s[idx:]
        double = rest.startswith("::")
        value = rest[2:] if double else rest[1:]
        if double and attr != "jpegphoto":
            try:
                value = base64.b64decode(value.strip()).decode(
                    "utf-8", "replace")
            except Exception as e:
                dbg("text/flush: suppressed: %s" % e)
        value = value.strip()
        if value:
            attrs.append((attr, value))
    flush()
    return cards


# --- Windows contacts (F7): .contact XML as cards ----------------------------

_CONTACT_ADDR_TAGS = ("street", "city", "locality", "state", "region",
                      "postalcode", "zip", "countryregion", "country")

_CONTACT_ADDR_KEYS = {"region": "state", "country": "countryregion",
                      "locality": "city", "zip": "postalcode"}

_CONTACT_TEL_TYPES = {"mobile": "CELL", "cell": "CELL", "home": "HOME",
                       "business": "WORK", "work": "WORK", "fax": "FAX"}


# → REF TXT-DOC-61
def _contact_one(node):
    card, addr, name = [], {}, {}

    def flush_addr():
        if addr:
            value = ";".join(["", addr.get("street", ""), "",
                              addr.get("city", ""),
                              addr.get("state", ""),
                              addr.get("postalcode", ""),
                              addr.get("countryregion", "")])
            if value.strip(";"):
                card.append(("ADR", {}, value))
            addr.clear()

    for el in node.iter():
        tag = (el.tag.rsplit("}", 1)[-1]
               if isinstance(el.tag, str) else "").lower()
        value = el.get("Value") or (el.text or "").strip()
        if not tag or not value:
            continue
        if tag in _CONTACT_ADDR_TAGS:
            if tag == "street" and addr:
                flush_addr()
            addr[_CONTACT_ADDR_KEYS.get(tag, tag)] = value
            continue
        flush_addr()
        if tag == "formattedname":
            card.append(("FN", {}, value))
        elif tag == "familyname":
            name["family"] = value
        elif tag == "givenname":
            name["given"] = value
        elif tag == "middlename":
            name["middle"] = value
        elif tag == "nameprefix":
            name["prefix"] = value
        elif tag == "namesuffix":
            name["suffix"] = value
        elif tag == "nickname":
            card.append(("NICKNAME", {}, value))
        elif tag in ("company", "companyname"):
            card.append(("ORG", {}, value))
        elif tag == "title":
            card.append(("TITLE", {}, value))
        elif tag in ("emailaddress", "email"):
            card.append(("EMAIL", {}, value))
        elif tag in ("phonenumber", "phone"):
            ptype = _CONTACT_TEL_TYPES.get(
                (el.get("Type") or "").lower(), "")
            card.append(("TEL", {"TYPE": [ptype]} if ptype else {},
                         value))
        elif tag == "webaddress":
            card.append(("URL", {}, value))
        elif tag in ("birthdate", "birthday"):
            card.append(("BDAY", {}, value))
        elif tag in ("notes", "note"):
            card.append(("NOTE", {}, value))
    flush_addr()
    if (not any(prop[0] == "FN" for prop in card)
            and (name.get("given") or name.get("family"))):
        card.insert(0, ("FN", {},
                       " ".join(x for x in (name.get("prefix", ""),
                                           name.get("given", ""),
                                           name.get("family", ""))
                                if x)))
    return card


# → REF TXT-DOC-62
def _contact_parse(text):
    # R10: contact XML ships without DTD – entity guard before
    # parsing; on rejection the file counts as unreadable.
    if _xml_dtd_rejected(text, ".contact"):
        return []
    try:
        root = ElementTree.fromstring(text)
    except Exception:
        return []
    nodes = [el for el in root.iter()
             if isinstance(el.tag, str)
             and el.tag.rsplit("}", 1)[-1].lower() == "contact"]
    if not nodes:
        nodes = [root]
    cards = []
    for node in nodes:
        card = _contact_one(node)
        if card:
            cards.append(card)
    return cards


# F52: iCalendar – read cap like the other structured text formats,
# event cap like the contact cards (the rest shows as a hint).
_ICS_FILE_CAP = 8 * 1024 * 1024      # .ics: events + descriptions
_ICS_EVENT_CAP = 50                  # F52: rendered events max


# → REF TXT-DOC-87
def _ics_unfold(text):
    # RFC 5545: a line break followed by a space or tab continues
    # the previous line (folding).
    out = []
    for line in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if line[:1] in (" ", "\t") and out:
            out[-1] += line[1:]
        else:
            out.append(line)
    return out


# → REF TXT-DOC-88
def _ics_dt(value, params):
    # DATE or DATE-TIME into a readable string; all-day values
    # (VALUE=DATE or no "T") show the date only.
    if "VALUE=DATE" in params or "T" not in value.upper():
        all_day = True
    else:
        all_day = False
    digits = re.sub(r"[^0-9]", "", value)
    if len(digits) < 8:
        return value
    s = "%s-%s-%s" % (digits[0:4], digits[4:6], digits[6:8])
    if not all_day and len(digits) >= 13:
        s += " %s:%s" % (digits[8:10], digits[10:12])
    return s


# → REF TXT-DOC-89
def _ics_text(value):
    # Unescapes RFC 5545 text values for display.
    s = value.replace("\\n", " ").replace("\\N", " ")
    s = s.replace("\\,", ",").replace("\\;", ";").replace("\\\\", "\\")
    return re.sub(r"\s+", " ", s).strip()


# → REF TXT-DOC-90
def _ics_data(path):
    # VEVENT blocks into dicts of (params, value) pairs; the first
    # occurrence of a property wins (repeats stay unhandled).
    with open(path, "rb") as fh:
        raw = fh.read(_ICS_FILE_CAP)
    text = raw.decode("utf-8-sig", "replace")
    events, cur = [], None
    for line in _ics_unfold(text):
        if ":" not in line:
            continue
        name, value = line.split(":", 1)
        base = name.split(";", 1)[0].strip().upper()
        if base == "BEGIN" and value.strip().upper() == "VEVENT":
            cur = {}
        elif base == "END" and value.strip().upper() == "VEVENT":
            if cur is not None and (cur.get("SUMMARY")
                                    or cur.get("DTSTART")):
                events.append(cur)
            cur = None
        elif (cur is not None and base not in cur and base in
              ("SUMMARY", "DTSTART", "DTEND", "LOCATION", "DESCRIPTION")):
            cur[base] = (name.upper(), value.strip())
    return events


def _eml_safe_filename(name):
    # S4: reduce an attachment header filename to a single safe
    # basename – strip path separators, ASCII control chars and
    # Unicode BiDi override chars, reject '.'/'..', and clamp length
    # safely below Linux NAME_MAX (255 bytes).
    if not name:
        return None
    clean = re.sub(
        r"[\x00-\x1f\x7f-\x9f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]+",
        "", str(name))
    clean = os.path.basename(clean.replace("\\", "/")).strip()
    if not clean or clean in (".", "..") or "/" in clean or "\\" in clean:
        return None
    if len(clean.encode("utf-8")) > 200:
        base, ext = os.path.splitext(clean)
        ext_b = ext.encode("utf-8")
        if len(ext_b) > 40:
            ext = ""
            ext_b = b""
        budget = 200 - len(ext_b)
        base_b = base.encode("utf-8")[:budget]
        base = base_b.decode("utf-8", "ignore").rstrip(" .")
        clean = (base or "attachment") + ext
        if clean in (".", ".."):
            return None
    return clean


# → REF TXT-DOC-91
def _eml_attachment_rows(msg):
    # F54: every MIME part with a filename becomes a row of
    # (name, size); undecodable sizes stay None.
    rows = []
    for part in msg.walk():
        try:
            name = part.get_filename()
        except Exception:
            name = None
        name = _eml_safe_filename(name)
        if not name:
            continue
        try:
            payload = part.get_payload(decode=True)
            size = len(payload) if payload else None
        except Exception:
            size = None
        rows.append((name, size))
    return rows


# → REF TXT-DOC-92
def _unique_target(folder, name):
    # Conflict-free target: an existing file (or dangling symlink)
    # gets _1, _2 …; S4 enforces basename sanitation and strict
    # containment inside the chosen destination folder.
    safe = _eml_safe_filename(name)
    if not safe:
        raise ValueError("unsafe attachment filename")
    folder_real = os.path.realpath(folder)
    base, ext = os.path.splitext(safe)
    cand = os.path.join(folder_real, safe)
    n = 1
    while os.path.lexists(cand):
        cand = os.path.join(folder_real, "%s_%d%s" % (base, n, ext))
        n += 1
    cand_real = os.path.realpath(cand)
    if (os.path.commonpath([folder_real, cand_real]) != folder_real
            or os.path.dirname(cand_real) != folder_real):
        raise ValueError("target escapes destination folder")
    return cand


# --- F8: CSV as a real table (user request 2026-11-02) ---
# 0.46.0: the module detects the delimiter and header itself
# (user requirement) – csv.Sniffer guesses the delimiter AND
# the header from the content, never from the file name.

_CSV_FILE_CAP = 4 * 1024 * 1024     # F8: max bytes of a CSV file
_CSV_ROW_CAP = 1000                 # F8: max preview rows
_CSV_SNIFF_CAP = 64 * 1024          # F8: bytes for csv.Sniffer


# → REF TXT-DOC-63
def _csv_data(path):
    with open(path, "rb") as fh:
        raw = fh.read(_CSV_FILE_CAP)
    truncated = len(raw) == _CSV_FILE_CAP
    text = raw.decode("utf-8-sig", "replace")
    sample = text[:_CSV_SNIFF_CAP]
    delim = ","
    header = False
    try:
        sniffer = csv.Sniffer()
        delim = sniffer.sniff(sample, delimiters=",;\t|").delimiter
        header = sniffer.has_header(sample)
    except Exception as e:
        dbg("text/_csv_data: sniffer fallback (comma): %s" % e)
    rows = []
    for row in csv.reader(io.StringIO(text), delimiter=delim):
        if len(rows) >= _CSV_ROW_CAP:
            truncated = True
            break
        rows.append(row)
    width = max(len(r) for r in rows) if rows else 0
    rows = [r + [""] * (width - len(r)) for r in rows]
    if header and rows:
        headers = rows.pop(0)
    else:
        headers = [_("Column %d") % (i + 1) for i in range(width)]
    return headers, rows, delim, truncated


# --- F6: SQLite databases (user request 2026-11-02) ---
# 0.46.0: structure from the schema, opened read-only – the
# preview detects columns and cell delimiters itself.

_SQLITE_MAGIC = b"SQLite format 3\x00"   # 16-byte header
_SQLITE_TABLE_CAP = 200                  # F6: max listed tables
_SQLITE_COL_CAP = 64                     # S7: max listed columns per table
_SQLITE_CELL_CHAR_CAP = 512              # S7: max display chars per cell
_SQLITE_NAME_CHAR_CAP = 200              # S7: max display chars per table name
_SQLITE_ROW_COUNT_CAP = 100000           # S7: interruptible row-count cap
_SQLITE_COUNT_STEPS = 2000000            # F6: COUNT(*) opcode budget
_SQLITE_PROGRESS_STEP = 5000             # S7: VM opcodes per deadline tick
_SQLITE_TIMEOUT_SEC = 1.0                # S7: total wall-clock preview cap


def _sqlite_ro_uri(path):
    # S7: RFC 8089 file: URI with percent-encoded path bytes so ?, #, %
    # and non-UTF-8 POSIX names cannot inject SQLite URI query parameters.
    # mode=ro&immutable=1 prevents journal/WAL/SHM sidecars and locking.
    raw = os.fsencode(os.path.abspath(path))
    quoted = urllib.parse.quote_from_bytes(
        b"/" + raw.lstrip(b"/"), safe=b"/")
    return "file://%s?mode=ro&immutable=1" % quoted


def _sqlite_is_virtual_table(sql):
    # S7: linear O(N) check for CREATE VIRTUAL TABLE skipping SQL comments
    # so untrusted virtual table modules are never instantiated.
    if not isinstance(sql, str) or not sql:
        return False
    n = len(sql)
    i = 0
    tokens = []
    while i < n and len(tokens) < 3:
        ch = sql[i]
        if ch.isspace():
            i += 1
        elif ch == "-" and i + 1 < n and sql[i + 1] == "-":
            nl = sql.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
        elif ch == "/" and i + 1 < n and sql[i + 1] == "*":
            end = sql.find("*/", i + 2)
            i = n if end < 0 else end + 2
        elif ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (sql[j].isalnum() or sql[j] == "_"):
                j += 1
            tokens.append(sql[i:j].lower())
            i = j
        else:
            break
    return tokens == ["create", "virtual", "table"]


def _sqlite_authorizer(action, arg1, arg2, _dbname, _source):
    # S7: compile-time SQL whitelist for untrusted databases.
    if action in (sqlite3.SQLITE_SELECT, sqlite3.SQLITE_READ):
        return sqlite3.SQLITE_OK
    if action == sqlite3.SQLITE_PRAGMA:
        return (sqlite3.SQLITE_OK
                if (arg1 or "").lower() == "table_info"
                else sqlite3.SQLITE_DENY)
    if action == sqlite3.SQLITE_FUNCTION:
        return (sqlite3.SQLITE_OK
                if (arg2 or "").lower() in ("count", "like")
                else sqlite3.SQLITE_DENY)
    return sqlite3.SQLITE_DENY


_SQLITE_BIDI_CHARS = frozenset(
    "\u061c\u200e\u200f"
    "\u202a\u202b\u202c\u202d\u202e"
    "\u2066\u2067\u2068\u2069"
)


def _sqlite_display_text(text, cap):
    out = []
    for ch in text:
        if ch in ("\r", "\n", "\t"):
            out.append(" ")
        elif ord(ch) < 32 or 127 <= ord(ch) <= 159 or ch in _SQLITE_BIDI_CHARS:
            continue
        else:
            out.append(ch)
        if len(out) > cap:
            return "".join(out[:cap]) + "…"
    return "".join(out)


# → REF TXT-DOC-64
def _sqlite_data(path):
    if not os.path.isfile(path):
        raise ValueError("not a regular file")
    with open(path, "rb") as fh:
        if fh.read(16) != _SQLITE_MAGIC:
            raise ValueError("not an SQLite database (magic missing)")
    rows = []
    truncated = False
    deadline = time.monotonic() + _SQLITE_TIMEOUT_SEC
    step_budget = [0]

    def _progress():
        step_budget[0] += _SQLITE_PROGRESS_STEP
        if (step_budget[0] >= _SQLITE_COUNT_STEPS
                or time.monotonic() >= deadline):
            return 1
        return 0

    con = sqlite3.connect(
        _sqlite_ro_uri(path), uri=True, timeout=1.0, isolation_level=None)
    try:
        con.execute("PRAGMA trusted_schema = OFF")
        con.execute("PRAGMA query_only = ON")
        con.execute("PRAGMA cell_size_check = ON")
        con.set_authorizer(_sqlite_authorizer)
        con.set_progress_handler(_progress, _SQLITE_PROGRESS_STEP)
        tables = con.execute(
            "SELECT name, sql FROM sqlite_master WHERE type = 'table' "
            "AND name NOT LIKE 'sqlite\\_%' ESCAPE '\\' "
            "ORDER BY name LIMIT ?",
            (_SQLITE_TABLE_CAP + 1,),
        ).fetchall()
        if len(tables) > _SQLITE_TABLE_CAP:
            truncated = True
            tables = tables[:_SQLITE_TABLE_CAP]
        for name, sql in tables:
            if not isinstance(name, str) or "\x00" in name:
                continue
            disp_name = _sqlite_display_text(name, _SQLITE_NAME_CHAR_CAP)
            if _sqlite_is_virtual_table(sql):
                rows.append((disp_name, "…", "…"))
                continue
            q = '"%s"' % name.replace('"', '""')
            step_budget[0] = 0
            try:
                col_names = [
                    r[1] for r in con.execute(
                        'PRAGMA table_info(%s)' % q)
                    if isinstance(r[1], str)
                ]
                if len(col_names) > _SQLITE_COL_CAP:
                    cols = ", ".join(col_names[:_SQLITE_COL_CAP]) + ", …"
                else:
                    cols = ", ".join(col_names)
                cols = _sqlite_display_text(cols, _SQLITE_CELL_CHAR_CAP)
            except (sqlite3.DatabaseError, ValueError) as e:
                dbg("text/_sqlite_data: table_info failed (%s): %s"
                    % (name, e))
                cols = "…"
            if time.monotonic() >= deadline:
                count = "…"
            else:
                step_budget[0] = 0
                try:
                    # S7: bounded subquery avoids uninterruptible OP_Count
                    # full-tree scans on multi-GB databases.
                    res = con.execute(
                        "SELECT COUNT(*) FROM (SELECT 1 FROM %s LIMIT ?)" % q,
                        (_SQLITE_ROW_COUNT_CAP + 1,),
                    ).fetchone()
                    n = res[0] if res else 0
                    count = ("%d+" % _SQLITE_ROW_COUNT_CAP
                             if n > _SQLITE_ROW_COUNT_CAP else str(n))
                except (sqlite3.DatabaseError, ValueError) as e:
                    dbg("text/_sqlite_data: count aborted (%s): %s"
                        % (name, e))
                    count = "…"
            rows.append((disp_name, cols, str(count)))
    finally:
        try:
            con.set_progress_handler(None, 0)
            con.set_authorizer(None)
        except Exception:
            pass
        con.close()
    return rows, truncated


# → REF TXT-DOC-65
# F78: extensions the print button accepts for the text print path
# (Markdown and e-mail) – the toolbar shows the button for a single
# file with one of these endings (plus the office path from docs).
_PRINT_TEXT_EXTS = (".md", ".markdown", ".eml")


def _print_page_setup_a4(margin_mm=15):
    # B23: shared A4 preset for BOTH text print paths (WebKit and
    # Pango) - explicit paper and defined margins instead of the
    # platform defaults (B19, now defined in one place). F87: the
    # margin is configurable in the settings - ONE value for all
    # four sides, 3-50 mm, default 15; the office/PDF print keeps
    # the document's own layout (B23 untouched).
    try:
        m = int(margin_mm)
    except Exception:
        m = 15
    if not 3 <= m <= 50:
        m = 15
    ps = Gtk.PageSetup()
    # GTK_PAPER_NAME_A4 is "iso_a4"; getattr because the constant
    # is not guaranteed to be exported to Python.
    ps.set_paper_size(Gtk.PaperSize.new(
        getattr(Gtk, "PAPER_NAME_A4", "iso_a4")))
    ps.set_orientation(Gtk.PageOrientation.PORTRAIT)
    ps.set_top_margin(m, Gtk.Unit.MM)
    ps.set_bottom_margin(m, Gtk.Unit.MM)
    ps.set_left_margin(m, Gtk.Unit.MM)
    ps.set_right_margin(m, Gtk.Unit.MM)
    return ps


class TextRendererMixin:

    # --- Shared helpers for text views (audit 0.9.1): TextView building
    # was previously duplicated ~five times; capped file reading twice. ---

    # → REF TXT-DOC-66
    def _read_text_file(self, path, max_line_chars=0):
        return read_text_bounded(path, max_line_chars=max_line_chars)

    def _render_text(self, path):
        try:
            text, truncated = self._read_text_file(
                path, max_line_chars=MAX_TEXT_LINE_CHARS)
        except Exception as e:
            self._hint(_("Could not read the file: %s") % e)
            return
        # F24: line numbers per the "Text files" setting (default on);
        # margin drawing, not text buffer – only the text is copied.
        # F44: source_path passes the file name to _text_view – the
        # panel core infers the language and switches to GtkSourceView.
        self._text_view(text, font="Monospace 9",
                        linenumbers=self._conf_text_linenumbers,
                        source_path=path)
        if truncated:
            pack_hint(self._content, _("Preview trimmed (long file)."))

    # → REF TXT-DOC-67
    def _render_markdown(self, path):
        try:
            text, truncated = self._read_text_file(path)
        except Exception as e:
            self._hint(_("Could not read the file: %s") % e)
            return
        # F83: WebKit renders a real HTML document when available –
        # the Pango adapter stays for missing WebKit, the "legacy"
        # engine switch and any HTML failure (graceful degradation).
        engine = "markdown-it"
        try:
            engine = getattr(self, "_conf_markdown_engine",
                             "markdown-it") or "markdown-it"
        except Exception:
            pass
        if engine != "legacy" and HAVE_WEBKIT and _MDIT_HTML is not None:
            try:
                self._render_markdown_html(path, text, truncated)
                return
            except Exception as e:
                dbg("text/_render_markdown: HTML preview failed "
                    "(%s) - Pango adapter" % e)
        markup = _markdown_markup(self, text)
        valid = True
        try:
            # Validate markup BEFORE inserting: GTK silently bails
            # on invalid markup (no exception!) – show raw text instead.
            Pango.parse_markup(markup, -1, "\x00")
        except Exception as exc:
            valid = False
            dbg("Markdown markup invalid (%s) – showing raw text" % exc)
        # → REF TXT-B6-1
        self._text_view(text, font=None, markup=(markup if valid else None))
        if truncated:
            pack_hint(self._content, _("Preview trimmed (long file)."))

    # → REF TXT-DOC-110
    def _render_markdown_html(self, path, text, truncated):
        # F83: real HTML preview – the webview scrolls itself, links
        # stay DEAD (F84: decide-policy blocks every navigation
        # away from the own document), the theme colors come from
        # this widget's style context.
        ctx = self.get_style_context()
        bg = ctx.get_background_color(Gtk.StateFlags.NORMAL)
        fg = ctx.get_color(Gtk.StateFlags.NORMAL)
        dark = (0.299 * bg.red + 0.587 * bg.green
                + 0.114 * bg.blue) < 0.5
        size_px = 0
        try:
            fd = effective_text_font("9")
            # B12: only an EXPLICIT configured size (absolute) may
            # override the theme font in the HTML preview.
            if fd is not None and fd.get_size_is_absolute():
                size = fd.get_size()
                if size > 0:
                    size_px = int(round(float(size) / Pango.SCALE))
        except Exception as e:
            dbg("text/_render_markdown_html: font size suppressed:"
                " %s" % e)
        base_dir = os.path.dirname(path) or "."
        # F87: Mermaid is an opt-in - the scheme is registered once
        # and JavaScript in the webview stays OFF unless the user
        # enabled the setting; without it the fences stay code
        # blocks (previous behavior, byte-identical pipeline).
        mermaid = bool(getattr(self, "_conf_mermaid_render", False))
        # F89: MathJax is an opt-in like Mermaid - same scheme, same
        # CSP, JavaScript only when enabled.
        mathjax = bool(getattr(self, "_conf_mathjax_render", False))
        if mermaid or mathjax:
            _mermaid_register_scheme()
        doc = _markdown_html(text, base_dir=base_dir, bg=bg, fg=fg,
                             dark=dark, size_px=size_px,
                             mermaid=mermaid, mathjax=mathjax)
        view = WebKit2.WebView()
        # 1.19.3 (B32): paint the theme background BEFORE any
        # document arrives - the webview default is white, which
        # flashed hard in dark themes until the loaded body css
        # applied. The eml preview keeps its white ground (F86
        # decision: mails are designed for a light background),
        # the print webviews are offscreen.
        try:
            view.set_background_color(bg)
        except Exception as e:
            dbg("text/_render_markdown_html: background color"
                " suppressed: %s" % e)
        # 1.13.1 (B15): set_property instead of the setter methods –
        # the GIR names differ between WebKit builds (deploy
        # feedback: 'Settings' object has no attribute
        # 'set_javascript_enabled').
        try:
            view.get_settings().set_property("enable-javascript",
                                             mermaid or mathjax)
        except Exception as e:
            dbg("text/_render_markdown_html: settings suppressed:"
                " %s" % e)
        try:
            view.get_settings().set_property("enable-plugins", False)
        except Exception as e:
            dbg("text/_render_markdown_html: plugins property "
                "gone: %s" % e)
        view.connect("decide-policy", self._md_webview_policy)
        view.set_hexpand(True)
        view.set_vexpand(True)
        self._content.pack_start(view, True, True, 0)
        base_uri = None
        try:
            base_uri = GLib.filename_to_uri(base_dir) + "/"
        except Exception:
            base_uri = None
        # B16/F84: the policy handler must recognize the OWN
        # document (programmatic load + same-document anchors)
        # against this base – everything else is blocked.
        self._md_base_uri = base_uri
        view.load_html(doc, base_uri)
        if truncated:
            pack_hint(self._content, _("Preview trimmed (long file)."))
        dbg("text/_render_markdown_html: %d bytes html%s%s%s"
            % (len(doc), " (trimmed)" if truncated else "",
               " (mermaid on)" if mermaid else "",
               " (mathjax on)" if mathjax else ""))

    # → REF TXT-DOC-110
    def _md_webview_policy(self, view, decision, decision_type):
        # F83/B16/F84: the preview never navigates away and never
        # opens anything outside itself (F84 security, all file
        # types): links stay visible but DEAD. Only the OWN document
        # proceeds – the programmatic load of the preview html
        # (WebKit fires a navigation decision for load_html with a
        # base_uri, its URI IS the base) and same-document anchor
        # jumps. Everything else – link clicks included, gesture or
        # not (e.g. a meta refresh in raw HTML) – is ignored: no
        # browser, no xdg-open. B15 ignored EVERYTHING, which
        # cancelled the own load (blank preview).
        try:
            if decision_type in (
                    WebKit2.PolicyDecisionType.NAVIGATION_ACTION,
                    WebKit2.PolicyDecisionType.NEW_WINDOW_ACTION):
                uri = None
                is_gesture = True
                try:
                    act = decision.get_navigation_action()
                    uri = act.get_request().get_uri()
                    is_gesture = bool(act.is_user_gesture())
                except Exception as e:
                    dbg("text/_md_webview_policy: action "
                        "suppressed: %s" % e)
                # S3/P2: preview and print webviews track their own
                # base_uri independently; NEW_WINDOW_ACTION is never
                # permitted, file:// URI comparison tolerates percent-
                # encoding case differences, and non-gesture about:blank
                # loads remain permitted.
                if (view is not None
                        and view is getattr(self, "_md_print_view", None)):
                    base = getattr(self, "_md_print_base_uri", None) or ""
                else:
                    base = getattr(self, "_md_base_uri", None) or ""
                is_nav = (decision_type
                          == WebKit2.PolicyDecisionType.NAVIGATION_ACTION)
                uri_no_frag = (uri or "").split("#", 1)[0]
                own = (is_nav and bool(base) and uri is not None
                       and _same_file_uri(uri_no_frag, base))
                blank = (is_nav and uri_no_frag == "about:blank"
                         and (not base or not is_gesture))
                if own or blank:
                    try:
                        decision.use()
                    except Exception as e:
                        dbg("text/_md_webview_policy: use "
                            "suppressed: %s" % e)
                else:
                    if uri:
                        dbg("text/_md_webview_policy: blocked:"
                            " %s" % uri)
                    try:
                        decision.ignore()
                    except Exception as e:
                        dbg("text/_md_webview_policy: ignore "
                            "suppressed: %s" % e)
                return True
        except Exception as e:
            dbg("text/_md_webview_policy: suppressed: %s" % e)
        return False

    # → REF TXT-DOC-68
    def _render_eml(self, path):
        try:
            with open(path, "rb") as fh:
                # The WHOLE mail is parsed (user request – a big
                # mail stays big), no read cap.
                raw = fh.read()
            msg = email.message_from_bytes(raw, policy=policy.default)
        except Exception as e:
            self._hint(_("Could not open the e-mail: %s") % e)
            return

        rows = []
        for key, label in (("from", _("From")), ("to", _("To")),
                           ("cc", _("Cc")), ("date", _("Date")),
                           ("subject", _("Subject"))):
            try:
                val = msg.get(key)
            except Exception:
                val = None
            if val:
                rows.append((label, str(val)[:160]))
        # Headers via the central table helper; F54: bold labels +
        # italic values, subject row BELOW date (user request).
        pack_meta_grid(rows, self._content, bold_keys=True,
                       italic_values=True)

        # F86: HTML mails render through the WebKit pipeline
        # (sanitized, cid: images inline); plain mails keep the
        # text view (→ REF TXT-EML-HTML-1).
        html = None
        if HAVE_WEBKIT:
            html = _eml_html_body(msg)
        if html is not None:
            cidmap = _eml_cid_map(msg)
            doc = _eml_html_doc(_eml_html_sanitize(html, cidmap))
            self._eml_render_html(doc)
        else:
            body = self._eml_body(msg)
            # F54: mails WITHOUT text render like a mail with text (user
            # request) – the body area is always built.
            self._text_view(body)
        att_rows = _eml_attachment_rows(msg)
        if att_rows:
            # F54: attachments with name and size plus an
            # extract button (→ REF TXT-EML-ATT-1).
            self._pack_eml_attachments(path, att_rows)
        dbg("text/_render_eml: %d attachments listed" % len(att_rows))

    # → REF TXT-DOC-69
    def _eml_body(self, msg):
        text = ""
        part = None
        try:
            part = msg.get_body(preferencelist=("plain", "html"))
        except Exception:
            part = None
        if part is not None:
            try:
                text = part.get_content()
            except Exception:
                try:
                    raw = part.get_payload(decode=True)
                    if raw:
                        text = raw.decode(
                            part.get_content_charset() or "utf-8",
                            "replace")
                except Exception:
                    text = ""
            try:
                if "html" in (part.get_content_type() or "").lower():
                    text = _html_to_text(text)
            except Exception as e:
                dbg("text/_eml_body: suppressed: %s" % e)
        if not text.strip():
            # Fallback: first text/plain part if get_body failed.
            try:
                for p in msg.walk():
                    if p.get_content_type() == "text/plain":
                        raw = p.get_payload(decode=True)
                        if raw:
                            text = raw.decode("utf-8", "replace")
                            break
            except Exception:
                text = ""
        return text[:MAX_TEXT_BYTES]

    # → REF TXT-EML-HTML-1
    def _eml_render_html(self, doc):
        # F86: the sanitized mail HTML in a webview – same rules as
        # the markdown preview (F83): JavaScript/plugins off, own
        # policy handler (F84: NOTHING navigates), no base_uri
        # (about:blank) – remote references are already gone from
        # the markup, so nothing can load from the network.
        view = WebKit2.WebView()
        try:
            view.get_settings().set_property("enable-javascript", False)
            view.get_settings().set_property("enable-plugins", False)
        except Exception as e:
            dbg("text/_eml_render_html: settings suppressed: %s" % e)
        view.connect("decide-policy", self._eml_webview_policy)
        view.set_hexpand(True)
        view.set_vexpand(True)
        self._content.pack_start(view, True, True, 0)
        view.load_html(doc, None)
        dbg("text/_eml_render_html: %d bytes html" % len(doc))

    # → REF TXT-EML-HTML-1
    def _eml_webview_policy(self, view, decision, decision_type):
        # F86: mail HTML is untrusted – ONLY the programmatic load
        # and same-document anchor jumps (about:blank) proceed;
        # EVERY other navigation (link click, meta refresh, form)
        # is ignored (F84: dead links, no way out).
        try:
            if decision_type in (
                    WebKit2.PolicyDecisionType.NAVIGATION_ACTION,
                    WebKit2.PolicyDecisionType.NEW_WINDOW_ACTION):
                uri = ""
                is_gesture = True
                try:
                    act = decision.get_navigation_action()
                    uri = act.get_request().get_uri() or ""
                    is_gesture = bool(act.is_user_gesture())
                except Exception:
                    uri = ""
                # S3/P2: NEW_WINDOW_ACTION is never permitted; only the
                # initial about:blank document load (or non-gesture empty
                # load URI) and same-document #fragment jumps are allowed.
                is_nav = (decision_type
                          == WebKit2.PolicyDecisionType.NAVIGATION_ACTION)
                uri_no_frag = (uri or "").split("#", 1)[0]
                if is_nav and (uri_no_frag == "about:blank"
                               or (uri_no_frag == "" and not is_gesture)):
                    try:
                        decision.use()
                    except Exception as e:
                        dbg("text/_eml_webview_policy: use"
                            " suppressed: %s" % e)
                else:
                    dbg("text/_eml_webview_policy: blocked: %s"
                        % (uri or "?"))
                    try:
                        decision.ignore()
                    except Exception as e:
                        dbg("text/_eml_webview_policy: ignore"
                            " suppressed: %s" % e)
                return True
        except Exception as e:
            dbg("text/_eml_webview_policy: suppressed: %s" % e)
        return False

    # → REF TXT-EML-HTML-1
    def _eml_print_html(self, path):
        # F86: print an HTML mail through the SAME WebKit pipeline
        # as the Markdown print (TXT-PRINT-2) – sanitized mail HTML
        # (no remote references, cid: images as data: URIs) in
        # print clothing; the shared _md_print_loaded opens the
        # print dialog with the A4/15 mm preset (B19/B23/B24).
        # Returns True when this path took over, False to fall back
        # to the Pango text print.
        try:
            with open(path, "rb") as fh:
                raw = fh.read()
            msg = email.message_from_bytes(raw, policy=policy.default)
        except Exception as e:
            dbg("text/_eml_print_html: open failed: %s" % e)
            return False
        html = _eml_html_body(msg)
        if html is None or not html.strip():
            return False
        cidmap = _eml_cid_map(msg)
        body = _eml_html_sanitize(html, cidmap)
        doc = _eml_html_doc(
            body,
            extra_css="body{margin:0;padding:0;}"
                      "h1,h2,h3,h4,h5,h6{break-after:avoid;}"
                      "p,li,pre,table,blockquote,img{break-inside:avoid;}"
                      "p{orphans:3;widows:3;}")
        view = WebKit2.WebView()
        view.set_size_request(800, 600)
        # F88: EML documents never contain mermaid divs - reset the
        # count so a stale value from a previous Markdown print
        # cannot make the dialog wait for an SVG swap that will
        # never happen. F89: same for the MathJax poll count.
        self._md_print_mermaid = 0
        self._md_print_mathjax = 0
        try:
            view.get_settings().set_property("enable-javascript", False)
            view.get_settings().set_property("enable-plugins", False)
        except Exception as e:
            dbg("text/_eml_print_html: settings suppressed: %s" % e)
        self._md_print_view = view
        self._md_print_base_uri = None
        self._md_print_op = None
        view.connect("load-changed", self._md_print_loaded)
        view.connect("decide-policy", self._eml_webview_policy)
        view.load_html(doc, None)
        dbg("text/_eml_print_html: %d bytes html" % len(doc))
        return True

    # → REF TXT-DOC-93
    def _pack_eml_attachments(self, path, rows):
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        head = Gtk.Label()
        head.set_markup("<b>%s</b>"
                        % (_("Attachments (%d)") % len(rows)))
        head.set_halign(Gtk.Align.START)
        box.pack_start(head, False, False, 2)
        # F54: checkbox, file name and size per row; only checked
        # attachments extract, five rows stay visible.
        grid = Gtk.Grid()
        grid.set_row_spacing(2)
        grid.set_column_spacing(10)
        checks = []
        for i, (name, size) in enumerate(rows):
            chk = Gtk.CheckButton()
            grid.attach(chk, 0, i, 1, 1)
            checks.append((chk, name))
            nl = Gtk.Label(label=name)
            nl.set_halign(Gtk.Align.START)
            nl.set_hexpand(True)
            nl.set_ellipsize(Pango.EllipsizeMode.MIDDLE)
            nl.set_tooltip_text(name)
            grid.attach(nl, 1, i, 1, 1)
            sl = Gtk.Label(label=(human_size(size)
                                  if size is not None else _("unknown")))
            sl.get_style_context().add_class("dim-label")
            sl.set_halign(Gtk.Align.END)
            grid.attach(sl, 2, i, 1, 1)
        # Longer lists scroll – only five rows stay visible.
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scroll.set_max_content_height(150)
        scroll.set_propagate_natural_height(True)
        scroll.add(grid)
        box.pack_start(scroll, False, False, 0)
        btn = Gtk.Button(label=_("Extract selected attachments"))
        btn.set_tooltip_text(_("Choose a folder – existing files get "
                              "a numbered suffix"))
        btn.set_halign(Gtk.Align.START)
        btn.set_margin_top(4)
        btn.connect("clicked", self._on_eml_extract, path, checks)
        box.pack_start(btn, False, False, 0)
        # Packed from the BOTTOM – the list always sits directly
        # above the toolbar (user request).
        self._content.pack_end(box, False, False, 8)

    # → REF TXT-DOC-94
    def _on_eml_extract(self, btn, path, checks):
        # Only CHECKED attachments extract; nothing checked means
        # a hint instead of a folder chooser.
        want = set()
        for chk, name in checks:
            try:
                if chk.get_active():
                    want.add(name)
            except Exception as e:
                dbg("text/_on_eml_extract: check read: %s" % e)
        dbg("text/_on_eml_extract: %d of %d attachments selected"
            % (len(want), len(checks)))
        if not want:
            pack_hint(self._content, _("No attachment selected"))
            return
        try:
            dlg = Gtk.FileChooserDialog(
                title=_("Extract attachments to folder"),
                action=Gtk.FileChooserAction.SELECT_FOLDER)
            toplevel = self.get_toplevel()
            if isinstance(toplevel, Gtk.Window):
                dlg.set_transient_for(toplevel)
            dlg.add_buttons(_("Cancel"), Gtk.ResponseType.CANCEL,
                            _("Extract"), Gtk.ResponseType.OK)
            center_window(dlg, 560)
            resp = dlg.run()
            folder = dlg.get_filename() \
                if resp == Gtk.ResponseType.OK else None
            dlg.destroy()
        except Exception as e:
            dbg("text/_on_eml_extract: chooser failed: %s" % e)
            folder = None
        if not folder:
            return
        saved, errors = 0, []
        try:
            with open(path, "rb") as fh:
                # The whole file (user request) – the render path
                # already parses it uncapped.
                raw = fh.read()
            msg = email.message_from_bytes(raw, policy=policy.default)
            for part in msg.walk():
                try:
                    name = part.get_filename()
                except Exception:
                    name = None
                if not name:
                    continue
                fname = _eml_safe_filename(name)
                if not fname:
                    continue
                if fname not in want:
                    continue
                try:
                    data = part.get_payload(decode=True)
                except Exception as e:
                    errors.append("%s (%s)" % (fname, e))
                    continue
                if not data:
                    errors.append("%s (no data)" % fname)
                    continue
                try:
                    target = _unique_target(folder, fname)
                    flags = (os.O_WRONLY | os.O_CREAT | os.O_EXCL
                             | getattr(os, "O_NOFOLLOW", 0))
                    fd = os.open(target, flags, 0o666)
                    with os.fdopen(fd, "wb") as out:
                        out.write(data)
                    saved += 1
                except Exception as e:
                    errors.append("%s (%s)" % (fname, e))
        except Exception as e:
            errors.append(str(e))
        dbg("text/_on_eml_extract: %d saved, %d failed -> %s"
            % (saved, len(errors), folder))
        if errors:
            pack_hint(self._content, _("Extracted %d of %d selected "
                      "attachments – %s") % (saved, saved + len(errors),
                                            "; ".join(errors[:3])))
        else:
            pack_hint(self._content, _("Extracted %d attachments to %s")
                      % (saved, folder))

    # → REF TXT-PRINT-1
    def _print_text_document(self, path):
        # F78: print button for Markdown and EML – the GTK print
        # dialog opens for the preview text itself: Markdown via the
        # WebKit HTML pipeline (F85, Pango markup only as fallback),
        # EML as header block plus body, both paginated (WebKit
        # paginates its HTML itself, the Pango path uses a layout).
        if not HAVE_PANGOCAIRO:
            dbg("text/_print_text_document: no PangoCairo")
            return
        lower = path.lower()
        if lower.endswith(".eml"):
            # F86: an HTML mail prints through the WebKit pipeline
            # (same as Markdown, TXT-PRINT-2); the Pango text print
            # below stays the fallback (plain mails, no WebKit, or
            # any error).
            if HAVE_WEBKIT and self._eml_print_html(path):
                return
            text = self._print_eml_text(path)
            markup = None
        else:
            # F85: print Markdown through the SAME WebKit HTML
            # pipeline as the preview (user report: since the
            # markdown-it switch the print showed raw markdown).
            # With the "legacy" switch, without WebKit or on any
            # error the Pango print below stays the fallback.
            engine = "markdown-it"
            try:
                engine = getattr(self, "_conf_markdown_engine",
                                 "markdown-it") or "markdown-it"
            except Exception:
                pass
            if (engine != "legacy" and HAVE_WEBKIT
                    and _MDIT_HTML is not None
                    and self._md_print_html(path)):
                return
            try:
                text, _trunc = self._read_text_file(path)
            except Exception as e:
                dbg("text/_print_text_document: read failed: %s" % e)
                return
            markup = _markdown_markup(self, text)
            try:
                # Same validation as the preview: invalid markup
                # prints as plain text instead of nothing.
                Pango.parse_markup(markup, -1, "\x00")
            except Exception as exc:
                dbg("text/_print_text_document: markup invalid (%s) "
                    "- printing plain text" % exc)
                markup = None
        if not text.strip():
            dbg("text/_print_text_document: nothing to print")
            return
        op = Gtk.PrintOperation()
        op.set_job_name("nemo-previewer-ng – " + os.path.basename(path))
        # B23: EML (and the Markdown fallback) print with the same
        # A4 preset as the WebKit path - defined margins instead of
        # the platform defaults; since F87 the margin comes from the
        # settings (one value for all four sides).
        try:
            mm = getattr(self, "_conf_print_margin_mm", 15)
            ps = _print_page_setup_a4(mm)
            # B24: Gtk.PrintOperation has NO page-setup property
            # (that is the WebKit2.PrintOperation name) – the
            # documented GTK3 API is set_default_page_setup().
            op.set_default_page_setup(ps)
            op.set_property("print-settings", Gtk.PrintSettings())
            dbg("text/_print_text_document: page setup %s,"
                " %.0f x %.0f mm, margins %d mm"
                % (ps.get_paper_size().get_display_name(),
                   ps.get_paper_width(Gtk.Unit.MM),
                   ps.get_paper_height(Gtk.Unit.MM), mm))
        except Exception as e:
            dbg("text/_print_text_document: page setup suppressed:"
                " %s" % e)
        data = (text, markup)
        op.connect("begin-print", self._print_text_begin, data)
        op.connect("draw-page", self._print_text_draw_page, data)
        try:
            op.run(Gtk.PrintOperationAction.PRINT_DIALOG,
                   self.get_toplevel())
        except Exception as exc:
            dbg("Print dialog failed (%s): %s" % (path, exc))

    # → REF TXT-PRINT-1
    def _print_eml_text(self, path):
        # F78: the printed mail mirrors the preview – header rows
        # first, then the body; plain text only (attachments stay
        # preview-only, they are files of their own).
        try:
            with open(path, "rb") as fh:
                raw = fh.read()
            msg = email.message_from_bytes(raw, policy=policy.default)
        except Exception as e:
            dbg("text/_print_eml_text: open failed: %s" % e)
            return ""
        lines = []
        for key, label in (("from", _("From")), ("to", _("To")),
                           ("cc", _("Cc")), ("date", _("Date")),
                           ("subject", _("Subject"))):
            try:
                val = msg.get(key)
            except Exception:
                val = None
            if val:
                lines.append("%s: %s" % (label, str(val)[:160]))
        body = self._eml_body(msg)
        if lines and body.strip():
            return "\n".join(lines) + "\n\n" + body
        return "\n".join(lines) if lines else body

    # → REF TXT-PRINT-1
    def _print_text_begin(self, operation, context, data):
        # F78: pagination – ONE Pango layout over the whole text,
        # wrapped to the printable width; a page break before every
        # line that no longer fits the page height. The line start
        # offsets (byte indices) are remembered per page.
        text, markup = data
        page_h = context.get_height() * Pango.SCALE
        layout = context.create_pango_layout()
        # F78/B12: the configured text size applies to the print
        # too – monospace for plain text and EML, default font for
        # Markdown (like the preview).
        fd = effective_text_font("Monospace 9" if markup is None
                                 else None)
        if fd is not None:
            layout.set_font_description(fd)
        layout.set_width(int(context.get_width() * Pango.SCALE))
        # 1.5.2: WORD alone cannot break a line without spaces
        # (typical EML body lines) – it ran off the paper.
        layout.set_wrap(Pango.WrapMode.WORD_CHAR)
        if markup is not None:
            layout.set_markup(markup, -1)
        else:
            layout.set_text(text, -1)
        starts = [0]
        it = layout.get_iter()
        while True:
            _ink, log = it.get_line_extents()
            if log.y + log.height > len(starts) * page_h:
                starts.append(it.get_index())
                # A single line taller than a page still lands on
                # its own page – it is simply clipped there.
            if it.at_last_line():
                break
            it.next_line()
        self._print_text_pages = starts
        operation.set_n_pages(len(starts))

    # → REF TXT-PRINT-1
    def _print_text_draw_page(self, operation, context, page_nr, data):
        # F78: the whole layout is drawn once per page, shifted up
        # by page_nr page heights – the print surface clips to the
        # page, so only this page's lines appear. No slicing of the
        # text, so Pango markup stays valid across page breaks.
        text, markup = data
        layout = context.create_pango_layout()
        fd = effective_text_font("Monospace 9" if markup is None
                                 else None)
        if fd is not None:
            layout.set_font_description(fd)
        layout.set_width(int(context.get_width() * Pango.SCALE))
        # 1.5.2: same wrap mode as the pagination step – the drawn
        # layout must break lines EXACTLY like the paginated one.
        layout.set_wrap(Pango.WrapMode.WORD_CHAR)
        if markup is not None:
            layout.set_markup(markup, -1)
        else:
            layout.set_text(text, -1)
        cr = context.get_cairo_context()
        cr.move_to(0, -page_nr * context.get_height())
        PangoCairo.show_layout(cr, layout)

    # → REF TXT-PRINT-2
    def _md_print_document(self, path, text):
        # F85: the preview HTML in print clothing – white paper,
        # black text (light Pygments style), @page margins; the B12
        # size applies when absolute, otherwise a print default.
        bg = Gdk.RGBA()
        bg.parse("#ffffff")
        fg = Gdk.RGBA()
        fg.parse("#000000")
        size_px = 0
        try:
            fd = effective_text_font("9")
            if fd is not None and fd.get_size_is_absolute():
                size = fd.get_size()
                if size > 0:
                    size_px = int(round(float(size) / Pango.SCALE))
        except Exception as e:
            dbg("text/_md_print_document: font size suppressed:"
                " %s" % e)
        if not size_px:
            size_px = 13
        base_dir = os.path.dirname(path) or "."
        # B17: the page margins come ONLY from the print dialog's
        # page setup (set in _md_print_loaded) – no @page rule, it
        # would stack on top. Break rules keep headings with their
        # text and stop elements from being cut mid-block. B20:
        # tables and long words never grow past the sheet edge –
        # overflowing content is simply clipped when printed.
        # F88: the print follows the preview opt-in - with the
        # setting on, the fences become mermaid divs and the vendor
        # script is armed (_md_print_html enables JavaScript and
        # waits for the SVG swap); diagrams never split across
        # pages. F89: the same applies to TeX formulas (MathJax).
        mermaid = bool(getattr(self, "_conf_mermaid_render", False))
        mathjax = bool(getattr(self, "_conf_mathjax_render", False))
        extra_css = ("body{margin:0;padding:0;}"
                     "h1,h2,h3,h4,h5,h6{break-after:"
                     "avoid;page-break-after:avoid;}"
                     "p,li,pre,table,blockquote,img,"
                     ".md-callout{break-inside:avoid;"
                     "page-break-inside:avoid;}"
                     "p{orphans:3;widows:3;}"
                     "table{max-width:100%;}"
                     "p,li,td,th,dd,dt{overflow-wrap:"
                     "anywhere;}")
        if mermaid:
            extra_css += (".mermaid{break-inside:avoid;"
                          "page-break-inside:avoid;}")
        if mathjax:
            extra_css += ("mjx-container[display=\"true\"]"
                          "{break-inside:avoid;"
                          "page-break-inside:avoid;}")
        return _markdown_html(text, base_dir=base_dir, bg=bg, fg=fg,
                              dark=False, size_px=size_px,
                              extra_css=extra_css, mermaid=mermaid,
                              mathjax=mathjax)

    # → REF TXT-PRINT-2
    def _md_print_html(self, path):
        # F85: print Markdown through the SAME WebKit HTML pipeline
        # as the preview (user report: since the markdown-it switch
        # the print showed raw markdown). A print-styled document
        # (white paper, black text, page margins) loads into an
        # offscreen webview; once loaded, the WebKit print operation
        # opens the GTK print dialog. Returns True when this path
        # took over, False to fall back to the Pango print. The view
        # and operation stay referenced on self until the print
        # finishes – the garbage collector must never kill them
        # mid-print.
        try:
            text, _trunc = self._read_text_file(path)
        except Exception as e:
            dbg("text/_md_print_html: read failed: %s" % e)
            return False
        if not text.strip():
            return False
        try:
            doc = self._md_print_document(path, text)
        except Exception as e:
            dbg("text/_md_print_html: document failed: %s" % e)
            return False
        # F88: the print webview follows the preview opt-in - with
        # the setting on, JavaScript runs ONLY here (the vendor
        # scripts via previewer-res:, CSP armed in the document) and
        # the dialog waits for the rendering (_md_print_loaded).
        self._md_print_mermaid = doc.count('<div class="mermaid">')
        # F89: the MathJax poll count - the md-math containers the
        # render rules emitted; a document without any delimiter
        # prints immediately (no poll, no delay).
        self._md_print_mathjax = (
            doc.count('class="md-math"')
            if bool(getattr(self, "_conf_mathjax_render", False))
            else 0)
        if self._md_print_mermaid or self._md_print_mathjax:
            _mermaid_register_scheme()
        view = WebKit2.WebView()
        view.set_size_request(800, 600)
        try:
            view.get_settings().set_property(
                "enable-javascript",
                bool(self._md_print_mermaid
                     or self._md_print_mathjax))
            view.get_settings().set_property("enable-plugins", False)
        except Exception as e:
            dbg("text/_md_print_html: settings suppressed: %s" % e)
        base_uri = None
        try:
            base_uri = GLib.filename_to_uri(
                os.path.dirname(path) or ".") + "/"
        except Exception:
            base_uri = None
        self._md_print_view = view
        self._md_print_base_uri = base_uri
        self._md_print_op = None
        # S3: enforce the same navigation blocker on the offscreen
        # print webview as on the preview webview.
        view.connect("decide-policy", self._md_webview_policy)
        view.connect("load-changed", self._md_print_loaded)
        view.load_html(doc, base_uri)
        dbg("text/_md_print_html: %d bytes html%s%s"
            % (len(doc),
               (", %d mermaid div(s)" % self._md_print_mermaid)
               if self._md_print_mermaid else "",
               (", %d math container(s)" % self._md_print_mathjax)
               if self._md_print_mathjax else ""))
        return True

    # → REF TXT-PRINT-2
    def _md_print_loaded(self, view, event):
        # F85: when the print document has fully loaded, open the
        # GTK print dialog from an idle callback (run_dialog runs
        # its own nested main loop). F88: with mermaid divs in the
        # document, a bounded poll first waits for the vendor
        # script to swap them for SVGs - the print must not catch
        # the escaped source text. F89: the same pattern waits for
        # MathJax (md-math containers).
        if getattr(self, "_destroyed", False):
            self._md_print_view = None
            self._md_print_base_uri = None
            self._md_print_op = None
            return
        if event != WebKit2.LoadEvent.FINISHED:
            return
        if view is not getattr(self, "_md_print_view", None):
            return
        if getattr(self, "_md_print_mermaid", 0) > 0:
            self._md_print_ticks = 0
            GLib.timeout_add(200, self._md_print_wait_mermaid, view)
            return
        if getattr(self, "_md_print_mathjax", 0) > 0:
            self._md_print_ticks = 0
            GLib.timeout_add(200, self._md_print_wait_mathjax, view)
            return
        self._md_print_start(view)

    # → REF TXT-PRINT-2
    def _md_print_wait_mermaid(self, view):
        # F88: one poll step - ask the page whether every mermaid
        # div carries its SVG yet; bounded at ~4 s (27 x 150 ms),
        # on timeout the document prints as loaded (the fence
        # source is the graceful degradation, never a hang).
        if (getattr(self, "_destroyed", False)
                or view is not getattr(self, "_md_print_view", None)):
            return False
        self._md_print_ticks = getattr(self, "_md_print_ticks", 0) + 1
        try:
            view.run_javascript(
                "document.querySelectorAll('.mermaid svg').length"
                " >= %d" % self._md_print_mermaid,
                None, self._md_print_mermaid_done)
        except Exception as e:
            dbg("text/_md_print_wait: check failed: %s" % e)
            GLib.idle_add(self._md_print_start, view)
        return False

    # → REF TXT-PRINT-2
    def _md_print_mermaid_done(self, view, result):
        # F88: the poll answer - print when every div has its SVG
        # or the bound is reached, whichever comes first.
        if (getattr(self, "_destroyed", False)
                or view is not getattr(self, "_md_print_view", None)):
            return False
        ready = False
        try:
            val = view.run_javascript_finish(result).get_js_value()
            ready = bool(val.to_boolean())
        except Exception as e:
            dbg("text/_md_print_wait: read failed: %s" % e)
        if ready or getattr(self, "_md_print_ticks", 0) >= 27:
            if not ready:
                dbg("text/_md_print_wait: timeout after %d polls"
                    % getattr(self, "_md_print_ticks", 0))
            # F89: a document can carry mermaid divs AND math - the
            # MathJax poll (if armed) runs after the mermaid poll.
            if getattr(self, "_md_print_mathjax", 0) > 0:
                self._md_print_ticks = 0
                GLib.timeout_add(150, self._md_print_wait_mathjax,
                                 view)
                return False
            GLib.idle_add(self._md_print_start, view)
            return False
        GLib.timeout_add(150, self._md_print_wait_mermaid, view)
        return False

    # → REF TXT-PRINT-2
    def _md_print_wait_mathjax(self, view):
        # F89: one poll step for MathJax - ask the page whether
        # every md-math container carries its rendered mjx-container
        # yet; bounded at ~4 s (27 x 150 ms), on timeout the
        # document prints as loaded (the TeX source is the graceful
        # degradation, never a hang).
        if (getattr(self, "_destroyed", False)
                or view is not getattr(self, "_md_print_view", None)):
            return False
        self._md_print_ticks = getattr(self, "_md_print_ticks", 0) + 1
        try:
            view.run_javascript(
                "document.querySelectorAll('mjx-container').length"
                " >= %d" % self._md_print_mathjax,
                None, self._md_print_mathjax_done)
        except Exception as e:
            dbg("text/_md_print_wait: check failed: %s" % e)
            GLib.idle_add(self._md_print_start, view)
        return False

    # → REF TXT-PRINT-2
    def _md_print_mathjax_done(self, view, result):
        # F89: the MathJax poll answer - print when every md-math
        # container is rendered or the bound is reached, whichever
        # comes first.
        if (getattr(self, "_destroyed", False)
                or view is not getattr(self, "_md_print_view", None)):
            return False
        ready = False
        try:
            val = view.run_javascript_finish(result).get_js_value()
            ready = bool(val.to_boolean())
        except Exception as e:
            dbg("text/_md_print_wait: read failed: %s" % e)
        if ready or getattr(self, "_md_print_ticks", 0) >= 27:
            if not ready:
                dbg("text/_md_print_wait: timeout after %d polls"
                    % getattr(self, "_md_print_ticks", 0))
            GLib.idle_add(self._md_print_start, view)
            return False
        GLib.timeout_add(150, self._md_print_wait_mathjax, view)
        return False

    # → REF TXT-PRINT-2
    def _md_print_start(self, view):
        # F85/F88: the print operation itself - explicit page setup
        # (B19/B23/F87) and the dialog via idle (nested main loop).
        if (getattr(self, "_destroyed", False)
                or view is not getattr(self, "_md_print_view", None)):
            return False
        try:
            op = WebKit2.PrintOperation.new(view)
        except Exception as e:
            dbg("text/_md_print_loaded: operation failed: %s" % e)
            self._md_print_view = None
            self._md_print_base_uri = None
            return False
        self._md_print_op = op
        op.connect("finished", self._md_print_finished)
        # B19: explicit paper size and orientation – a bare page
        # setup carries the platform default paper (locale and
        # printer dependent) and the dialog then printed in
        # whatever format it started with. A4 portrait with
        # configurable margins is the preset (B23: one shared
        # helper; F87: ONE margin value for all four sides from
        # the settings); the user can change everything in the
        # dialog.
        try:
            mm = getattr(self, "_conf_print_margin_mm", 15)
            ps = _print_page_setup_a4(mm)
            op.set_property("page-setup", ps)
            op.set_property("print-settings", Gtk.PrintSettings())
            dbg("text/_md_print_loaded: page setup %s, %.0f x %.0f mm,"
                " margins %d mm" % (ps.get_paper_size().get_display_name(),
                                    ps.get_paper_width(Gtk.Unit.MM),
                                    ps.get_paper_height(Gtk.Unit.MM),
                                    mm))
        except Exception as e:
            dbg("text/_md_print_loaded: page setup suppressed:"
                " %s" % e)
        GLib.idle_add(self._md_print_run, op)
        return False

    # → REF TXT-PRINT-2
    def _md_print_run(self, op):
        # F85/B1: the print dialog itself; bail out if the panel was
        # torn down before the idle fired, drop refs on cancel.
        if (getattr(self, "_destroyed", False)
                or op is not getattr(self, "_md_print_op", None)):
            self._md_print_view = None
            self._md_print_base_uri = None
            self._md_print_op = None
            return False
        ok = False
        try:
            top = self.get_toplevel()
            parent = top if isinstance(top, Gtk.Window) else None
            # B19: compare against the enum instead of bool() –
            # PRINT has the value 0, bool() would read it as
            # cancelled and drop the references mid-print.
            resp = op.run_dialog(parent)
            ok = resp == WebKit2.PrintOperationResponse.PRINT
            if ok:
                # B19: log the setup the dialog actually chose –
                # it replaces the preset and decides paper and
                # margins for the whole print.
                try:
                    eff = op.get_property("page-setup")
                    dbg("text/_md_print_run: printing %s, "
                        "%.0f x %.0f mm"
                        % (eff.get_paper_size().get_display_name(),
                           eff.get_paper_width(Gtk.Unit.MM),
                           eff.get_paper_height(Gtk.Unit.MM)))
                except Exception:
                    pass
        except Exception as e:
            dbg("text/_md_print_run: failed: %s" % e)
        if not ok:
            self._md_print_view = None
            self._md_print_base_uri = None
            self._md_print_op = None
        return False

    # → REF TXT-PRINT-2
    def _md_print_finished(self, op):
        # F85: the print job ended (or failed) – drop the
        # references so the offscreen webview can be collected.
        self._md_print_view = None
        self._md_print_base_uri = None
        self._md_print_op = None

    # → REF TXT-DOC-70
    def _render_vcard(self, path):
        # → REF TXT-VCARD-1
        try:
            with open(path, "rb") as fh:
                # Read cap: contact photos sit as base64 IN the
                # file – a few MB are normal, dozens would be a bomb.
                raw = fh.read(_VCARD_FILE_CAP)
        except Exception as e:
            self._hint(_("Could not open the contact card: %s")
                       % e)
            return
        text = raw.decode("utf-8", "replace")
        lower = path.lower()
        # Format by extension – all three parsers yield the same
        # card structure (→ REF TXT-VCARD-1).
        if lower.endswith(".ldif"):
            cards = _ldif_parse(text)
        elif lower.endswith(".contact"):
            cards = _contact_parse(text)
        else:
            cards = _vcard_parse(text)
        if not cards:
            pack_hint(self._content, _("No contact found – open the file "
                       "via the open button."))
            self._render_generic()
            return
        # No card cap (user request): ALL contacts are built and
        # scroll below each other; only the file read cap remains.
        stack = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
        stack.set_margin_start(6)
        stack.set_margin_end(6)
        stack.set_margin_top(6)
        stack.set_margin_bottom(6)
        fotos = 0
        for card in cards:
            widget, has_photo = self._vcard_card_widget(card)
            if has_photo:
                fotos += 1
            stack.pack_start(widget, False, False, 0)
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scroll.add(stack)
        self._content.pack_start(scroll, True, True, 0)
        dbg("Contact cards: %d built, %d with photo" % (len(cards), fotos))

    # → REF TXT-DOC-71
    def _vcard_card_widget(self, card):
        name = _vcard_display_name(card)
        title = _vcard_first(card, "TITLE")
        org = _vcard_first(card, "ORG").split(";")[0].strip()

        rows = []
        for params, value in _vcard_props(card, "TEL"):
            v = _vcard_unescape(value).strip()
            if v:
                rows.append((_vcard_tel_label(params), v))
        for params, value in _vcard_props(card, "EMAIL"):
            v = _vcard_unescape(value).strip()
            if v:
                rows.append((_("Email"), v))
        for params, value in _vcard_props(card, "URL"):
            v = _vcard_unescape(value).strip()
            if v:
                rows.append((_("Web"), v))
        for params, value in _vcard_props(card, "ADR"):
            v = _vcard_adr(value)
            if v:
                rows.append((_("Address"), v))
        for params, value in _vcard_props(card, "BDAY"):
            v = _vcard_bday(value)
            if v:
                rows.append((_("Birthday"), v))
        nick = _vcard_first(card, "NICKNAME")
        if nick:
            rows.append((_("Nickname"), nick))
        note = _vcard_first(card, "NOTE")
        if note:
            rows.append((_("Note"), note.replace("\n", " ")[:120]))
        # Line cap: address book exports love dozens of phone
        # numbers – stop after 14 lines with a hint.
        if len(rows) > 14:
            rows = rows[:14]
            rows.append((_("More"), _("… details in the file")))

        photo_bytes = _vcard_photo(card)
        pb, had_photo = None, False
        if photo_bytes is not None:
            try:
                pb = _pixbuf_from_bytes(photo_bytes)
                had_photo = pb is not None
            except Exception as e:
                dbg("vCard photo undecodable (%s) – placeholder "
                    "circle" % e)
        pb = _vcard_circle(pb) if pb is not None else None
        if pb is None:
            pb = _vcard_placeholder()
        if pb is not None:
            img = Gtk.Image.new_from_pixbuf(pb)
        else:
            # No Cairo, no photo: fallback icon from the theme.
            img = Gtk.Image.new_from_icon_name(
                pick_icon(("avatar-default-symbolic", "avatar-default",
                           "contact-new-symbolic"), "avatar-default"),
                Gtk.IconSize.DIALOG)

        inner = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        # Padding: 8 px of air for the shadow (pad in _vcard_card_draw)
        # plus 10 px margin up to the card border.
        inner.set_margin_start(18)
        inner.set_margin_end(18)
        inner.set_margin_top(16)
        inner.set_margin_bottom(19)
        img.set_halign(Gtk.Align.CENTER)
        inner.pack_start(img, False, False, 0)
        lbl = Gtk.Label()
        lbl.set_markup("<span size='x-large' weight='bold'>%s</span>"
                       % _pango_escape(name))
        lbl.set_halign(Gtk.Align.CENTER)
        lbl.set_ellipsize(Pango.EllipsizeMode.END)
        lbl.set_max_width_chars(24)
        lbl.set_tooltip_text(name)
        inner.pack_start(lbl, False, False, 2)
        sub = " · ".join(x for x in (title, org) if x)
        if sub:
            slbl = Gtk.Label()
            slbl.set_markup("<span foreground='grey'>%s</span>"
                            % _pango_escape(sub))
            slbl.set_halign(Gtk.Align.CENTER)
            slbl.set_ellipsize(Pango.EllipsizeMode.END)
            slbl.set_max_width_chars(32)
            slbl.set_tooltip_text(sub)
            inner.pack_start(slbl, False, False, 0)
        pack_meta_grid(rows, inner)

        outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        outer.connect("draw", self._vcard_card_draw)
        outer.pack_start(inner, True, True, 0)
        return outer, had_photo

    # → REF TXT-DOC-72
    def _vcard_card_draw(self, widget, cr):
        # Border and shadow need NO pycairo – the draw callback
        # receives its Cairo context from GTK.
        try:
            w = widget.get_allocated_width()
            h = widget.get_allocated_height()
            pad = 8
            dx = dy = 4
            cw, ch = w - 2 * pad - 3, h - 2 * pad - 3
            if cw < 24 or ch < 24:
                return False
            r = max(4.0, min(cw, ch) * 56.0 / 960.0)
            for i in range(6, 0, -1):
                cr.set_source_rgba(0.0, 0.0, 0.0, 0.04)
                cover_round_path(cr, pad + dx - i, pad + dy - i,
                                       cw + 2 * i, ch + 2 * i, r + i)
                cr.fill()
            # No fill – the card stays transparent, only the hairline
            # border marks it (0.25.1: white hurts in dark mode).
            cover_round_path(cr, pad, pad, cw, ch, r)
            cr.set_source_rgba(0.0, 0.0, 0.0, 0.10)
            cr.set_line_width(1.0)
            cr.stroke()
        except Exception as e:
            dbg("vCard card background failed (%s)" % e)
        return False

    # → REF TXT-DOC-95
    def _render_ics(self, path):
        # → REF TXT-ICS-1
        try:
            events = _ics_data(path)
        except Exception as e:
            dbg("ICS unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("Could not open the calendar: %s") % e)
            self._render_generic()
            return
        if not events:
            pack_hint(self._content, _("No event found – open the file via "
                      "the open button."))
            self._render_generic()
            return
        count = len(events)
        events = events[:_ICS_EVENT_CAP]
        stack = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
        stack.set_margin_start(6)
        stack.set_margin_end(6)
        stack.set_margin_top(6)
        stack.set_margin_bottom(6)
        # One group for ALL cards: the label column gets the width
        # of the widest label everywhere – never per card.
        sg = Gtk.SizeGroup(Gtk.SizeGroupMode.HORIZONTAL)
        for ev in events:
            stack.pack_start(self._ics_event_widget(ev, sg), False, False, 0)
        if count > _ICS_EVENT_CAP:
            rest = Gtk.Label(label=_("… and %d more events")
                             % (count - _ICS_EVENT_CAP))
            rest.get_style_context().add_class("dim-label")
            stack.pack_start(rest, False, False, 0)
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scroll.add(stack)
        self._content.pack_start(scroll, True, True, 0)
        dbg("text/_render_ics: %d events shown of %d"
            % (len(events), count))

    # → REF TXT-DOC-96
    def _ics_event_widget(self, ev, sg):
        # One event as a vCard-style card: frame and shadow via
        # _vcard_card_draw; sg keeps the label column identical.
        summary = _ics_text(ev.get("SUMMARY", ("", ""))[1]) or _("(no summary)")
        rows = []
        start = ev.get("DTSTART")
        end = ev.get("DTEND")
        if start:
            rows.append((_("Start"), _ics_dt(start[1], start[0])))
        if end:
            rows.append((_("End"), _ics_dt(end[1], end[0])))
        location = _ics_text(ev.get("LOCATION", ("", ""))[1])
        if location:
            rows.append((_("Location"), location))
        desc = _ics_text(ev.get("DESCRIPTION", ("", ""))[1])
        if desc:
            if len(desc) > 240:
                desc = desc[:240] + "…"
            rows.append((_("Description"), desc))
        inner = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        # Same air as on the vCards: shadow pad plus card margin.
        inner.set_margin_start(18)
        inner.set_margin_end(18)
        inner.set_margin_top(16)
        inner.set_margin_bottom(19)
        lbl = Gtk.Label()
        lbl.set_markup("<span weight='bold' size='large'>%s</span>"
                       % _pango_escape(summary))
        lbl.set_halign(Gtk.Align.START)
        lbl.set_line_wrap(True)
        inner.pack_start(lbl, False, False, 0)
        pack_meta_grid(rows, inner, wrap=True, title_width=75, size_group=sg)
        outer = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        outer.connect("draw", self._vcard_card_draw)
        outer.pack_start(inner, True, True, 0)
        return outer

    # → REF TXT-DOC-73
    def _render_ebook(self, path, loader, fmt):
        try:
            rows, cover = loader(path)
        except Exception as e:
            dbg("E-book unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("Could not read the e-book: %s") % e)
            self._render_generic()
            return
        if not rows:
            rows = [(_("E-book format"), fmt)]
        pb = None
        if cover:
            try:
                pb = _pixbuf_from_bytes(cover)
            except Exception as exc:
                dbg("E-book cover not displayable: %s" % exc)
        if pb is None:
            pb = _ebook_placeholder()
        if pb is None:
            pack_hint(self._content, _("No cover available – open the file "
                       "via the open button."))
            pack_meta_grid(rows, self._content)
            return
        # 60/40 split like images (F38): _pack_image_capped sets
        # _image_info_box; the info rows end up in the lower part.
        scroll = self._scaled_image(pb, MAX_IMAGE_HEIGHT, upscale=True,
                                    keep_height=True, max_upscale=2.0,
                                    frac_h=0.6)
        self._pack_image_capped(scroll)
        pack_meta_grid(rows, self._image_info_box)

    # → REF TXT-DOC-74
    def _render_epub(self, path):
        self._render_ebook(path, _epub_data, "EPUB")

    # → REF TXT-DOC-75
    def _render_fb2(self, path):
        self._render_ebook(path, _fb2_data, "FB2")

    # → REF TXT-DOC-76
    def _render_mobi(self, path):
        self._render_ebook(path, _mobi_data, "MOBI")

    # → REF TXT-DOC-77
    def _pack_package_capped(self, scroll):
        # → REF TXT-PKG-1
        top = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        try:
            vp = scroll.get_child()
            img = vp.get_child() if vp is not None else None
            if img is not None:
                img.set_halign(Gtk.Align.CENTER)
                img.set_valign(Gtk.Align.CENTER)
        except Exception as e:
            dbg("text/_pack_package_capped: suppressed: %s" % e)
        top.pack_start(scroll, True, True, 0)
        bottom = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        info_scroll = Gtk.ScrolledWindow()
        info_scroll.set_policy(Gtk.PolicyType.NEVER,
                               Gtk.PolicyType.AUTOMATIC)
        info_scroll.set_overlay_scrolling(False)
        info_scroll.add(bottom)
        self._package_info_box = bottom
        top.set_size_request(-1,
                             max(80, int(self._preview_height() * 0.4)))
        top.connect("size-allocate", self._package_split_sync)
        self._content.pack_start(top, False, True, 0)
        sep = Gtk.Separator.new(Gtk.Orientation.HORIZONTAL)
        sep.set_margin_top(8)
        sep.set_margin_bottom(8)
        self._content.pack_start(sep, False, True, 0)
        self._content.pack_start(info_scroll, True, True, 0)

    # → REF TXT-DOC-78
    def _package_split_sync(self, widget, allocation):
        # → REF TXT-PKG-1
        try:
            ch = self._content.get_allocated_height()
            if ch > 100:
                want = max(80, int(ch * 0.4))
                cur = widget.get_size_request()[1] or 0
                if abs(cur - want) > 2:
                    widget.set_size_request(-1, want)
        except Exception as e:
            dbg("text/_package_split_sync: suppressed: %s" % e)

    # → REF TXT-DOC-79
    def _render_package(self, path, loader, fmt):
        try:
            rows, icon = loader(path)
        except Exception as e:
            dbg("Package unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("Could not read the package: %s") % e)
            self._render_generic()
            return
        if not rows:
            rows = [(_("Package format"), fmt)]
        pb = None
        if icon:
            try:
                pb = _pixbuf_from_bytes(icon)
            except Exception as exc:
                dbg("Package icon not displayable: %s" % exc)
        if pb is None:
            pb = _package_placeholder(fmt)
        if pb is None:
            pack_hint(self._content, _("No icon available – open the file "
                       "via the open button."))
            pack_meta_grid(rows, self._content)
            return
        scroll = self._scaled_image(pb, MAX_IMAGE_HEIGHT, upscale=True,
                                    keep_height=True, max_upscale=2.0,
                                    frac_h=0.4)
        self._pack_package_capped(scroll)
        pack_meta_grid(rows, self._package_info_box, wrap=True)

    # → REF TXT-DOC-80
    def _render_deb(self, path):
        self._render_package(path, _deb_data, "DEB")

    # → REF TXT-DOC-81
    def _render_rpm(self, path):
        self._render_package(path, _rpm_data, "RPM")

    # → REF TXT-DOC-82
    def _render_pkg(self, path):
        self._render_package(path, _pkg_data, "PKG")

    # → REF TXT-DOC-83
    def _pack_table(self, headers, rows):
        # → REF TXT-CSV-1
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                          Gtk.PolicyType.AUTOMATIC)
        scroll.set_overlay_scrolling(False)
        view = Gtk.TreeView()
        # F69: class carries the configurable info table font size.
        view.get_style_context().add_class(META_SIZE_CSS_CLASS)
        view.set_hexpand(True)
        view.set_vexpand(True)
        view.set_headers_clickable(True)
        view.set_grid_lines(Gtk.TreeViewGridLines.HORIZONTAL)
        store = Gtk.ListStore(*([str] * len(headers)))
        for row in rows:
            store.append([str(c) for c in row])
        view.set_model(store)
        for i, title in enumerate(headers):
            col = Gtk.TreeViewColumn()
            col.set_title(title)
            col.set_resizable(True)
            col.set_clickable(True)
            col.set_sort_column_id(i)
            cell = Gtk.CellRendererText()
            cell.set_property("ellipsize", Pango.EllipsizeMode.END)
            col.pack_start(cell, True)
            col.add_attribute(cell, "text", i)
            view.append_column(col)
        scroll.add(view)
        self._content.pack_start(scroll, True, True, 0)

    # → REF TXT-DOC-84
    def _render_csv(self, path):
        # → REF TXT-CSV-1
        try:
            headers, rows, delim, truncated = _csv_data(path)
        except Exception as e:
            dbg("CSV unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("The table could not be "
                       "read: %s") % e)
            self._render_generic()
            return
        if not rows:
            pack_hint(self._content, _("The file contains no table "
                      "rows."))
            return
        self._pack_table(headers, rows)
        dbg("text/_render_csv: delimiter %r detected, %d rows"
            % (delim, len(rows)))
        if truncated:
            pack_hint(self._content,
                      _("Preview trimmed (max. %d rows).")
                      % _CSV_ROW_CAP)

    # → REF TXT-DOC-85
    def _render_sqlite(self, path):
        # → REF TXT-SQL-1
        try:
            rows, truncated = _sqlite_data(path)
        except Exception as e:
            dbg("SQLite unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("The database could not be "
                       "read: %s") % e)
            self._render_generic()
            return
        if not rows:
            pack_hint(self._content, _("The database contains no "
                      "tables."))
            return
        self._pack_table([_("Table"), _("Columns"), _("Rows")], rows)
        dbg("text/_render_sqlite: %d tables" % len(rows))
        if truncated:
            pack_hint(self._content,
                      _("Preview trimmed (max. %d tables).")
                      % _SQLITE_TABLE_CAP)

    # --- Structured data preview (JSON / YAML / XML / TOML, 1.27.0) --------

    def _struct_flash_status(self, msg):
        lbl = getattr(self, "_struct_status_lbl", None)
        if lbl is None:
            return
        if getattr(self, "_struct_status_timer", 0):
            try:
                GLib.source_remove(self._struct_status_timer)
            except Exception:
                pass
            self._struct_status_timer = 0
        lbl.set_text(msg)
        lbl.show()

        def _hide():
            self._struct_status_timer = 0
            cur = getattr(self, "_struct_status_lbl", None)
            if cur is not None:
                cur.hide()
            return False

        self._struct_status_timer = GLib.timeout_add(1600, _hide)

    def _struct_copy_to_clipboard(self, text, primary=False):
        if not text:
            self._struct_flash_status(_("No text"))
            return False
        try:
            clip = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
            clip.set_text(text, -1)
            if primary:
                prim = Gtk.Clipboard.get(Gdk.SELECTION_PRIMARY)
                prim.set_text(text, -1)
        except Exception as e:
            dbg("text/_struct_copy_to_clipboard: suppressed: %s" % e)
            return False
        self._struct_flash_status(_("Copied"))
        return True

    def _make_struct_hdr_btn(self, icon_names, fallback, tooltip, callback):
        btn = Gtk.Button()
        img = Gtk.Image.new_from_icon_name(
            pick_icon(icon_names, fallback), Gtk.IconSize.MENU)
        img.show()
        btn.add(img)
        btn.set_relief(Gtk.ReliefStyle.NONE)
        btn.set_tooltip_text(tooltip)
        try:
            btn.set_can_focus(False)
        except Exception:
            pass
        btn.connect("clicked", callback)
        return btn

    def _render_structured_data(self, path, fmt):
        # 1.27.0: collapsible tree view + automatic pretty-print for
        # minified JSON/XML, with instant 1-click switch to syntax-highlighted
        # source/formatted text and safe bounded parsing.
        fd = -1
        try:
            open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
            fd = os.open(path, open_flags)
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                self._render_text(path)
                return
            if st.st_size > _STRUCT_FILE_CAP:
                dbg("text/_render_structured_data: %s exceeds %d B cap - "
                    "plain text fallback" % (os.path.basename(path),
                                             _STRUCT_FILE_CAP))
                self._render_text(path)
                return
            with os.fdopen(fd, "rb") as fh:
                fd = -1
                raw_bytes = fh.read(_STRUCT_FILE_CAP + 1)
            if len(raw_bytes) > _STRUCT_FILE_CAP:
                self._render_text(path)
                return
        except Exception as e:
            self._hint(_("Could not read the file: %s") % e)
            return
        finally:
            if fd >= 0:
                try:
                    os.close(fd)
                except OSError:
                    pass

        try:
            raw_text = raw_bytes.decode("utf-8-sig")
        except UnicodeDecodeError:
            try:
                raw_text = raw_bytes.decode("latin-1")
            except Exception:
                self._render_text(path)
                return

        if not raw_text.strip():
            self._render_text(path)
            return

        parsed = None
        is_xml = (fmt == "xml")
        try:
            if fmt == "json":
                parsed = json.loads(raw_text)
            elif fmt == "toml":
                if _TOML_MOD is None:
                    self._render_text(path)
                    return
                parsed = _TOML_MOD.loads(raw_text)
            elif fmt == "xml":
                if _xml_dtd_rejected(raw_bytes, path):
                    self._render_text(path)
                    pack_hint(
                        self._content,
                        _("XML document type declarations are blocked for "
                          "security – showing source text."))
                    return
                parsed = ElementTree.fromstring(raw_bytes)
            elif fmt == "yaml":
                parsed = _struct_parse_yaml(raw_text)
            else:
                self._render_text(path)
                return
        except _YamlFallbackNeeded as exc:
            dbg("text/_render_structured_data: %s YAML fallback (%s)"
                % (os.path.basename(path), exc))
            self._render_text(path)
            return
        except Exception as exc:
            dbg("text/_render_structured_data: %s parse error (%s) - "
                "plain text fallback" % (os.path.basename(path), exc))
            self._render_text(path)
            pack_hint(
                self._content,
                _("Could not parse %s – showing plain text.") % fmt.upper())
            return

        auto_formatted = _struct_is_minified(raw_text, fmt)
        pretty_text = None
        source_truncated = False
        if auto_formatted:
            try:
                if fmt == "json":
                    pretty_text, source_truncated = _struct_pretty_json_bounded(
                        parsed, MAX_TEXT_BYTES)
                elif fmt == "xml":
                    pretty_text, source_truncated = _struct_pretty_xml_bounded(
                        parsed, raw_bytes, MAX_TEXT_BYTES)
            except Exception as exc:
                dbg("text/_render_structured_data: pretty-print failed: %s"
                    % exc)
                auto_formatted = False
                pretty_text = None
                source_truncated = False

        if pretty_text is not None:
            display_source = pretty_text
        else:
            if len(raw_text) > MAX_TEXT_BYTES:
                display_source = raw_text[:MAX_TEXT_BYTES]
                source_truncated = True
            else:
                display_source = raw_text

        # Build compact header bar: [Tree | Pretty-Print/Source] ... [Expand][Collapse][Copy]
        hdr = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=4)

        switcher = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=0)
        switcher.get_style_context().add_class("linked")

        btn_tree = Gtk.ToggleButton(label=_("Tree"))
        btn_source = Gtk.ToggleButton(
            label=_("Pretty-Print") if auto_formatted else _("Source"))
        for b in (btn_tree, btn_source):
            try:
                b.set_can_focus(False)
            except Exception:
                pass
        switcher.pack_start(btn_tree, False, False, 0)
        switcher.pack_start(btn_source, False, False, 0)
        hdr.pack_start(switcher, False, False, 0)

        lbl_info = Gtk.Label(label="")
        lbl_info.get_style_context().add_class("dim-label")
        lbl_info.set_ellipsize(Pango.EllipsizeMode.END)
        lbl_info.set_xalign(0.0)
        hdr.pack_start(lbl_info, True, True, 4)

        btn_copy = self._make_struct_hdr_btn(
            ("edit-copy-symbolic", "edit-copy"), "edit-copy",
            _("Copy"), lambda *a: _on_hdr_copy())
        hdr.pack_end(btn_copy, False, False, 0)

        btn_collapse = self._make_struct_hdr_btn(
            ("go-up-symbolic", "list-remove-symbolic"), "go-up",
            _("Collapse all"), lambda *a: _do_collapse_all())
        btn_expand = self._make_struct_hdr_btn(
            ("go-down-symbolic", "list-add-symbolic"), "go-down",
            _("Expand all"), lambda *a: _do_expand_all())
        btn_collapse.set_no_show_all(True)
        btn_expand.set_no_show_all(True)
        hdr.pack_end(btn_collapse, False, False, 0)
        hdr.pack_end(btn_expand, False, False, 0)

        lbl_status = Gtk.Label(label="")
        lbl_status.get_style_context().add_class("dim-label")
        lbl_status.set_no_show_all(True)
        lbl_status.hide()
        self._struct_status_lbl = lbl_status
        hdr.pack_end(lbl_status, False, False, 4)

        self._content.pack_start(hdr, False, False, 0)

        stack = Gtk.Stack()
        stack.set_transition_type(Gtk.StackTransitionType.NONE)
        stack.set_hexpand(True)
        stack.set_vexpand(True)
        self._content.pack_start(stack, True, True, 0)

        tree_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        src_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        stack.add_named(tree_box, "tree")
        stack.add_named(src_box, "source")

        state = {
            "tree_built": False,
            "src_built": False,
            "tree_view": None,
            "store": None,
            "node_count": 0,
            "tree_truncated": False,
            "copy_nodes": {},
            "syncing": False,
        }

        def _row_copy_text(store, it):
            path_str = store.get_value(it, 4) or ""
            raw_val = store.get_value(it, 3)
            if raw_val:
                return raw_val
            obj = state["copy_nodes"].get(path_str)
            if obj is not None:
                try:
                    if isinstance(obj, ElementTree.Element):
                        txt, _tr = _struct_pretty_xml_bounded(
                            obj, b"", _STRUCT_COPY_JSON_CAP)
                        return txt
                    txt, _tr = _struct_pretty_json_bounded(
                        obj, _STRUCT_COPY_JSON_CAP)
                    return txt
                except Exception:
                    return str(obj)[:_STRUCT_COPY_JSON_CAP]
            return store.get_value(it, 1) or ""

        def _selected_iter():
            tv = state["tree_view"]
            if tv is None:
                return None, None
            sel = tv.get_selection()
            if sel is None:
                return None, None
            return sel.get_selected()

        def _copy_selected_value():
            model, it = _selected_iter()
            if model is None or it is None:
                return self._struct_copy_to_clipboard(display_source)
            return self._struct_copy_to_clipboard(
                _row_copy_text(model, it), primary=True)

        def _copy_selected_key():
            model, it = _selected_iter()
            if model is None or it is None:
                return False
            return self._struct_copy_to_clipboard(
                model.get_value(it, 0) or "", primary=True)

        def _copy_selected_path():
            model, it = _selected_iter()
            if model is None or it is None:
                return False
            return self._struct_copy_to_clipboard(
                model.get_value(it, 4) or "", primary=True)

        def _do_expand_all():
            tv = state["tree_view"]
            st_model = state["store"]
            if tv is None or st_model is None:
                return
            if state["node_count"] <= _STRUCT_EXPAND_ALL_CAP:
                tv.expand_all()
                return
            # Large tree: expand root + first child level to stay responsive.
            it = st_model.get_iter_first()
            while it is not None:
                p = st_model.get_path(it)
                tv.expand_row(p, False)
                child = st_model.iter_children(it)
                while child is not None:
                    tv.expand_row(st_model.get_path(child), False)
                    child = st_model.iter_next(child)
                it = st_model.iter_next(it)

        def _do_collapse_all():
            tv = state["tree_view"]
            if tv is not None:
                tv.collapse_all()

        def _on_hdr_copy():
            if stack.get_visible_child_name() == "tree":
                _copy_selected_value()
            else:
                self._struct_copy_to_clipboard(display_source)

        def _ensure_tree():
            if state["tree_built"]:
                return
            state["tree_built"] = True
            # Columns: 0=Key, 1=Display Value, 2=Type, 3=Copy Scalar, 4=Path
            store = Gtk.TreeStore(str, str, str, str, str)
            counter = [0]
            truncated_flag = [False]
            copy_nodes = state["copy_nodes"]
            if is_xml:
                _struct_populate_xml(
                    store, None, parsed, "", counter, truncated_flag,
                    copy_nodes, 0)
            else:
                _struct_populate_data(
                    store, None, parsed, "", counter, truncated_flag,
                    copy_nodes, 0)
            state["store"] = store
            state["node_count"] = counter[0]
            state["tree_truncated"] = truncated_flag[0]

            view = Gtk.TreeView(model=store)
            view.get_style_context().add_class(META_SIZE_CSS_CLASS)
            view.set_hexpand(True)
            view.set_vexpand(True)
            view.set_enable_tree_lines(True)
            view.set_grid_lines(Gtk.TreeViewGridLines.HORIZONTAL)
            view.set_search_column(0)

            col_key = Gtk.TreeViewColumn(_("Key"))
            col_key.set_resizable(True)
            col_key.set_expand(False)
            col_key.set_min_width(90)
            rend_key = Gtk.CellRendererText()
            rend_key.set_property("ellipsize", Pango.EllipsizeMode.END)
            col_key.pack_start(rend_key, True)
            col_key.add_attribute(rend_key, "text", 0)
            view.append_column(col_key)

            col_val = Gtk.TreeViewColumn(_("Value"))
            col_val.set_resizable(True)
            col_val.set_expand(True)
            rend_val = Gtk.CellRendererText()
            rend_val.set_property("ellipsize", Pango.EllipsizeMode.END)
            col_val.pack_start(rend_val, True)
            col_val.add_attribute(rend_val, "text", 1)
            view.append_column(col_val)

            col_type = Gtk.TreeViewColumn(_("Type"))
            col_type.set_resizable(True)
            col_type.set_expand(False)
            rend_type = Gtk.CellRendererText()
            rend_type.set_property("foreground", "#7f8c8d")
            col_type.pack_start(rend_type, False)
            col_type.add_attribute(rend_type, "text", 2)
            view.append_column(col_type)

            # Expand top-level roots so structure is immediately visible.
            it = store.get_iter_first()
            while it is not None:
                view.expand_row(store.get_path(it), False)
                it = store.iter_next(it)

            def _on_row_activated(tv, tree_path, _col):
                if tv.row_expanded(tree_path):
                    tv.collapse_row(tree_path)
                else:
                    tv.expand_row(tree_path, False)

            def _on_key_press(_tv, event):
                ctrl = bool(event.state & Gdk.ModifierType.CONTROL_MASK)
                keyval = event.keyval
                if ctrl and keyval in (Gdk.KEY_c, Gdk.KEY_C):
                    _copy_selected_value()
                    return True
                return False

            def _on_button_press(tv, event):
                if event.button != 3:
                    return False
                hit = tv.get_path_at_pos(int(event.x), int(event.y))
                if hit is not None:
                    tpath = hit[0]
                    tv.get_selection().select_path(tpath)
                menu = Gtk.Menu()
                mi_val = Gtk.MenuItem(label=_("Copy value"))
                mi_val.connect("activate", lambda *a: _copy_selected_value())
                menu.append(mi_val)

                mi_key = Gtk.MenuItem(label=_("Copy key"))
                mi_key.connect("activate", lambda *a: _copy_selected_key())
                menu.append(mi_key)

                mi_path = Gtk.MenuItem(label=_("Copy path"))
                mi_path.connect("activate", lambda *a: _copy_selected_path())
                menu.append(mi_path)

                menu.append(Gtk.SeparatorMenuItem())

                mi_exp = Gtk.MenuItem(label=_("Expand all"))
                mi_exp.connect("activate", lambda *a: _do_expand_all())
                menu.append(mi_exp)

                mi_col = Gtk.MenuItem(label=_("Collapse all"))
                mi_col.connect("activate", lambda *a: _do_collapse_all())
                menu.append(mi_col)

                menu.show_all()
                self._struct_ctx_menu = menu
                try:
                    menu.popup_at_pointer(event)
                except Exception:
                    menu.popup(None, None, None, None, event.button, event.time)
                return True

            view.connect("row-activated", _on_row_activated)
            view.connect("key-press-event", _on_key_press)
            view.connect("button-press-event", _on_button_press)

            scroll = Gtk.ScrolledWindow()
            scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                              Gtk.PolicyType.AUTOMATIC)
            scroll.set_overlay_scrolling(False)
            scroll.add(view)
            tree_box.pack_start(scroll, True, True, 0)
            if truncated_flag[0]:
                pack_hint(
                    tree_box,
                    _("Preview trimmed (max. %d entries).") % _STRUCT_NODE_CAP)
            tree_box.show_all()
            state["tree_view"] = view

        def _ensure_source():
            if state["src_built"]:
                return
            state["src_built"] = True
            self._text_view(
                display_source,
                font="Monospace 9",
                linenumbers=self._conf_text_linenumbers,
                source_path=path,
                container=src_box)
            if auto_formatted:
                pack_hint(
                    src_box,
                    _("Auto-formatted (minified %s).") % fmt.upper())
            if source_truncated:
                pack_hint(src_box, _("Preview trimmed (long file)."))
            src_box.show_all()

        def _update_header_for(mode):
            if mode == "tree":
                btn_expand.show()
                btn_collapse.show()
                btn_copy.set_tooltip_text(_("Copy selected value"))
                lbl_info.set_text(
                    "%s · %d" % (fmt.upper(), state["node_count"]))
            else:
                btn_expand.hide()
                btn_collapse.hide()
                btn_copy.set_tooltip_text(
                    _("Copy formatted text") if auto_formatted
                    else _("Copy source text"))
                lbl_info.set_text(
                    "%s · %s" % (fmt.upper(), _("Auto-formatted"))
                    if auto_formatted else fmt.upper())

        def _switch_mode(mode):
            if state["syncing"]:
                return
            state["syncing"] = True
            try:
                if mode == "tree":
                    _ensure_tree()
                    btn_tree.set_active(True)
                    btn_source.set_active(False)
                    stack.set_visible_child_name("tree")
                else:
                    _ensure_source()
                    btn_tree.set_active(False)
                    btn_source.set_active(True)
                    stack.set_visible_child_name("source")
                _update_header_for(mode)
            finally:
                state["syncing"] = False

        def _on_tree_toggled(btn):
            if state["syncing"]:
                return
            if btn.get_active():
                _switch_mode("tree")
            else:
                btn.set_active(True)

        def _on_source_toggled(btn):
            if state["syncing"]:
                return
            if btn.get_active():
                _switch_mode("source")
            else:
                btn.set_active(True)

        btn_tree.connect("toggled", _on_tree_toggled)
        btn_source.connect("toggled", _on_source_toggled)

        # Minified JSON/XML opens directly in auto-formatted Pretty-Print;
        # regular structured files open in the collapsible Tree view.
        initial_mode = "source" if auto_formatted else "tree"
        _switch_mode(initial_mode)
        self._last_textish = True
        dbg("text/_render_structured_data: %s (%s, initial=%s, minified=%s)"
            % (os.path.basename(path), fmt, initial_mode, auto_formatted))

    # → REF TXT-DOC-86
    def _render_font(self, path):
        try:
            reg, fmt, faces = _font_faces(path)
        except Exception as e:
            dbg("Font unreadable (%s): %s" % (path, e))
            pack_hint(self._content, _("Could not read the font: %s") % e)
            self._render_generic()
            return
        if not HAVE_PANGOCAIRO:
            pack_hint(self._content, _("Font preview unavailable – install "
                       "the python3-cairo and gir1.2-pango packages."))
            self._render_generic()
            return
        # F11: single fonts show Family/Style in the info table,
        # collections keep the per-face header labels instead.
        if len(faces) == 1:
            pack_meta_grid([(_("Format"), fmt), (_("Family"), faces[0][0]),
                            (_("Style"), faces[0][1])], self._content)
        else:
            pack_meta_grid([(_("Format"), fmt),
                            (_("Fonts"), "%d" % len(faces))], self._content)
        if not _fc_add_font_file(reg):
            dbg("Font could not be added to Fontconfig: %s"
                % reg)

        # Fresh font map + own context: sees the new family.
        try:
            fctx = PangoCairo.FontMap.new().create_context()
        except Exception as e:
            dbg("Pango context failed: %s" % e)
            pack_hint(self._content, _("Font preview unavailable."))
            self._render_generic()
            return
        if not _font_known(fctx.get_font_map(), faces[0][0]):
            dbg("Pango does not know the family: %s" % faces[0][0])
            pack_hint(self._content, _("The font could not be registered – "
                       "the waterfall shows the fallback font."))

        # Theme text color. F12 fix (0.34.0): get_color() requires a
        # state in GTK3; StateFlags.NORMAL reads the theme color (→ REF TXT-FONT-2).
        fg = (0.13, 0.13, 0.13)
        try:
            c = self.get_style_context().get_color(
                Gtk.StateFlags.NORMAL)
            fg = (c.red, c.green, c.blue)
        except Exception as e:
            dbg("text/_render_font: suppressed: %s" % e)

        # F11: EVERY face of a collection gets its own waterfall
        # (capped); one live item per waterfall (F68).
        shown = faces[:_TTC_FACE_CAP]
        self._font_wf = []
        for family, style in shown:
            if len(faces) > 1:
                head = Gtk.Label()
                head.set_markup("<b>%s</b> – %s" % (
                    GLib.markup_escape_text(family),
                    GLib.markup_escape_text(style)))
                head.set_halign(Gtk.Align.START)
                head.set_margin_top(8)
                self._content.pack_start(head, False, False, 0)
            img = Gtk.Image()
            img.set_halign(Gtk.Align.CENTER)
            img.set_valign(Gtk.Align.START)
            scroll = Gtk.ScrolledWindow()
            # AUTOMATIC in both directions: stops the child minimum
            # width from propagating – the pane stays draggable.
            scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                              Gtk.PolicyType.AUTOMATIC)
            scroll.add(img)
            self._content.pack_start(scroll, True, True, 0)
            self._font_wf.append({"family": family, "fctx": fctx,
                                  "fg": fg,
                                  "text": self._conf_font_sample_text,
                                  "img": img, "scroll": scroll,
                                  "last_w": -1})
        if len(faces) > _TTC_FACE_CAP:
            pack_hint(self._content,
                      _("First %d of %d fonts – the rest is not shown.")
                      % (_TTC_FACE_CAP, len(faces)))
        self._apply_font_scale(immediate=True)

    # → REF TXT-DOC-98
    def _apply_font_scale(self, immediate=False):
        # Generation-guarded, debounced async waterfall rescale
        # (same non-blocking discipline as _apply_scale / _apply_pdf_scale):
        # never rasterizes synchronously inside size-allocate, so
        # rapid width toggles collapse into ONE render at the settled
        # column width and GTK3 never drops the follow-up relayout.
        if getattr(self, "_destroyed", False) or not self._font_wf:
            return
        self._font_scale_gen = getattr(self, "_font_scale_gen", 0) + 1
        gen = self._font_scale_gen
        old_timer = getattr(self, "_font_scale_timer", None)
        if old_timer is not None:
            try:
                GLib.source_remove(old_timer)
            except Exception as e:
                dbg("text/_apply_font_scale: suppressed: %s" % e)
            self._font_scale_timer = None
        if immediate:
            GLib.idle_add(self._font_scale_start, gen)
        else:
            self._font_scale_timer = GLib.timeout_add(
                50, self._font_scale_start, gen)

    def _font_scale_start(self, gen):
        self._font_scale_timer = None
        if (getattr(self, "_destroyed", False)
                or gen != getattr(self, "_font_scale_gen", 0)
                or not self._font_wf):
            return False
        target = self._preview_width()
        GLib.idle_add(self._font_scale_step, 0, target, gen)
        return False

    def _font_scale_step(self, i, target, gen):
        if (getattr(self, "_destroyed", False)
                or gen != getattr(self, "_font_scale_gen", 0)):
            return False
        wfs = self._font_wf or []
        if i >= len(wfs):
            return False
        wf = wfs[i]
        try:
            # Same 8 px threshold as PDF pages: skip tiny jitter.
            if abs(target - wf["last_w"]) >= 8:
                wf["last_w"] = target
                pb = _font_waterfall_pixbuf(
                    wf["family"], wf["fctx"], wf["fg"], wf["text"],
                    target)
                sw, sh = pb.get_width(), pb.get_height()
                # Native 1x pixbuf rarely needs scaling; only shrink
                # if it exceeds target width or MAX_IMAGE_HEIGHT.
                f = min(float(target) / max(1, sw), 1.0)
                if f * sh > MAX_IMAGE_HEIGHT:
                    f = float(MAX_IMAGE_HEIGHT) / max(1, sh)
                if f < 0.999:
                    pb = pb.scale_simple(
                        max(1, int(sw * f)), max(1, int(sh * f)),
                        GdkPixbuf.InterpType.BILINEAR)
                wf["img"].set_from_pixbuf(pb)
                wf["img"].queue_resize()
                scroll = wf.get("scroll")
                if scroll is not None:
                    scroll.queue_resize()
        except Exception as e:
            dbg("text/_font_scale_step: suppressed: %s" % e)
        GLib.idle_add(self._font_scale_step, i + 1, target, gen)
        return False


# --- Structured data helpers (JSON / YAML / XML / TOML, 1.27.0) -----------

_STRUCT_FILE_CAP = 2 * 1024 * 1024   # 2 MB cap for structured parsing
_STRUCT_NODE_CAP = 10000             # max TreeStore entries
_STRUCT_DEPTH_CAP = 64               # max nesting depth
_STRUCT_VAL_CAP = 240                # max display chars per TreeView cell
_STRUCT_COPY_SCALAR_CAP = 65536      # max scalar chars cached for clipboard
_STRUCT_COPY_JSON_CAP = 512 * 1024   # max serialized chars on subtree copy
_STRUCT_EXPAND_ALL_CAP = 500         # full expand threshold
_YAML_MAX_DOCS = 64                  # max multi-document stream chunks
_YAML_MAX_DEPTH = 64                 # max YAML nesting depth
_YAML_MAX_EXPANDED_NODES = 100000    # anti-alias-bomb expanded node budget
_YAML_BOUNDED_LOADER_CLS = None


class _YamlFallbackNeeded(Exception):
    pass


def _struct_is_minified(raw, fmt):
    """Detect single-line or heavily minified JSON / XML."""
    if fmt not in ("json", "xml"):
        return False
    s = raw.strip()
    if len(s) < 120:
        return False
    nl = s.count("\n")
    if nl <= 2:
        return True
    if nl <= 5 and (len(s) / (nl + 1)) > 200:
        return True
    return False


def _struct_pretty_json_bounded(obj, cap=MAX_TEXT_BYTES):
    """Stream-format JSON with a hard output cap (prevents deep-indent OOM)."""
    enc = json.JSONEncoder(indent=2, ensure_ascii=False, default=str)
    chunks = []
    total = 0
    truncated = False
    for piece in enc.iterencode(obj):
        if total + len(piece) > cap:
            rem = cap - total
            if rem > 0:
                chunks.append(piece[:rem])
            truncated = True
            break
        chunks.append(piece)
        total += len(piece)
    return "".join(chunks), truncated


def _xml_escape_text(text):
    return (text.replace("&", "&amp;")
                .replace("<", "&lt;")
                .replace(">", "&gt;"))


def _xml_escape_attr(val):
    return _xml_escape_text(val).replace('"', "&quot;")


def _struct_pretty_xml_bounded(root, raw_bytes=b"", cap=MAX_TEXT_BYTES):
    """Iterative, output-capped XML pretty-printer (prevents deep-indent OOM)."""
    chunks = []
    total = 0
    truncated = False

    def _emit(part):
        nonlocal total, truncated
        if truncated or not part:
            return not truncated
        if total + len(part) > cap:
            rem = cap - total
            if rem > 0:
                chunks.append(part[:rem])
                total += rem
            truncated = True
            return False
        chunks.append(part)
        total += len(part)
        return True

    if raw_bytes:
        head = raw_bytes[:120].lstrip()
        if head.startswith(b"<?xml"):
            end = head.find(b"?>")
            if end > 0:
                decl = head[:end + 2].decode("utf-8", "replace")
                _emit(decl + "\n")

    # Iterative DFS stack: ("open", elem, depth, ns_declared) | ("close", tag, depth)
    stack = [("open", root, 0)]
    while stack and not truncated:
        item = stack.pop()
        kind = item[0]
        if kind == "close":
            tag_name, depth = item[1], item[2]
            indent = "  " * min(depth, _STRUCT_DEPTH_CAP)
            _emit("%s</%s>\n" % (indent, tag_name))
            continue

        elem, depth = item[1], item[2]
        local_tag, ns_uri = _xml_split_tag(elem.tag)
        indent = "  " * min(depth, _STRUCT_DEPTH_CAP)
        attrs = []
        if ns_uri and depth == 0:
            attrs.append('xmlns="%s"' % _xml_escape_attr(ns_uri))
        for ak, av in (elem.attrib or {}).items():
            ak_local, _ = _xml_split_tag(ak)
            attrs.append('%s="%s"' % (ak_local, _xml_escape_attr(str(av))))
        attr_str = (" " + " ".join(attrs)) if attrs else ""
        children = list(elem)
        text = (elem.text or "").strip()

        if not children:
            if text:
                _emit("%s<%s%s>%s</%s>\n" % (
                    indent, local_tag, attr_str, _xml_escape_text(text),
                    local_tag))
            else:
                _emit("%s<%s%s />\n" % (indent, local_tag, attr_str))
            continue

        _emit("%s<%s%s>\n" % (indent, local_tag, attr_str))
        if text:
            c_ind = "  " * min(depth + 1, _STRUCT_DEPTH_CAP)
            _emit("%s%s\n" % (c_ind, _xml_escape_text(text)))
        stack.append(("close", local_tag, depth))
        for ch in reversed(children):
            stack.append(("open", ch, depth + 1))

    return "".join(chunks).rstrip("\n"), truncated


def _struct_pretty_xml(raw_bytes):
    root = ElementTree.fromstring(raw_bytes)
    out, _tr = _struct_pretty_xml_bounded(root, raw_bytes, MAX_TEXT_BYTES)
    return out


def _struct_cell_text(text):
    """Single-line display string capped for snappy TreeView rendering."""
    if not text:
        return ""
    if "\n" in text or "\r" in text or "\t" in text:
        text = text.replace("\r\n", " ↵ ").replace("\n", " ↵ ").replace(
            "\r", " ↵ ").replace("\t", " ")
    if len(text) > _STRUCT_VAL_CAP:
        return text[:_STRUCT_VAL_CAP - 1] + "…"
    return text


def _struct_scalar_info(val):
    """Return (display_val, type_label, copy_text) for a scalar value."""
    if val is None:
        return "null", "null", "null"
    if isinstance(val, bool):
        s = "true" if val else "false"
        return s, "bool", s
    if isinstance(val, (int, float)):
        s = str(val)
        return s, "number", s
    if isinstance(val, (datetime.datetime, datetime.date, datetime.time)):
        s = val.isoformat()
        return s, "date", s
    if isinstance(val, (bytes, bytearray)):
        s = "<%d bytes>" % len(val)
        return s, "bytes", s
    s = str(val)
    copy_s = s if len(s) <= _STRUCT_COPY_SCALAR_CAP else s[:_STRUCT_COPY_SCALAR_CAP]
    return _struct_cell_text(s), "string", copy_s


def _struct_join_path(parent_path, key, is_index=False):
    if is_index:
        return "%s[%s]" % (parent_path, key)
    if not parent_path:
        return str(key)
    ks = str(key)
    if ks and all(c.isalnum() or c in "_-" for c in ks):
        return "%s.%s" % (parent_path, ks)
    return "%s[%r]" % (parent_path, ks)


def _struct_populate_data(store, parent, obj, path_prefix, counter,
                          truncated, copy_nodes, depth):
    if counter[0] >= _STRUCT_NODE_CAP:
        truncated[0] = True
        return
    if depth >= _STRUCT_DEPTH_CAP:
        counter[0] += 1
        store.append(parent, ["…", _("Max nesting depth reached"), "limit", "", path_prefix])
        return

    if isinstance(obj, dict):
        if parent is None and not obj:
            counter[0] += 1
            store.append(None, ["(root)", "{}", "object", "{}", ""])
            return
        for k, v in obj.items():
            if counter[0] >= _STRUCT_NODE_CAP:
                truncated[0] = True
                return
            ks = str(k)
            p = _struct_join_path(path_prefix, ks, is_index=False)
            counter[0] += 1
            if isinstance(v, dict):
                summary = "{}" if not v else ("{%d}" % len(v))
                it = store.append(parent, [_struct_cell_text(ks), summary, "object", "", p])
                copy_nodes[p] = v
                _struct_populate_data(
                    store, it, v, p, counter, truncated, copy_nodes, depth + 1)
            elif isinstance(v, (list, tuple)):
                summary = "[]" if not v else ("[%d]" % len(v))
                it = store.append(parent, [_struct_cell_text(ks), summary, "array", "", p])
                copy_nodes[p] = v
                _struct_populate_data(
                    store, it, v, p, counter, truncated, copy_nodes, depth + 1)
            else:
                disp, tname, cval = _struct_scalar_info(v)
                store.append(parent, [_struct_cell_text(ks), disp, tname, cval, p])
    elif isinstance(obj, (list, tuple)):
        if parent is None and not obj:
            counter[0] += 1
            store.append(None, ["(root)", "[]", "array", "[]", ""])
            return
        for idx, v in enumerate(obj):
            if counter[0] >= _STRUCT_NODE_CAP:
                truncated[0] = True
                return
            ks = "[%d]" % idx
            p = _struct_join_path(path_prefix, idx, is_index=True)
            counter[0] += 1
            if isinstance(v, dict):
                summary = "{}" if not v else ("{%d}" % len(v))
                it = store.append(parent, [ks, summary, "object", "", p])
                copy_nodes[p] = v
                _struct_populate_data(
                    store, it, v, p, counter, truncated, copy_nodes, depth + 1)
            elif isinstance(v, (list, tuple)):
                summary = "[]" if not v else ("[%d]" % len(v))
                it = store.append(parent, [ks, summary, "array", "", p])
                copy_nodes[p] = v
                _struct_populate_data(
                    store, it, v, p, counter, truncated, copy_nodes, depth + 1)
            else:
                disp, tname, cval = _struct_scalar_info(v)
                store.append(parent, [ks, disp, tname, cval, p])
    else:
        counter[0] += 1
        disp, tname, cval = _struct_scalar_info(obj)
        store.append(parent, ["(root)", disp, tname, cval, path_prefix])


def _xml_split_tag(tag):
    if isinstance(tag, str) and tag.startswith("{"):
        end = tag.find("}")
        if end > 1:
            return tag[end + 1:], tag[1:end]
    return str(tag), ""


def _struct_populate_xml(store, parent, elem, path_prefix, counter,
                         truncated, copy_nodes, depth, sibling_suffix=""):
    if counter[0] >= _STRUCT_NODE_CAP:
        truncated[0] = True
        return
    if depth >= _STRUCT_DEPTH_CAP:
        counter[0] += 1
        store.append(parent, ["…", _("Max nesting depth reached"), "limit", "", path_prefix])
        return

    local_tag, ns_uri = _xml_split_tag(elem.tag)
    children = list(elem)
    attrib = elem.attrib or {}
    text = (elem.text or "").strip()
    cur_path = "%s/%s%s" % (path_prefix, local_tag, sibling_suffix)

    has_attrs = bool(attrib) or (bool(ns_uri) and parent is None)
    counter[0] += 1
    if not children and not has_attrs:
        copy_s = text if len(text) <= _STRUCT_COPY_SCALAR_CAP else text[:_STRUCT_COPY_SCALAR_CAP]
        store.append(
            parent,
            [_struct_cell_text(local_tag), _struct_cell_text(text),
             "element", copy_s, cur_path])
        return

    if children:
        summary = "<%d>" % len(children)
    elif text:
        summary = _struct_cell_text(text)
    else:
        summary = ""
    it = store.append(
        parent,
        [_struct_cell_text(local_tag), summary, "element", "", cur_path])
    copy_nodes[cur_path] = elem

    if ns_uri and parent is None and counter[0] < _STRUCT_NODE_CAP:
        counter[0] += 1
        ap = cur_path + "/@xmlns"
        store.append(
            it, ["@xmlns", _struct_cell_text(ns_uri), "attr", ns_uri, ap])

    for ak, av in attrib.items():
        if counter[0] >= _STRUCT_NODE_CAP:
            truncated[0] = True
            return
        ak_local, _ = _xml_split_tag(ak)
        counter[0] += 1
        ap = "%s/@%s" % (cur_path, ak_local)
        av_s = str(av)
        copy_s = av_s if len(av_s) <= _STRUCT_COPY_SCALAR_CAP else av_s[:_STRUCT_COPY_SCALAR_CAP]
        store.append(
            it, ["@" + _struct_cell_text(ak_local),
                 _struct_cell_text(av_s), "attr", copy_s, ap])

    if text and (children or has_attrs) and counter[0] < _STRUCT_NODE_CAP:
        counter[0] += 1
        tp = cur_path + "/#text"
        copy_s = text if len(text) <= _STRUCT_COPY_SCALAR_CAP else text[:_STRUCT_COPY_SCALAR_CAP]
        store.append(it, ["#text", _struct_cell_text(text), "text", copy_s, tp])

    tag_totals = {}
    for ch in children:
        lt, _ = _xml_split_tag(ch.tag)
        tag_totals[lt] = tag_totals.get(lt, 0) + 1
    tag_seen = {}
    for ch in children:
        if counter[0] >= _STRUCT_NODE_CAP:
            truncated[0] = True
            return
        lt, _ = _xml_split_tag(ch.tag)
        idx = tag_seen.get(lt, 0)
        tag_seen[lt] = idx + 1
        sfx = ("[%d]" % idx) if tag_totals[lt] > 1 else ""
        _struct_populate_xml(
            store, it, ch, cur_path, counter, truncated, copy_nodes,
            depth + 1, sibling_suffix=sfx)


def _struct_yaml_loader():
    """Build a bounded PyYAML SafeLoader blocking alias bombs, cycles and deep trees."""
    global _YAML_BOUNDED_LOADER_CLS
    if _YAML_BOUNDED_LOADER_CLS is not None:
        return _YAML_BOUNDED_LOADER_CLS
    if not HAVE_YAML or _YAML_MOD is None:
        return None
    alias_ev_cls = getattr(_YAML_MOD, "AliasEvent", None)
    base_cls = getattr(_YAML_MOD, "SafeLoader", None)
    if base_cls is None:
        return None

    class _BoundedSafeLoader(base_cls):
        def __init__(self, stream):
            super().__init__(stream)
            self._pvw_depth = 0
            self._pvw_expanded = 0
            self._pvw_active_anchors = set()
            self._pvw_anchor_weights = {}

        def compose_node(self, parent, index):
            if alias_ev_cls is not None and self.check_event(alias_ev_cls):
                ev = self.get_event()
                anchor = ev.anchor
                if anchor not in self.anchors:
                    raise ValueError("Undefined YAML alias: %s" % anchor)
                if anchor in self._pvw_active_anchors:
                    raise ValueError("Cyclic YAML alias rejected")
                w = self._pvw_anchor_weights.get(anchor, 1)
                self._pvw_expanded += w
                if self._pvw_expanded > _YAML_MAX_EXPANDED_NODES:
                    raise ValueError("YAML alias expansion limit exceeded")
                return self.anchors[anchor]

            self._pvw_depth += 1
            if self._pvw_depth > _YAML_MAX_DEPTH:
                raise ValueError("YAML nesting depth exceeded")
            self._pvw_expanded += 1
            if self._pvw_expanded > _YAML_MAX_EXPANDED_NODES:
                raise ValueError("YAML node limit exceeded")

            ev = self.peek_event()
            anchor = getattr(ev, "anchor", None)
            start_weight = self._pvw_expanded - 1
            if anchor is not None:
                self._pvw_active_anchors.add(anchor)
            try:
                node = super().compose_node(parent, index)
            finally:
                self._pvw_depth -= 1
                if anchor is not None:
                    self._pvw_active_anchors.discard(anchor)
                    self._pvw_anchor_weights[anchor] = max(
                        1, self._pvw_expanded - start_weight)
            return node

    _YAML_BOUNDED_LOADER_CLS = _BoundedSafeLoader
    return _BoundedSafeLoader


def _struct_parse_yaml(raw):
    """Parse YAML via bounded PyYAML SafeLoader when installed, else basic fallback."""
    if HAVE_YAML and _YAML_MOD is not None:
        loader_cls = _struct_yaml_loader()
        if loader_cls is not None:
            stream = _YAML_MOD.load_all(raw, Loader=loader_cls)
        else:
            stream = _YAML_MOD.safe_load_all(raw)
        docs = []
        for d in stream:
            if d is None:
                continue
            if len(docs) >= _YAML_MAX_DOCS:
                raise ValueError("YAML document count limit exceeded")
            docs.append(d)
        if not docs:
            return {}
        if len(docs) == 1:
            return docs[0]
        return {"Document %d" % (i + 1): d for i, d in enumerate(docs)}
    return _yaml_parse_basic(raw)


def _yaml_strip_comment(line):
    in_sq = False
    in_dq = False
    esc = False
    for i, ch in enumerate(line):
        if esc:
            esc = False
            continue
        if in_dq:
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_dq = False
        elif in_sq:
            if ch == "'":
                in_sq = False
        else:
            if ch == '"':
                in_dq = True
            elif ch == "'":
                in_sq = True
            elif ch == "#" and (i == 0 or line[i - 1] in (" ", "\t")):
                return line[:i].rstrip()
    return line.rstrip()


def _yaml_split_kv(text):
    """Split a YAML mapping line 'key: value' outside quotes/brackets."""
    in_sq = False
    in_dq = False
    esc = False
    depth = 0
    for i, ch in enumerate(text):
        if esc:
            esc = False
            continue
        if in_dq:
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_dq = False
        elif in_sq:
            if ch == "'":
                in_sq = False
        else:
            if ch == '"':
                in_dq = True
            elif ch == "'":
                in_sq = True
            elif ch in "[{":
                depth += 1
            elif ch in "]}":
                depth = max(0, depth - 1)
            elif ch == ":" and depth == 0:
                if i + 1 == len(text) or text[i + 1] in (" ", "\t"):
                    return text[:i].strip(), text[i + 1:].strip()
    return None, None


def _yaml_split_flow(inner):
    items = []
    cur = []
    in_sq = False
    in_dq = False
    esc = False
    depth = 0
    for ch in inner:
        if esc:
            cur.append(ch)
            esc = False
            continue
        if in_dq:
            cur.append(ch)
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_dq = False
        elif in_sq:
            cur.append(ch)
            if ch == "'":
                in_sq = False
        else:
            if ch == '"':
                in_dq = True
                cur.append(ch)
            elif ch == "'":
                in_sq = True
                cur.append(ch)
            elif ch in "[{":
                depth += 1
                cur.append(ch)
            elif ch in "]}":
                depth = max(0, depth - 1)
                cur.append(ch)
            elif ch == "," and depth == 0:
                items.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        items.append(tail)
    return items


def _yaml_parse_scalar(val, depth=0):
    if depth > 16:
        raise _YamlFallbackNeeded("flow nesting too deep")
    s = val.strip()
    if not s or s in ("null", "Null", "NULL", "~"):
        return None
    if s[0] in ("&", "*", "!"):
        raise _YamlFallbackNeeded("anchors/tags require PyYAML")
    if s in ("true", "True", "TRUE"):
        return True
    if s in ("false", "False", "FALSE"):
        return False
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        try:
            return json.loads(s)
        except Exception:
            return s[1:-1]
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    if s.startswith("[") and s.endswith("]"):
        inner = s[1:-1].strip()
        if not inner:
            return []
        return [_yaml_parse_scalar(x, depth + 1) for x in _yaml_split_flow(inner)]
    if s.startswith("{") and s.endswith("}"):
        inner = s[1:-1].strip()
        if not inner:
            return {}
        out = {}
        for part in _yaml_split_flow(inner):
            k, v = _yaml_split_kv(part)
            if k is None:
                raise _YamlFallbackNeeded("invalid flow mapping")
            out[str(_yaml_parse_scalar(k, depth + 1))] = _yaml_parse_scalar(
                v, depth + 1)
        return out
    try:
        if s.startswith(("0x", "0X")):
            return int(s, 16)
        if re.fullmatch(r"[+-]?\d+", s):
            return int(s)
        if re.fullmatch(r"[+-]?(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?", s):
            return float(s)
    except Exception:
        pass
    return s


def _yaml_parse_basic(raw):
    """Minimal safe indentation-based YAML parser for environments without PyYAML."""
    lines = raw.splitlines()
    # Split into documents on top-level '---' / '...'
    doc_chunks = []
    cur = []
    for ln in lines:
        if ln.startswith("---") and (len(ln) == 3 or ln[3] in (" ", "\t")):
            if cur:
                doc_chunks.append(cur)
                cur = []
            continue
        if ln.startswith("...") and (len(ln) == 3 or ln[3] in (" ", "\t")):
            if cur:
                doc_chunks.append(cur)
                cur = []
            continue
        cur.append(ln)
    if cur:
        doc_chunks.append(cur)
    if len(doc_chunks) > _YAML_MAX_DOCS:
        raise _YamlFallbackNeeded("too many YAML documents")

    docs = []
    for chunk in doc_chunks:
        cleaned = []
        for ln in chunk:
            if "\t" in ln[:len(ln) - len(ln.lstrip(" \t"))]:
                raise _YamlFallbackNeeded("tab indentation")
            c = _yaml_strip_comment(ln)
            if c.strip():
                indent = len(c) - len(c.lstrip(" "))
                cleaned.append((indent, c[indent:], ln))
        if not cleaned:
            continue
        obj, _idx = _yaml_parse_block(cleaned, 0, cleaned[0][0], 0)
        if obj is not None:
            docs.append(obj)
    if not docs:
        return {}
    if len(docs) == 1:
        return docs[0]
    return {"Document %d" % (i + 1): d for i, d in enumerate(docs)}


def _yaml_read_block_scalar(lines, idx, parent_indent, style):
    collected = []
    base_indent = None
    while idx < len(lines):
        ind, _txt, raw_ln = lines[idx]
        if ind <= parent_indent:
            break
        if base_indent is None:
            base_indent = ind
        collected.append(raw_ln[min(base_indent, len(raw_ln)):])
        idx += 1
    sep = "\n" if style.startswith("|") else " "
    return sep.join(collected), idx


def _yaml_parse_block(lines, idx, expected_indent, depth):
    if depth >= _STRUCT_DEPTH_CAP:
        raise _YamlFallbackNeeded("YAML nesting too deep")
    if idx >= len(lines):
        return None, idx
    ind, txt, _raw = lines[idx]
    if ind < expected_indent:
        return None, idx

    # Sequence block
    if txt == "-" or txt.startswith("- "):
        arr = []
        while idx < len(lines):
            ind, txt, _raw = lines[idx]
            if ind < expected_indent:
                break
            if ind > expected_indent or not (txt == "-" or txt.startswith("- ")):
                break
            rest = txt[1:].strip()
            idx += 1
            if not rest:
                if idx < len(lines) and lines[idx][0] > expected_indent:
                    val, idx = _yaml_parse_block(
                        lines, idx, lines[idx][0], depth + 1)
                else:
                    val = None
                arr.append(val)
                continue
            if rest in ("|", "|-", "|+", ">", ">-", ">+"):
                val, idx = _yaml_read_block_scalar(
                    lines, idx, expected_indent, rest)
                arr.append(val)
                continue
            k, v = _yaml_split_kv(rest)
            if k is not None:
                if k == "<<" or k.startswith(("&", "*", "!")):
                    raise _YamlFallbackNeeded("merge/anchor key")
                item_indent = expected_indent + 2
                item_map = {}
                key_s = str(_yaml_parse_scalar(k))
                if not v:
                    if idx < len(lines) and lines[idx][0] > item_indent:
                        item_map[key_s], idx = _yaml_parse_block(
                            lines, idx, lines[idx][0], depth + 1)
                    else:
                        item_map[key_s] = None
                elif v in ("|", "|-", "|+", ">", ">-", ">+"):
                    item_map[key_s], idx = _yaml_read_block_scalar(
                        lines, idx, item_indent, v)
                else:
                    item_map[key_s] = _yaml_parse_scalar(v)
                if idx < len(lines) and lines[idx][0] >= item_indent:
                    extra, idx = _yaml_parse_block(
                        lines, idx, lines[idx][0], depth + 1)
                    if isinstance(extra, dict):
                        item_map.update(extra)
                arr.append(item_map)
            else:
                arr.append(_yaml_parse_scalar(rest))
        return arr, idx

    # Mapping block
    k0, _v0 = _yaml_split_kv(txt)
    if k0 is not None:
        mapping = {}
        while idx < len(lines):
            ind, txt, _raw = lines[idx]
            if ind < expected_indent:
                break
            if ind > expected_indent:
                raise _YamlFallbackNeeded("unexpected indentation")
            k, v = _yaml_split_kv(txt)
            if k is None:
                break
            if k == "<<" or k.startswith(("&", "*", "!")):
                raise _YamlFallbackNeeded("merge/anchor key")
            key_s = str(_yaml_parse_scalar(k))
            idx += 1
            if not v:
                if idx < len(lines) and lines[idx][0] > expected_indent:
                    val, idx = _yaml_parse_block(
                        lines, idx, lines[idx][0], depth + 1)
                elif (idx < len(lines) and lines[idx][0] == expected_indent
                      and (lines[idx][1] == "-" or lines[idx][1].startswith("- "))):
                    val, idx = _yaml_parse_block(
                        lines, idx, expected_indent, depth + 1)
                else:
                    val = None
                mapping[key_s] = val
            elif v in ("|", "|-", "|+", ">", ">-", ">+"):
                val, idx = _yaml_read_block_scalar(
                    lines, idx, expected_indent, v)
                mapping[key_s] = val
            else:
                mapping[key_s] = _yaml_parse_scalar(v)
        return mapping, idx

    # Single scalar document
    return _yaml_parse_scalar(txt), idx + 1


PREVIEWER_VERSION = "1.28.5"
dbg("previewer_render_text %s loaded (F31: text/markdown/EML/e-book/font; "
    "F7: vCard contact card; F44: syntax highlighting via source_path; "
    "F8: CSV table; F6: SQLite overview; F52: ICS events; "
    "F54: EML attachments; F78: Markdown/EML print; "
    "1.27.0: structured data JSON/YAML/XML/TOML; "
    "K4 markdown and read caps stay)"
    % PREVIEWER_VERSION)