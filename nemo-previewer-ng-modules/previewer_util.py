#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_util.py – Version 1.24.20

Shared helpers and constants: logging and diagnostics, step
trace, type helpers, pixbuf and byte-reading helpers.
"""

import gettext
import heapq
import math
import os
import re
import stat
import sys
import time
import xml.parsers.expat as _expat


import gi

gi.require_version('Gtk', '3.0')
gi.require_version('Gdk', '3.0')
gi.require_version('GdkPixbuf', '2.0')
gi.require_version('Pango', '1.0')

from gi.repository import Gtk, Gdk, Gio, GLib, GdkPixbuf, Pango

# → REF UT-I18N-1
# I18N: gettext catalogs (locale/) or the shipped po/ sources load at
# import; without any match the English msgid shows.
_LOCALE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "locale")
_PO_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "po")


class _PoTranslations(gettext.NullTranslations):
    # Entries of a parsed .po source; gettext() keeps the msgid when
    # the entry is missing (the same contract as fallback=True).

    def __init__(self, catalog):
        gettext.NullTranslations.__init__(self)
        self._catalog = catalog

    def gettext(self, msgid):
        return self._catalog.get(msgid, msgid)


_PO_MAX_BYTES = 512 * 1024
_PO_LANG_RE = re.compile(r"^[A-Za-z0-9_-]{1,32}$")
_PO_FMT_TOKEN_RE = re.compile(
    r"%(?:%|(?:\(([^)]+)\))?(?:"
    r"[#0\-+ ]?(\*|\d+)?(?:\.(\*|\d+))?[hlL]?([diouxXeEfFgG])|"
    r"[#0\-+]?(\*|\d+)?(?:\.(\*|\d+))?[hlL]?([crsa])))"
)
_PO_DIRECTIVE_RE = re.compile(r"^(msgctxt|msgid_plural|msgid|msgstr(?:\[\d+\])?)\s+(.*)$")


def _po_fmt_group(conv):
    if conv in ("d", "i", "u", "o", "x", "X"):
        return "int"
    if conv in ("e", "E", "f", "F", "g", "G"):
        return "float"
    if conv == "c":
        return "char"
    return "str"


def _po_fmt_specs(text):
    # Extract printf-style % format specs from text; returns
    # (specs, has_escaped_pct, has_invalid_pct).
    specs = []
    has_escaped = False
    has_invalid = False
    pos = 0
    while True:
        idx = text.find("%", pos)
        if idx == -1:
            break
        m = _PO_FMT_TOKEN_RE.match(text, idx)
        if not m:
            has_invalid = True
            pos = idx + 1
            continue
        if m.group(0) == "%%":
            has_escaped = True
            pos = m.end()
            continue
        name = m.group(1)
        if m.group(4) is not None:
            width, prec, conv = m.group(2), m.group(3), m.group(4)
        else:
            width, prec, conv = m.group(5), m.group(6), m.group(7)
        if width == "*":
            specs.append((None, "int"))
        if prec == "*":
            specs.append((None, "int"))
        specs.append((name, _po_fmt_group(conv)))
        pos = m.end()
    return specs, has_escaped, has_invalid


def _po_fmt_compatible(msgid, msgstr):
    # B5: guard against runtime TypeError/ValueError when a custom or
    # edited .po entry has mismatched or malformed % format placeholders.
    k_specs, k_esc, k_bad = _po_fmt_specs(msgid)
    if k_bad or (not k_specs and not k_esc):
        return True
    v_specs, _v_esc, v_bad = _po_fmt_specs(msgstr)
    if v_bad:
        return False
    if not k_specs:
        return not v_specs
    k_named = {}
    for k, t in k_specs:
        if k is not None:
            if k in k_named and k_named[k] != t:
                return False
            k_named[k] = t
    k_pos = [t for k, t in k_specs if k is None]
    if k_named and k_pos:
        return False
    v_named = [(k, t) for k, t in v_specs if k is not None]
    v_pos = [t for k, t in v_specs if k is None]
    if k_named:
        if v_pos:
            return False
        for k, t in v_named:
            if k not in k_named or k_named[k] != t:
                return False
        return True
    if v_named:
        return False
    return v_pos == k_pos


def _po_unesc(text):
    # Unescape standard .po escape sequences: \n, \t, \r, \" and \\.
    out = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] == "\\" and i + 1 < n:
            nxt = text[i + 1]
            if nxt == "n":
                out.append("\n")
            elif nxt == "t":
                out.append("\t")
            elif nxt == "r":
                out.append("\r")
            elif nxt == '"':
                out.append('"')
            elif nxt == "\\":
                out.append("\\")
            else:
                out.append(nxt)
            i += 2
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _po_inner(part):
    # Strip enclosing quotes of one .po string literal; returns None if malformed.
    part = part.strip()
    if len(part) >= 2 and part[0] == '"' and part[-1] == '"':
        return part[1:-1]
    return None


def _po_read(path):
    # B5: hardened .po parser – TOCTOU-free bounded read (O_NONBLOCK +
    # fstat + 512 KB cap), skips fuzzy/msgctxt/plural/malformed/untranslated
    # entries, and rejects translations with incompatible % placeholders.
    open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, open_flags)
    except OSError:
        return None
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_size > _PO_MAX_BYTES:
            return None
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            raw = fh.read(_PO_MAX_BYTES + 1)
        if len(raw) > _PO_MAX_BYTES or b"\x00" in raw:
            return None
        lines = raw.decode("utf-8-sig").splitlines()
    except Exception:
        return None
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
    entries = {}
    key = None
    val = ""
    mode = 0
    is_fuzzy = False
    has_ctx = False
    has_plural = False
    bad_entry = False

    def store():
        if key and val and not (is_fuzzy or has_ctx or has_plural or bad_entry):
            if _po_fmt_compatible(key, val):
                entries[key] = val

    def flush():
        nonlocal key, val, mode, is_fuzzy, has_ctx, has_plural, bad_entry
        if mode == 2:
            store()
        if mode != 0 or has_ctx or has_plural or bad_entry:
            key = None
            val = ""
            mode = 0
            is_fuzzy = False
            has_ctx = False
            has_plural = False
            bad_entry = False

    for line in lines:
        s = line.strip()
        if not s:
            flush()
            is_fuzzy = False
            continue
        if s[0] == "#":
            if mode == 2 or has_plural:
                flush()
            if s.startswith("#,") and re.search(r"\bfuzzy\b", s[2:]):
                is_fuzzy = True
            continue
        m = _PO_DIRECTIVE_RE.match(s)
        if m:
            kw, rest = m.group(1), m.group(2)
            if kw == "msgctxt":
                flush()
                has_ctx = True
                mode = 3
            elif kw == "msgid":
                if mode in (1, 2) or has_plural:
                    flush()
                inner = _po_inner(rest)
                if inner is None:
                    bad_entry = True
                    key = None
                else:
                    key = _po_unesc(inner)
                val = ""
                mode = 1
            elif kw == "msgid_plural":
                has_plural = True
                mode = 3
            elif kw == "msgstr":
                inner = _po_inner(rest)
                if inner is None:
                    bad_entry = True
                    val = ""
                else:
                    val = _po_unesc(inner)
                mode = 2
            else:
                # msgstr[N] plural form – skip for singular gettext() table
                has_plural = True
                mode = 3
        elif s[0] == '"':
            inner = _po_inner(s)
            if inner is None:
                bad_entry = True
                continue
            part = _po_unesc(inner)
            if mode == 1 and key is not None:
                key += part
            elif mode == 2:
                val += part
    flush()
    return entries


def _po_translation():
    # Same resolution order as gettext: the system language names are
    # matched against the po/ sources shipped next to the modules.
    try:
        names = GLib.get_language_names()
    except Exception:
        return None
    for name in names:
        if not isinstance(name, str):
            continue
        code = name.split(".")[0].split("@")[0].strip()
        if not code or code == "C" or not _PO_LANG_RE.match(code):
            continue
        path = os.path.join(_PO_DIR, code + ".po")
        if os.path.isfile(path):
            entries = _po_read(path)
            if entries:
                return _PoTranslations(entries)
    return None


try:
    _TRANSLATION = gettext.translation("nemo-previewer-ng",
                                       localedir=_LOCALE_DIR)
except OSError:
    # No compiled catalog: the shipped .po source of the system
    # language loads directly – nobody compiles at the deploy side.
    _TRANSLATION = _po_translation()
if _TRANSLATION is None:
    _TRANSLATION = gettext.translation("nemo-previewer-ng",
                                       localedir=_LOCALE_DIR,
                                       fallback=True)
_ = _TRANSLATION.gettext

# ------------------------------ Configuration ------------------------------
# F12: default start width, configurable in the settings window and
# the keyfile; a dragged width becomes the new start width.
PANEL_WIDTH = 350                  # panel start width in pixels
PANEL_MIN_WIDTH = 260              # smallest allowed width while dragging
DEFAULT_AUX_WIDTH = 550            # secondary column default width (px)
DEFAULT_PREVIEW_MAX_WIDTH = 700    # preview column default max width (px; 0 = unlimited)
POLL_MS = 500              # selection polling timer (safety net)
MAX_TEXT_BYTES = 256 * 1024
MAX_TEXT_LINES = 2000
# P2: per-line display cap and GtkSourceView highlighting thresholds –
# generous enough for real HTML/source files with inline styles or SVGs
# while still protecting against 256 KB minified single-line bundles.
MAX_TEXT_LINE_CHARS = 16384
SYNTAX_MAX_CHARS = MAX_TEXT_BYTES
SYNTAX_MAX_LINE_CHARS = 16384
MAX_IMAGE_HEIGHT = 1600
# P1: directory and file-size scanning limits (prevent UI freezes on
# huge folders or slow network mounts).
FOLDER_SCAN_ENTRY_CAP = 5000
FOLDER_SCAN_TIME_BUDGET = 0.25
FOLDER_ROW_CAP = 300
FOLDER_STAT_TIME_BUDGET = 0.15
TOGGLE_ACCEL_KEY = Gdk.KEY_p
TOGGLE_ACCEL_MODS = Gdk.ModifierType.CONTROL_MASK | Gdk.ModifierType.MOD1_MASK
# F65: debug log file – the settings toggle or NEMO_PREVIEWER_NG_DEBUG=1
# enables it; XDG_STATE_HOME is the standard place for user logs.
DEBUG_LOG_CAP = 512 * 1024
DEBUG_LOG_MAX_AGE = 7 * 86400  # F65b: retention, logs vanish after a week
_XDG_STATE_HOME = os.environ.get("XDG_STATE_HOME", "").strip()
LOG_DIR = os.path.join(
    _XDG_STATE_HOME if (_XDG_STATE_HOME and os.path.isabs(_XDG_STATE_HOME))
    else os.path.expanduser("~/.local/state"),
    "nemo-previewer-ng")
LOG_FILE = os.path.join(LOG_DIR, "previewer.log")
_CONF_INT_RE = re.compile(r"^[+-]?\d{1,30}$")

# B4: canonical bounds and sanitizers for persisted configuration –
# shared by _config_load, _config_save, and the settings UI widgets.
CONF_INT_BOUNDS = {
    "text_line_spacing": (0, 12),
    "text_font_size": (0, 28),
    "meta_font_size": (0, 28),
    "doc_max_pages": (1, 999),
    "print_margin_mm": (3, 50),
    "aux_width": (320, 2000),
    "preview_max_width": (0, 8000),
    "panel_width": (PANEL_MIN_WIDTH, 2400),
}
CONF_ENUMS = {
    "markdown_engine": ("markdown-it", "legacy"),
    "doc_invert": ("auto", "always", "never"),
}
CONF_FONT_SAMPLE_MAX_LEN = 200
CONF_ARCHIVE_DIR_MAX_LEN = 4096


def clamp_config_int(key, value, default):
    # Strictly parse and clamp a numeric config setting to its
    # canonical [lo, hi] range; rejects bools, NaN/Inf, and garbage.
    lo, hi = CONF_INT_BOUNDS[key]
    fallback = max(lo, min(hi, int(default)))
    if isinstance(value, bool):
        return fallback
    if isinstance(value, int):
        num = value
    elif isinstance(value, float):
        if not math.isfinite(value):
            return fallback
        num = int(round(value))
    elif isinstance(value, str):
        s = value.strip()
        if not _CONF_INT_RE.match(s):
            return fallback
        num = int(s, 10)
    else:
        return fallback
    return max(lo, min(hi, num))


def parse_config_bool(value, default):
    # Strictly parse a boolean config setting; unknown values keep default.
    if isinstance(value, bool):
        return value
    if isinstance(value, int) and value in (0, 1):
        return bool(value)
    if isinstance(value, str):
        s = value.strip().lower()
        if s in ("true", "1", "yes", "on"):
            return True
        if s in ("false", "0", "no", "off"):
            return False
    return bool(default)


def sanitize_config_enum(key, value, default):
    allowed = CONF_ENUMS[key]
    if isinstance(value, str):
        s = value.strip().lower()
        if s in allowed:
            return s
    return default if default in allowed else allowed[0]


def sanitize_font_sample_text(value, default):
    # Strip NUL/control characters, flatten line breaks, and cap length
    # so malformed config entries cannot stall Cairo waterfall rendering.
    if not isinstance(value, str):
        return default
    cleaned = []
    for ch in value:
        code = ord(ch)
        if ch in ("\r", "\n", "\t"):
            cleaned.append(" ")
        elif code < 0x20 or code == 0x7f or 0x80 <= code <= 0x9f:
            continue
        else:
            cleaned.append(ch)
    out = "".join(cleaned).strip()
    if len(out) > CONF_FONT_SAMPLE_MAX_LEN:
        out = out[:CONF_FONT_SAMPLE_MAX_LEN].strip()
    return out if out else default


def sanitize_archive_dir(value):
    # Accept only bounded absolute directory paths without control chars.
    if not isinstance(value, str):
        return ""
    s = value.strip()
    if not s or len(s) > CONF_ARCHIVE_DIR_MAX_LEN:
        return ""
    for ch in s:
        code = ord(ch)
        if code < 0x20 or code == 0x7f or 0x80 <= code <= 0x9f:
            return ""
    expanded = os.path.expanduser(s)
    if not os.path.isabs(expanded):
        return ""
    return os.path.normpath(expanded)


# ------------------------------- Helpers -----------------------------------

# F65: debug logging state – the env var NEMO_PREVIEWER_NG_DEBUG=1
# wins over the settings toggle (power-user one-shot, no traces).
DEBUG_ENV = os.environ.get(
    "NEMO_PREVIEWER_NG_DEBUG", "").strip().lower() not in ("", "0", "false")
DEBUG_LOG = DEBUG_ENV
_log_rotated = False


# → REF UT-LOG-1
def set_debug_log(on):
    # Deploy feedback: live switch – OFF takes effect during the
    # session; the env var alone still wins.
    global DEBUG_LOG
    DEBUG_LOG = DEBUG_ENV or bool(on)


def _debug_log_file(msg):
    # F65: timestamped append; rotates ONCE per session at the first
    # write (cap 512 KB, keeps exactly ONE .old backup). Symlink-safe
    # and private (0o700 dir, 0o600 log file).
    global _log_rotated
    open_flags = (os.O_WRONLY | os.O_CREAT | os.O_APPEND
                  | getattr(os, "O_NOFOLLOW", 0))
    try:
        if not _log_rotated:
            os.makedirs(LOG_DIR, mode=0o700, exist_ok=True)
            try:
                st = os.lstat(LOG_FILE)
                if stat.S_ISREG(st.st_mode) and st.st_size > DEBUG_LOG_CAP:
                    os.replace(LOG_FILE, LOG_FILE + ".old")
            except OSError:
                pass
            fd = os.open(LOG_FILE, open_flags, 0o600)
            with os.fdopen(fd, "a", encoding="utf-8") as fh:
                fh.write("%s [previewer] --- session start, version %s"
                         " ---\n"
                         % (time.strftime("%Y-%m-%d %H:%M:%S"),
                            PREVIEWER_VERSION))
            _log_rotated = True
        fd = os.open(LOG_FILE, open_flags, 0o600)
        with os.fdopen(fd, "a", encoding="utf-8") as fh:
            fh.write("%s [previewer] %s\n"
                     % (time.strftime("%Y-%m-%d %H:%M:%S"), msg))
    except Exception as e:
        print("[previewer] debug log file: suppressed: %s" % e)


def debug_log_active():
    # F65: live state for the red recording dot in the header.
    return DEBUG_LOG


def debug_log_cleanup():
    # F65b: delete stale debug logs (mtime older than 7 days) –
    # runs at every panel start, even with logging off.
    try:
        cutoff = time.time() - DEBUG_LOG_MAX_AGE
        for path in (LOG_FILE, LOG_FILE + ".old"):
            try:
                st = os.lstat(path)
            except OSError:
                continue
            if stat.S_ISREG(st.st_mode) and st.st_mtime < cutoff:
                os.unlink(path)
    except Exception as e:
        print("[previewer] debug log cleanup: suppressed: %s" % e)


# → REF UT-DOC-1
def dbg(msg):
    # Deploy feedback: debug output is fully GATED – with the
    # toggle and the env var off, dbg writes NOTHING at all.
    if not DEBUG_LOG:
        return
    _debug_log_file(msg)
    print("[previewer] %s" % msg)


# Verbose diagnostics (dumps, signals) stay silent in daily use; set
# True to investigate a new Nemo version or a new system.
VERBOSE_DIAG = False


# → REF UT-DOC-2
def diag(msg):
    if VERBOSE_DIAG:
        dbg(msg)


# F45: step trace for all functions via one central sys.settrace
# hook; level via NEMO_PREVIEWER_NG_TRACE (1/call, line). → REF UT-TRACE-1
# → REF UT-DOC-3
def install_step_trace():
    level = os.environ.get("NEMO_PREVIEWER_NG_TRACE", "").strip().lower()
    if level not in ("1", "call", "calls", "line", "lines"):
        return False
    want_lines = level.startswith("line")

    def _fmt(val):
        try:
            s = repr(val)
        except Exception:
            s = "<no repr>"
        return s if len(s) <= 60 else s[:57] + "…"

    def _tracer(frame, event, arg):
        try:
            base = os.path.basename(frame.f_code.co_filename)
            if not base.startswith("previewer_"):
                return None
            name = frame.f_code.co_name
            if name in ("dbg", "diag"):
                return None
            mod = base[:-3]
            if event == "call":
                keys = frame.f_code.co_varnames[:frame.f_code.co_argcount]
                args = ", ".join(_fmt(frame.f_locals.get(k)) for k in keys)
                dbg("TRACE→ %s:%s(%s)" % (mod, name, args))
            elif event == "return":
                dbg("TRACE← %s:%s = %s" % (mod, name, _fmt(arg)))
            elif event == "exception":
                dbg("TRACE! %s:%s raised %s: %s"
                    % (mod, name, arg[0].__name__, _fmt(arg[1])))
            elif event == "line" and want_lines:
                dbg("TRACE· %s:%s L%d" % (mod, name, frame.f_lineno))
            return _tracer
        except Exception:
            return None

    sys.settrace(_tracer)
    dbg("Step trace ON (level: %s)"
        % ("line" if want_lines else "call"))
    return True


# → REF UT-DOC-4
def pick_icon(names, fallback):
    try:
        theme = Gtk.IconTheme.get_default()
        for name in names:
            if theme.has_icon(name):
                return name
        # Deploy feedback (Mint-Y): the fallback may be absent
        # from the active theme – never hand out an unchecked name.
        if theme.has_icon(fallback):
            return fallback
        dbg("util/pick_icon: %s missing too, image-missing" % fallback)
        return "image-missing"
    except Exception as e:
        dbg("util/pick_icon: suppressed: %s" % e)
    return fallback


# → REF UT-DOC-5
def walk(widget):
    yield widget
    if isinstance(widget, Gtk.Container):
        try:
            children = widget.get_children()
        except Exception:
            children = []
        for child in children:
            yield from walk(child)


def type_name(w):
    try:
        return w.__gtype__.name
    except Exception:
        return ""


def human_size(num):
    try:
        return GLib.format_size(num)
    except Exception:
        return "%d B" % num


def format_seconds(sec):
    sec = int(sec)
    return "%d:%02d" % (sec // 60, sec % 60)


# P2: genuinely ambiguous filename globs (e.g. .ts = MPEG-TS vs
# TypeScript, .ogg = audio vs video container) – these still perform
# a 512-byte non-blocking header sniff instead of trusting the glob alone.
_AMBIGUOUS_GLOB_MIMES = frozenset((
    "video/mp2t",
    "application/ogg",
))


def _sniff_mime_head(path, basename, guessed):
    # Non-blocking 512-byte regular-file read fed directly to
    # Gio.content_type_guess() – avoids Gio.File/GFileInfo allocations
    # and blocking 4 KB magic reads on slow filesystems.
    fd = -1
    try:
        open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
        fd = os.open(path, open_flags)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return guessed
        head = os.read(fd, 512)
        if head:
            sniffed, _u = Gio.content_type_guess(basename, head)
            if isinstance(sniffed, str) and sniffed:
                return sniffed
    except Exception:
        pass
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
    return guessed


# → REF UT-DOC-6
def query_file_info(path):
    # P1/P2: single os.stat() + in-memory filename glob fast-path.
    # Directories and special files (FIFOs, sockets, devices) never
    # touch disk content; regular files with a known filename glob
    # return immediately without opening the file (even when GIO flags
    # uncertain=True due to data=None). Only extensionless, unknown,
    # or genuinely ambiguous (.ts/.ogg) files sniff a 512-byte head.
    mime, size, mtime = "unknown", -1, -1
    try:
        st = os.stat(path)
        size = st.st_size
        mtime = int(st.st_mtime)
        mode = st.st_mode
        if stat.S_ISDIR(mode):
            return "inode/directory", size, mtime
        if not stat.S_ISREG(mode):
            if stat.S_ISFIFO(mode):
                return "inode/fifo", size, mtime
            if stat.S_ISSOCK(mode):
                return "inode/socket", size, mtime
            if stat.S_ISCHR(mode):
                return "inode/chardevice", size, mtime
            if stat.S_ISBLK(mode):
                return "inode/blockdevice", size, mtime
            return "application/octet-stream", size, mtime
        basename = os.path.basename(path)
        try:
            guessed, uncertain = Gio.content_type_guess(basename, None)
        except Exception:
            guessed, uncertain = None, True
        has_guess = (isinstance(guessed, str) and bool(guessed)
                     and guessed != "application/octet-stream")
        if has_guess and (not uncertain
                          or guessed not in _AMBIGUOUS_GLOB_MIMES):
            return guessed, size, mtime
        if size == 0:
            if has_guess:
                return guessed, size, mtime
            return "application/x-zerosize", size, mtime
        sniffed = _sniff_mime_head(path, basename, guessed)
        if isinstance(sniffed, str) and sniffed:
            return sniffed, size, mtime
        f = Gio.File.new_for_path(path)
        info = f.query_info(
            "standard::fast-content-type",
            Gio.FileQueryInfoFlags.NONE, None)
        fast_mime = None
        get_attr = getattr(info, "get_attribute_string", None)
        if callable(get_attr):
            fast_mime = get_attr("standard::fast-content-type")
        mime = fast_mime or info.get_content_type() or guessed or mime
    except Exception as e:
        dbg("util/query_file_info: suppressed: %s" % e)
    return mime, size, mtime


def scan_folder_bounded(path, show_hidden=True,
                        max_entries=FOLDER_SCAN_ENTRY_CAP,
                        time_budget=FOLDER_SCAN_TIME_BUDGET,
                        row_cap=FOLDER_ROW_CAP,
                        stat_budget=FOLDER_STAT_TIME_BUDGET):
    # P1: bounded directory scan and row sizing – enforces both an
    # entry cap and a wall-clock time budget so huge folders or slow
    # network mounts never block the GTK main thread.
    dirs = []
    files = []
    total = 0
    hidden = 0
    truncated = False
    max_entries = max(0, int(max_entries))
    row_cap = max(0, int(row_cap))
    scan_deadline = time.monotonic() + max(0.001, float(time_budget))
    with os.scandir(path) as it:
        for entry in it:
            if total >= max_entries:
                truncated = True
                break
            if (total & 15) == 15 and time.monotonic() >= scan_deadline:
                truncated = True
                break
            name = entry.name
            total += 1
            is_hidden = name.startswith(".")
            if is_hidden:
                hidden += 1
                if not show_hidden:
                    continue
            try:
                is_dir = entry.is_dir(follow_symlinks=False)
                if not is_dir and entry.is_symlink():
                    is_dir = entry.is_dir(follow_symlinks=True)
            except OSError:
                is_dir = False
            key = name.lower()
            if is_dir:
                dirs.append((key, name, entry))
            else:
                files.append((key, name, entry))
    visible_total = len(dirs) + len(files)
    if row_cap <= 0 or visible_total == 0:
        return [], total, hidden, visible_total, truncated
    # Pick only the top row_cap entries (folders before files, case-
    # insensitive alphabetical) instead of sorting thousands of hidden
    # tail rows.
    if len(dirs) <= row_cap:
        shown_dirs = sorted(dirs, key=lambda x: (x[0], x[1]))
    else:
        shown_dirs = heapq.nsmallest(row_cap, dirs, key=lambda x: (x[0], x[1]))
    rem_slots = max(0, row_cap - len(shown_dirs))
    if rem_slots == 0:
        shown_files = []
    elif len(files) <= rem_slots:
        shown_files = sorted(files, key=lambda x: (x[0], x[1]))
    else:
        shown_files = heapq.nsmallest(
            rem_slots, files, key=lambda x: (x[0], x[1]))

    rows = [(name, True, None) for _k, name, _ent in shown_dirs]
    stat_deadline = time.monotonic() + max(0.001, float(stat_budget))
    stat_expired = False
    for _k, name, entry in shown_files:
        fsize = None
        if not stat_expired:
            if time.monotonic() >= stat_deadline:
                stat_expired = True
            else:
                try:
                    if entry.is_symlink():
                        st = entry.stat(follow_symlinks=True)
                    else:
                        st = entry.stat(follow_symlinks=False)
                    if stat.S_ISREG(st.st_mode):
                        fsize = st.st_size
                except OSError:
                    fsize = None
        rows.append((name, False, fsize))
    return rows, total, hidden, visible_total, truncated


def read_text_bounded(path, max_bytes=MAX_TEXT_BYTES,
                      max_lines=MAX_TEXT_LINES, max_line_chars=0):
    # P2: TOCTOU-free non-blocking regular-file read with exact byte
    # truncation detection, bounded split(maxsplit=max_lines) and
    # optional per-line length cap against minified single-line stalls.
    max_bytes = max(1, int(max_bytes))
    max_lines = max(1, int(max_lines))
    max_line_chars = max(0, int(max_line_chars))
    open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, open_flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise OSError("not a regular file")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            data = fh.read(max_bytes + 1)
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
    truncated = len(data) > max_bytes
    if truncated:
        data = data[:max_bytes]
    text = data.decode("utf-8", "replace")
    if "\x00" in text:
        text = text.replace("\x00", "\ufffd")
    parts = text.split("\n", max_lines)
    if len(parts) > max_lines:
        tail = parts[max_lines]
        parts = parts[:max_lines]
        if tail != "":
            truncated = True
    if max_line_chars > 0 and len(text) > max_line_chars:
        trimmed = False
        cut = max(1, max_line_chars - 2)
        for i, line in enumerate(parts):
            if len(line) > max_line_chars:
                parts[i] = line[:cut] + " \u2026"
                trimmed = True
        if trimmed:
            truncated = True
            return "\n".join(parts), truncated
    if len(parts) == 1 and not truncated:
        return text, False
    return "\n".join(parts), truncated


# --- Shared base helpers (F31: formerly in previewer_panel.py) ---

# → REF UT-DOC-7
def _pixbuf_from_bytes(data, max_w=4096, max_h=4096, orig=None):
    loader = GdkPixbuf.PixbufLoader()

    def _on_size(loader, w, h):
        if orig is not None:
            try:
                orig["w"], orig["h"] = w, h
            except Exception as e:
                dbg("util/_on_size: suppressed: %s" % e)
        if w > max_w or h > max_h:
            f = min(max_w / max(w, 1), max_h / max(h, 1))
            try:
                loader.set_size(max(1, int(w * f)),
                                max(1, int(h * f)))
            except Exception as e:
                dbg("util/_on_size: suppressed: %s" % e)

    loader.connect("size-prepared", _on_size)
    loader.write(data)
    loader.close()
    return loader.get_pixbuf()


# → REF UT-DOC-8
def _zf_read_capped(zf, name, cap):
    with zf.open(name) as zh:
        return zh.read(cap)


class _XmlDtdFound(Exception):
    pass


class _XmlPrologDone(Exception):
    pass


# → REF UT-DOC-9
def _xml_dtd_rejected(data, source):
    # S6: scan the XML prolog with Expat (same C parser as ElementTree)
    # instead of a 64 KB UTF-8 substring check – catches UTF-16/Latin-1
    # encodings, comments/PIs longer than 64 KB, parameter entities and
    # external DTDs, and stops as soon as the root element opens.
    if not data:
        return False
    if isinstance(data, str):
        buf = data.encode("utf-8", "replace")
        encoding = "utf-8"
    elif isinstance(data, (bytes, bytearray, memoryview)):
        buf = memoryview(data)
        encoding = None
    else:
        return True
    parser = _expat.ParserCreate(encoding, "}")
    try:
        parser.SetParamEntityParsing(
            _expat.XML_PARAM_ENTITY_PARSING_NEVER)
    except Exception:
        pass
    try:
        parser.UseForeignDTD(False)
    except Exception:
        pass

    def _reject(*_a):
        raise _XmlDtdFound()

    def _done(*_a):
        raise _XmlPrologDone()

    parser.StartDoctypeDeclHandler = _reject
    parser.EntityDeclHandler = _reject
    parser.UnparsedEntityDeclHandler = _reject
    parser.NotationDeclHandler = _reject
    parser.ExternalEntityRefHandler = _reject
    parser.AttlistDeclHandler = _reject
    parser.ElementDeclHandler = _reject
    parser.StartElementHandler = _done

    chunk = 65536
    total = len(buf)
    pos = 0
    try:
        while pos < total:
            end = min(pos + chunk, total)
            parser.Parse(buf[pos:end], end >= total)
            pos = end
    except _XmlDtdFound:
        dbg("util/_xml_dtd_rejected: %s: DTD rejected (R10/S6)" % source)
        return True
    except _XmlPrologDone:
        return False
    except _expat.ExpatError:
        # Malformed XML will fail in ElementTree.fromstring() with the
        # exact same Expat parser – no DTD/entity can be expanded.
        return False
    return False

# ------------------------------ Widget helpers ------------------------------

# --- F69: font sizes for text previews and info tables (CSS) ---


# → REF UT-DOC-16
TEXT_SIZE_CSS_CLASS = "pvw-text-size"
META_SIZE_CSS_CLASS = "pvw-meta-size"
_SIZE_CSS_PROVIDER = None
# B12: the last text px handed to apply_font_size_css – the CSS
# class rule LOSES against override_font, so explicit fonts need
# the configured size merged into their own description.
_TEXT_SIZE_PX = 0


def apply_font_size_css(text_px, meta_px):
    # F69: one provider on the default screen (K11 pattern); a rule
    # exists only while the size is > 0 – 0 means the theme font.
    global _SIZE_CSS_PROVIDER, _TEXT_SIZE_PX
    try:
        if _SIZE_CSS_PROVIDER is None:
            _SIZE_CSS_PROVIDER = Gtk.CssProvider()
            Gtk.StyleContext.add_provider_for_screen(
                Gdk.Screen.get_default(), _SIZE_CSS_PROVIDER,
                Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        # B4/B12: strictly clamp font sizes before injecting CSS or Pango.
        t_px = clamp_config_int("text_font_size", text_px, 0)
        m_px = clamp_config_int("meta_font_size", meta_px, 0)
        _TEXT_SIZE_PX = t_px
        rules = []
        if t_px:
            rules.append(".%s { font-size: %dpx; }"
                         % (TEXT_SIZE_CSS_CLASS, t_px))
        if m_px:
            rules.append(".%s { font-size: %dpx; }"
                         % (META_SIZE_CSS_CLASS, m_px))
        _SIZE_CSS_PROVIDER.load_from_data(
            "\n".join(rules).encode("utf-8"), -1)
    except Exception as e:
        dbg("util/apply_font_size_css: suppressed: %s" % e)


# → REF UT-DOC-16
def effective_text_font(font):
    # B12: override_font beats the CSS class rule – explicit fonts
    # (plain text, source code, e-mail body, office text fallback)
    # carry the configured size themselves now; 0 keeps the
    # description untouched (theme font / the font's own size).
    if font is None:
        return None
    try:
        fd = Pango.FontDescription(font)
        if _TEXT_SIZE_PX:
            fd.set_absolute_size(_TEXT_SIZE_PX * Pango.SCALE)
        return fd
    except Exception as e:
        dbg("util/effective_text_font: suppressed: %s" % e)
        return None


# → REF UT-DOC-16
def system_font_size_px():
    # F69: the theme font size in px – measured from a fresh
    # TextView, so the size spins start at the system value.
    try:
        desc = Gtk.TextView().get_style_context().get_font(
            Gtk.StateFlags.NORMAL)
        size = desc.get_size()
        if desc.get_size_is_absolute():
            px = int(round(float(size) / Pango.SCALE))
        else:
            px = int(round(size * 96.0 / 72.0 / Pango.SCALE))
        if 0 < px <= 28:
            return px
    except Exception as e:
        dbg("util/system_font_size_px: suppressed: %s" % e)
    return 0


# → REF UT-DOC-10
def pack_hint(box, text):
    lbl = Gtk.Label(label=text)
    lbl.set_line_wrap(True)
    lbl.get_style_context().add_class("dim-label")
    lbl.set_halign(Gtk.Align.START)
    box.pack_start(lbl, False, False, 0)


# → REF UT-DOC-11
def pack_meta_grid(rows, container, wrap=False, bold_keys=False,
                   italic_values=False, title_width=None, size_group=None):
    grid = Gtk.Grid()
    # F69: class carries the configurable info table font size.
    grid.get_style_context().add_class(META_SIZE_CSS_CLASS)
    grid.set_row_spacing(2)
    grid.set_column_spacing(10)
    for i, (k, v) in enumerate(rows):
        # F35: labels end with a colon.
        if not k.endswith(":"):
            k += ":"
        kl = Gtk.Label()
        if bold_keys:
            # F54: bold labels instead of dim (EML header, user
            # request); markup needs escaped text.
            kl.set_markup("<b>%s</b>" % GLib.markup_escape_text(k))
        else:
            kl.set_label(k)
            kl.get_style_context().add_class("dim-label")
        kl.set_halign(Gtk.Align.END)
        if title_width:
            # F52: fixed title column (ICS event table); ellipsize
            # plus tooltip keeps the width at the requested pixels.
            kl.set_size_request(title_width, -1)
            kl.set_ellipsize(Pango.EllipsizeMode.END)
            kl.set_tooltip_text(k)
            if size_group is not None:
                # One group per ICS: every card gets the SAME title
                # width – a missing row never shifts the layout.
                size_group.add_widget(kl)
        vl = Gtk.Label()
        if italic_values:
            # F54: italic values (EML header, user request).
            vl.set_markup("<i>%s</i>" % GLib.markup_escape_text(v))
        else:
            vl.set_label(v)
        vl.set_halign(Gtk.Align.START)
        if wrap:
            vl.set_line_wrap(True)
            vl.set_ellipsize(Pango.EllipsizeMode.NONE)
        else:
            vl.set_ellipsize(Pango.EllipsizeMode.END)
        vl.set_hexpand(True)
        vl.set_tooltip_text(v)
        grid.attach(kl, 0, i, 1, 1)
        grid.attach(vl, 1, i, 1, 1)
    # F38: the caller decides the target – image tables belong in
    # the 40% info area of the image split.
    container.pack_start(grid, False, False, 0)


# → REF UT-DOC-12
def cover_round_path(cr, x, y, w, h, r):
    r = min(r, w / 2.0, h / 2.0)
    cr.new_sub_path()
    cr.arc(x + w - r, y + r, r, -0.5 * math.pi, 0.0)
    cr.arc(x + w - r, y + h - r, r, 0.0, 0.5 * math.pi)
    cr.arc(x + r, y + h - r, r, 0.5 * math.pi, math.pi)
    cr.arc(x + r, y + r, r, math.pi, 1.5 * math.pi)
    cr.close_path()


# → REF UT-DOC-13
def build_scaled_image(src, max_h, upscale=False, keep_height=False,
                       max_upscale=1.0, frac_h=None):
    img = Gtk.Image()
    # Horizontally centered: small previews (cover, office
    # thumbnail) do not stick to the left edge.
    img.set_halign(Gtk.Align.CENTER)
    img.set_valign(Gtk.Align.START)
    scroll = Gtk.ScrolledWindow()
    # AUTOMATIC in both directions: stops the child minimum
    # width from propagating – the pane stays freely draggable.
    scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
    scroll.add(img)
    item = {"img": img, "scroll": scroll, "src": src, "maxh": max_h,
            "upscale": upscale, "maxup": max_upscale,
            "keeph": keep_height, "frac": frac_h, "lastw": 0}
    return img, scroll, item


# → REF UT-DOC-14
def build_text_view(view, text, font, markup, spacing=0):
    view.set_editable(False)
    view.set_cursor_visible(False)
    view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
    # F69: class carries the configurable text preview font size.
    view.get_style_context().add_class(TEXT_SIZE_CSS_CLASS)
    if font is not None:
        # B12: the size must ride IN the description – the CSS
        # class alone loses against override_font.
        view.override_font(effective_text_font(font))
    # Padding so the text does not stick to the border
    view.set_left_margin(10)
    view.set_right_margin(10)
    view.set_top_margin(8)
    view.set_bottom_margin(8)
    buf = view.get_buffer()
    # P2: read-only previews need no undo stack or bracket-matching
    # scans on GtkSource.Buffer.
    set_undo = getattr(buf, "set_max_undo_levels", None)
    if callable(set_undo):
        try:
            set_undo(0)
        except Exception:
            pass
    set_brackets = getattr(buf, "set_highlight_matching_brackets", None)
    if callable(set_brackets):
        try:
            set_brackets(False)
        except Exception:
            pass
    if markup is not None:
        buf.insert_markup(buf.get_end_iter(), markup, -1)
    else:
        buf.set_text(text)
    # F25: extra line spacing – ONE TextTag over the whole buffer,
    # reapplied on every rebuild; the clipboard stays untouched.
    if spacing:
        tag = buf.create_tag("previewer-line-spacing",
                             pixels_above_lines=int(spacing))
        buf.apply_tag(tag, buf.get_start_iter(), buf.get_end_iter())
    scroll = Gtk.ScrolledWindow()
    scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
    scroll.set_shadow_type(Gtk.ShadowType.IN)
    scroll.add(view)
    return scroll

# → REF UT-DOC-15
def center_window(win, width):
    try:
        mon = Gdk.Display.get_default().get_primary_monitor()
        if mon is None:
            mon = Gdk.Display.get_default().get_monitor(0)
        rect = mon.get_geometry()
        height = int(rect.height * 0.6)
        dbg("util/center_window: monitor %dx%d -> window %dx%d"
            % (rect.width, rect.height, width, height))
        win.set_default_size(width, height)
        win.set_position(Gtk.WindowPosition.CENTER)

        def _force_size(_win=None):
            try:
                in_dest = getattr(win, "in_destruction", None)
                if callable(in_dest) and in_dest():
                    return False
                win.resize(width, height)
            except Exception as e:
                dbg("util/center_window/_force_size: suppressed: %s" % e)
            return False
        GLib.idle_add(_force_size)
    except Exception as e:
        dbg("util/center_window: suppressed: %s" % e)

# Version: checked at load time by the entry point (previewer.py).
PREVIEWER_VERSION = "1.24.20"
dbg("previewer_util %s loaded" % PREVIEWER_VERSION)