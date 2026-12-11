#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_render_docs.py – Version 1.28.2

Document renderers: PDF as scrollable pages, office documents
via LibreOffice background conversion with caching.
"""

import os
import sys
import hashlib
import shutil
import signal
import stat
import subprocess
import time
import urllib.parse
import zipfile
import re
import tempfile
import xml.etree.ElementTree as ElementTree

import gi

gi.require_version('Gtk', '3.0')
gi.require_version('Gdk', '3.0')
gi.require_version('GdkPixbuf', '2.0')

from gi.repository import Gtk, Gdk, GdkPixbuf, GLib

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from previewer_util import (
    _,
    dbg, debug_log_active,
    MAX_IMAGE_HEIGHT,
    _zf_read_capped, _pixbuf_from_bytes,
    _xml_dtd_rejected,
    pack_hint,
    pick_icon,
)

# --- Optional modules (missing ones just reduce the previews) ---

# Poppler + pycairo for the PDF preview (pages as pixbufs).
HAVE_POPPLER = False
try:
    import cairo  # pycairo
    gi.require_version('Poppler', '0.18')
    from gi.repository import Poppler
    HAVE_POPPLER = True
except Exception as e:
    dbg("docs/module-level: suppressed: %s" % e)

# LibreOffice for the sharp office preview (background conversion
# to PDF); without it, the embedded thumbnail remains.
SOFFICE = None
try:
    SOFFICE = shutil.which("soffice")
except Exception:
    SOFFICE = None

# LibreOffice conversion cache: ~/.cache/previewer/<hash>.pdf
# → REF DOC-DOC-1
_OFFICE_CACHE_DIR_PAIR = (None, None)


def office_cache_dir():
    global _OFFICE_CACHE_DIR_PAIR
    base = GLib.get_user_cache_dir()
    if _OFFICE_CACHE_DIR_PAIR[0] == base and _OFFICE_CACHE_DIR_PAIR[1]:
        return _OFFICE_CACHE_DIR_PAIR[1]
    d = os.path.join(base, "previewer")
    try:
        os.makedirs(d, exist_ok=True)
        _OFFICE_CACHE_DIR_PAIR = (base, d)
    except Exception as e:
        dbg("docs/office_cache_dir: suppressed: %s" % e)
    return d


# → REF DOC-DOC-2
def office_cache_path(path):
    key = hashlib.sha1(
        os.path.abspath(path).encode("utf-8", "replace")).hexdigest()
    return os.path.join(office_cache_dir(), key + ".pdf")


def _office_cache_store(src_pdf, dst_pdf):
    # P4: publish converted PDF atomically into the cache directory so a
    # second Nemo window can never open a partially copied EXDEV file.
    cache_dir = os.path.dirname(dst_pdf) or office_cache_dir()
    fd, tmp_dst = tempfile.mkstemp(
        prefix=".tmp-", suffix=".pdf", dir=cache_dir)
    try:
        with os.fdopen(fd, "wb") as out_fh, open(src_pdf, "rb") as in_fh:
            shutil.copyfileobj(in_fh, out_fh, 256 * 1024)
        os.replace(tmp_dst, dst_pdf)
    except Exception:
        try:
            os.unlink(tmp_dst)
        except OSError:
            pass
        raise
    try:
        os.unlink(src_pdf)
    except OSError:
        pass


# F70/P1: total size cap and bounded scan limits of the conversion cache.
_OFFICE_CACHE_MAX = 256 * 1024 * 1024
_OFFICE_CACHE_SCAN_CAP = 5000
_OFFICE_CACHE_SCAN_BUDGET = 0.25


def office_cache_evict():
    # F70/P1: keep the conversion cache bounded – single scandir pass
    # with entry/time caps and symlink-safe lstat; oldest files go first.
    try:
        entries = []
        total = 0
        scanned = 0
        deadline = time.monotonic() + _OFFICE_CACHE_SCAN_BUDGET
        with os.scandir(office_cache_dir()) as it:
            for entry in it:
                if scanned >= _OFFICE_CACHE_SCAN_CAP:
                    break
                if (scanned & 15) == 15 and time.monotonic() >= deadline:
                    break
                scanned += 1
                try:
                    st = entry.stat(follow_symlinks=False)
                except OSError:
                    continue
                if stat.S_ISREG(st.st_mode):
                    entries.append((st.st_mtime, st.st_size, entry.path))
                    total += st.st_size
        if total <= _OFFICE_CACHE_MAX:
            return
        entries.sort()
        for _mtime, size, fp in entries:
            if total <= _OFFICE_CACHE_MAX:
                break
            try:
                os.unlink(fp)
                total -= size
                dbg("docs/office_cache_evict: removed: %s" % fp)
            except OSError:
                pass
    except Exception as e:
        dbg("docs/office_cache_evict: suppressed: %s" % e)


# Office documents are ZIP archives: show the embedded thumbnail
# and/or a text excerpt – no new packages needed (stdlib only).
_OFFICE_EXTS = {
    ".odt", ".ods", ".odp", ".odg", ".odf",          # OpenDocument
    ".docx", ".xlsx", ".pptx",                        # MS Office (OOXML)
    ".doc", ".xls", ".ppt",                           # MS Office (F39)
    ".rtf",                                           # RTF (F39)
}
# F39: office formats WITHOUT a ZIP part – no embedded thumbnail;
# only LibreOffice can preview these (binary MS formats and RTF).
_OFFICE_NOZIP_EXTS = {".doc", ".xls", ".ppt", ".rtf"}
_OFFICE_THUMBS = (
    "Thumbnails/thumbnail.png",                       # ODF
    "docProps/thumbnail.jpeg",                       # OOXML
    "docProps/thumbnail.png",
)
_OFFICE_TEXT_ENTRIES = (
    "content.xml",                                   # ODF
    "word/document.xml",                              # OOXML (Text)
)
_OFFICE_MAX_TEXT_CHARS = 4000
_OFFICE_TEXT_COLLECT_CAP = _OFFICE_MAX_TEXT_CHARS * 2
_OFFICE_WS_RE = re.compile(r"[ \t]+")
_OFFICE_NL_RE = re.compile(r"\n{3,}")
_LITTLE_ENDIAN = (sys.byteorder == "little")


# → REF DOC-DOC-3
def _extract_office_text(zf, names):
    entry = next((n for n in _OFFICE_TEXT_ENTRIES if n in names), None)
    if not entry:
        return ""
    try:
        # 0.9.2: read caps against decompression bombs – the text
        # excerpt only needs the document start anyway.
        raw = _zf_read_capped(zf, entry, _OFFICE_XML_CAP)
        # R10: Office XML comes without a DTD – entity guard
        # before parsing; on rejection the text excerpt stays empty.
        if _xml_dtd_rejected(raw, "Office XML " + entry):
            return ""
        root = ElementTree.fromstring(raw)
    except Exception:
        return ""
    parts = []
    collected = 0
    for elem in root.iter():
        tag = elem.tag if isinstance(elem.tag, str) else ""
        if tag.endswith("}p") or tag.endswith("}h"):
            parts.append("\n")
            collected += 1
        elif tag.endswith("}tab"):
            parts.append(" ")
            collected += 1
        if elem.text:
            parts.append(elem.text)
            collected += len(elem.text)
        if collected >= _OFFICE_TEXT_COLLECT_CAP:
            break
    text = "".join(parts)
    text = _OFFICE_WS_RE.sub(" ", text)
    text = _OFFICE_NL_RE.sub("\n\n", text)
    return text.strip()[:_OFFICE_MAX_TEXT_CHARS]


# PDF: pages up to this default limit stay scrollable – the
# doc_max_pages setting is effective (page limit off = unlimited).
MAX_PDF_PAGES = 20
# 0.9.2 (audit "buffer overflow/OOM"): caps against decompression
# and decoding bombs – crafted files must never blow up Nemo.
_PDF_PIXEL_BUDGET = 4096 * 4096      # area per PDF page (else ~1.6 GB)
_PDF_PAGE_TEXT_CAP = 200_000         # 1.26.0: max chars extracted per page
_PDF_BOX_SPACING = 10                # vertical spacing between PDF pages
_OFFICE_THUMB_CAP = 16 * 1024 * 1024  # embedded office thumbnail
_OFFICE_XML_CAP = 2 * 1024 * 1024     # content.xml / word/document.xml


def _pdf_clamp_page(page_num, count):
    return max(1, min(max(1, int(count)), int(page_num)))


def _pdf_clean_text(text):
    if not text:
        return ""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    if len(text) > _PDF_PAGE_TEXT_CAP:
        text = text[:_PDF_PAGE_TEXT_CAP]
    return text.strip()


# ========================= Renderer: documents ==============================


# → REF DOC-DOC-4
class DocsRendererMixin:

    # → REF DOC-DOC-5
    def _pdf_page_pixbuf(self, page, target_w, invert=None):
        pw, ph = page.get_size()
        # Render at double target width so live scaling stays sharp
        # while dragging; extreme pages get capped (space, memory).
        scale = min(float(target_w) / max(pw, 1.0),
                    2.0 * MAX_IMAGE_HEIGHT / max(ph, 1.0))
        scale = max(0.2, min(3.0, scale))
        w, h = max(1, int(pw * scale)), max(1, int(ph * scale))
        # → REF DOC-BUDGET-1
        if w * h > _PDF_PIXEL_BUDGET:
            f = (_PDF_PIXEL_BUDGET / float(w * h)) ** 0.5
            scale *= f
            w, h = max(1, int(w * f)), max(1, int(h * f))
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, w, h)
        cr = cairo.Context(surf)
        # White backing: PDF pages may have transparent areas –
        # without it they would look unreadably black on dark themes.
        cr.set_source_rgb(1.0, 1.0, 1.0)
        cr.paint()
        cr.scale(scale, scale)
        page.render(cr)
        # F92/P4: dark-mode fallback (→ REF DOC-INVERT-1) – probe mean
        # luma directly on the zero-copy Cairo surface and invert
        # in-place before the single pixbuf conversion (avoids a second
        # Cairo surface, second pixbuf copy, and bilinear downsample).
        if invert is None:
            invert = self._doc_invert_wanted()
        if invert and self._surface_mean_luma(surf) >= 90.0:
            cr.identity_matrix()
            cr.set_operator(cairo.Operator.DIFFERENCE)
            cr.set_source_rgb(1.0, 1.0, 1.0)
            cr.paint()
            # B35: lift absolute black to dark gray (12 % white over).
            cr.set_operator(cairo.Operator.OVER)
            cr.set_source_rgba(1.0, 1.0, 1.0, 0.12)
            cr.paint()
        return Gdk.pixbuf_get_from_surface(surf, 0, 0, w, h)

    # → REF DOC-INVERT-1
    def _doc_invert_wanted(self):
        # F92/B34: dark-mode mode switch for PDF/Office pages - "auto"
        # follows the theme (prefer-dark flag, theme name, background
        # luminance), "always"/"never" are explicit.
        mode = getattr(self, "_conf_doc_invert", "auto")
        if mode == "always":
            return True
        if mode == "never":
            return False
        try:
            s = Gtk.Settings.get_default()
            if s.get_property("gtk-application-prefer-dark-theme"):
                return True
            try:
                name = s.get_property("gtk-theme-name") or ""
                if "dark" in name.lower():
                    return True
            except Exception:
                pass
            c = self.get_style_context().get_background_color(
                Gtk.StateFlags.NORMAL)
            if c is not None and (c.alpha or 0.0) > 0.0:
                lum = (0.299 * c.red + 0.587 * c.green
                       + 0.114 * c.blue)
                return lum < 0.5
            return False
        except Exception as e:
            dbg("docs/_doc_invert_wanted: suppressed: %s" % e)
            return False

    # → REF DOC-INVERT-2
    def _invert_pixbuf(self, pb):
        # F92: invert a pixbuf at cairo speed (one white DIFFERENCE
        # paint) - used for PDF pages and office thumbnails alike.
        try:
            w, h = pb.get_width(), pb.get_height()
            surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, w, h)
            cr = cairo.Context(surf)
            Gdk.cairo_set_source_pixbuf(cr, pb, 0, 0)
            cr.paint()
            cr.set_operator(cairo.Operator.DIFFERENCE)
            cr.set_source_rgb(1.0, 1.0, 1.0)
            cr.paint()
            # B35: lift absolute black to a dark gray (12 % white
            # over the inverted surface) - inverted pages should not
            # glare with pure black in a dark theme.
            cr.set_operator(cairo.Operator.OVER)
            cr.set_source_rgba(1.0, 1.0, 1.0, 0.12)
            cr.paint()
            out = Gdk.pixbuf_get_from_surface(surf, 0, 0, w, h)
            return out if out is not None else pb
        except Exception as e:
            dbg("docs/_invert_pixbuf: suppressed: %s" % e)
            return pb

    # → REF DOC-INVERT-3
    def _surface_mean_luma(self, surf):
        # P4: zero-copy 16x16 strided luma probe on a Cairo ARGB32
        # ImageSurface (BGRA in little-endian memory, ARGB in big-endian).
        try:
            surf.flush()
            w = surf.get_width()
            h = surf.get_height()
            if w <= 0 or h <= 0:
                return 255.0
            stride = surf.get_stride()
            buf = surf.get_data()
            nx = min(w, 16)
            ny = min(h, 16)
            xs = [((i * 2 + 1) * w) // (2 * nx) * 4 for i in range(nx)]
            total = 0.0
            if _LITTLE_ENDIAN:
                for j in range(ny):
                    row = (((j * 2 + 1) * h) // (2 * ny)) * stride
                    for xo in xs:
                        o = row + xo
                        total += (0.114 * buf[o] + 0.587 * buf[o + 1]
                                  + 0.299 * buf[o + 2])
            else:
                for j in range(ny):
                    row = (((j * 2 + 1) * h) // (2 * ny)) * stride
                    for xo in xs:
                        o = row + xo
                        total += (0.299 * buf[o + 1] + 0.587 * buf[o + 2]
                                  + 0.114 * buf[o + 3])
            return total / float(nx * ny)
        except Exception as e:
            dbg("docs/_surface_mean_luma: suppressed: %s" % e)
            return 255.0

    # → REF DOC-INVERT-3
    def _pixbuf_mean_luma(self, pb):
        # F92/P4: mean luminance 0-255 of a small NEAREST probe (16x16)
        # – cheap smart-skip check for embedded office thumbnails.
        try:
            small = pb
            if pb.get_width() > 16 or pb.get_height() > 16:
                small = pb.scale_simple(16, 16,
                                        GdkPixbuf.InterpType.NEAREST)
            data = small.get_pixels()
            stride = small.get_rowstride()
            nch = small.get_n_channels()
            w, h = small.get_width(), small.get_height()
            total, count = 0.0, 0
            for y in range(h):
                row = y * stride
                for x in range(w):
                    o = row + x * nch
                    total += (0.299 * data[o] + 0.587 * data[o + 1]
                              + 0.114 * data[o + 2])
                    count += 1
            return total / max(count, 1)
        except Exception as e:
            dbg("docs/_pixbuf_mean_luma: suppressed: %s" % e)
            return 255.0

    # → REF DOC-DOC-6
    def _pdf_page_cap(self):
        try:
            if not self._conf_doc_page_limit:
                return 0
            return max(1, min(int(self._conf_doc_max_pages), 999))
        except Exception:
            return MAX_PDF_PAGES

    # → REF DOC-DOC-7
    def _render_pdf(self, path):
        doc = Poppler.Document.new_from_file(GLib.filename_to_uri(path), None)
        n = doc.get_n_pages()
        if n == 0:
            pack_hint(self._content, _("The PDF contains no pages."))
            return
        cap = self._pdf_page_cap()
        count = n if cap == 0 else min(n, cap)
        self._pdf_doc = doc
        self._pdf_count = count
        self._pdf_page_sizes = []
        self._pdf_sel = None
        self._pdf_ctx_menu = None
        self._pdf_pending_jump = None
        self._pdf_jumping = False
        # F12 part 3: the current preview is a document page view –
        # cap changes from the settings apply live (marker _last_docview).
        self._last_docview = True
        dbg("PDF opened: %d page(s), showing %d (scrollable; "
            "cap %s)"
            % (n, count, ("%d pages" % cap) if cap else "off"))
        src_w = max(300, self._preview_width() * 2)
        invert = self._doc_invert_wanted()
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL,
                      spacing=_PDF_BOX_SPACING)
        self._pdf_src = []
        self._pdf_imgs = []
        self._pdf_scaled = []
        self._pdf_box = box
        self._pdf_cur_page = 1
        # Page 1 immediately – only then is the panel usable.
        try:
            page0 = doc.get_page(0)
            pb = self._pdf_page_pixbuf(page0, src_w, invert=invert)
            pw_pt, ph_pt = page0.get_size()
            da = self._pdf_make_page_widget(0)
            box.pack_start(da, False, False, 0)
            self._pdf_src.append(pb)
            self._pdf_imgs.append(da)
            self._pdf_scaled.append(0)
            self._pdf_page_sizes.append((float(pw_pt), float(ph_pt)))
        except Exception as exc:
            dbg("PDF page 1 not renderable: %s" % exc)
        if not self._pdf_src:
            pack_hint(self._content, _("The PDF could not be rendered."))
            self._pdf_box = None
            self._pdf_doc = None
            self._pdf_page_sizes = None
            return
        # F14 / 1.26.1: compact PDF header bar – clickable page indicator
        # (opens direct page jump popover), prev/next page buttons, and
        # copy button (copies direct on-page selection or current page).
        hdr = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=2)
        self._pdf_prev_btn = None
        self._pdf_next_btn = None
        if count > 1:
            btn_prev = self._make_pdf_hdr_btn(
                ("go-previous-symbolic", "go-previous"), "go-previous",
                _("Previous page"),
                lambda *a: self._pdf_jump_to((self._pdf_cur_page or 1) - 1))
            self._pdf_prev_btn = btn_prev
            hdr.pack_start(btn_prev, False, False, 0)

        self._pdf_page_label = Gtk.Label(label=_("Page 1 of %d") % count)
        self._pdf_page_label.get_style_context().add_class("dim-label")
        btn_page = Gtk.Button()
        btn_page.add(self._pdf_page_label)
        btn_page.set_relief(Gtk.ReliefStyle.NONE)
        try:
            btn_page.set_can_focus(False)
        except Exception:
            pass
        if count > 1:
            btn_page.set_tooltip_text(_("Click to jump to a page"))
            btn_page.connect("clicked", self._on_pdf_page_jump_clicked)
        else:
            btn_page.set_sensitive(False)
        self._pdf_page_btn = btn_page
        hdr.pack_start(btn_page, False, False, 0)

        if count > 1:
            btn_next = self._make_pdf_hdr_btn(
                ("go-next-symbolic", "go-next"), "go-next",
                _("Next page"),
                lambda *a: self._pdf_jump_to((self._pdf_cur_page or 1) + 1))
            self._pdf_next_btn = btn_next
            hdr.pack_start(btn_next, False, False, 0)

        btn_copy = self._make_pdf_hdr_btn(
            ("edit-copy-symbolic", "edit-copy"), "edit-copy",
            _("Copy selected text or current page"),
            self._on_pdf_copy_clicked)
        self._pdf_copy_btn = btn_copy
        hdr.pack_end(btn_copy, False, False, 0)

        lbl_status = Gtk.Label(label="")
        lbl_status.get_style_context().add_class("dim-label")
        lbl_status.set_no_show_all(True)
        lbl_status.hide()
        self._pdf_status_lbl = lbl_status
        hdr.pack_end(lbl_status, False, False, 4)

        self._content.pack_start(hdr, False, False, 0)
        self._pdf_update_nav()

        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scroll.add(box)
        scroll.get_vadjustment().connect("value-changed",
                                         self._on_pdf_scrolled)
        self._content.pack_start(scroll, True, True, 0)
        self._pdf_scroll = scroll
        # K15: force the opening pass – a re-render at an unchanged
        # width must still fit page 1 (office PDF arriving later).
        self._pdf_last_w = 0
        self._apply_pdf_scale()
        # R2: feed the remaining pages one per idle cycle. The
        # generation is passed along so each step knows its render pass.
        if count > 1:
            GLib.idle_add(self._pdf_idle_step, doc, path, src_w, count, 1,
                          self._pdf_gen, invert)
        if n > count:
            pack_hint(self._content, _("First %d of %d pages – view the "
                       "whole file via the open button.")
                      % (count, n))
        # → REF DOC-F14-1
        self._content.show_all()

    def _pdf_make_page_widget(self, idx):
        da = Gtk.DrawingArea()
        da.set_halign(Gtk.Align.CENTER)
        da.set_valign(Gtk.Align.START)
        try:
            da.set_can_focus(True)
        except Exception:
            pass
        da._pvw_pb = None
        da._pvw_disp_w = 1
        da._pvw_disp_h = 1
        da._pvw_page_idx = idx
        try:
            da.add_events(
                Gdk.EventMask.BUTTON_PRESS_MASK
                | Gdk.EventMask.BUTTON_RELEASE_MASK
                | Gdk.EventMask.POINTER_MOTION_MASK
                | Gdk.EventMask.KEY_PRESS_MASK
            )
        except Exception as e:
            dbg("docs/_pdf_make_page_widget: events suppressed: %s" % e)
        da.connect("draw", self._on_pdf_page_draw, idx)
        da.connect("button-press-event", self._on_pdf_page_btn_press, idx)
        da.connect("motion-notify-event", self._on_pdf_page_motion, idx)
        da.connect("button-release-event", self._on_pdf_page_btn_release, idx)
        da.connect("key-press-event", self._on_pdf_page_key_press, idx)
        da.connect("realize", self._on_pdf_page_realize, idx)
        return da

    def _on_pdf_page_realize(self, da, idx):
        try:
            win = da.get_window()
            if win is not None:
                cur = Gdk.Cursor.new_from_name(win.get_display(), "text")
                if cur is not None:
                    win.set_cursor(cur)
        except Exception:
            pass

    def _pdf_widget_to_pt(self, idx, x, y):
        sizes = getattr(self, "_pdf_page_sizes", None) or []
        if idx < 0 or idx >= len(sizes) or not self._pdf_imgs:
            return 0.0, 0.0
        pw_pt, ph_pt = sizes[idx]
        da = self._pdf_imgs[idx]
        dw = float(getattr(da, "_pvw_disp_w", 0) or 1)
        dh = float(getattr(da, "_pvw_disp_h", 0) or 1)
        px = max(0.0, min(pw_pt, float(x) * pw_pt / dw))
        py = max(0.0, min(ph_pt, float(y) * ph_pt / dh))
        return px, py

    def _pdf_make_rect(self, x1, y1, x2, y2):
        r = Poppler.Rectangle()
        r.x1 = float(x1)
        r.y1 = float(y1)
        r.x2 = float(x2)
        r.y2 = float(y2)
        return r

    def _pdf_sel_recompute_rects(self, sel):
        sel["rects"] = []
        doc = getattr(self, "_pdf_doc", None)
        sizes = getattr(self, "_pdf_page_sizes", None) or []
        imgs = self._pdf_imgs or []
        idx = sel.get("page_idx", -1)
        if (doc is None or idx < 0 or idx >= len(sizes)
                or idx >= len(imgs)):
            return
        try:
            pw_pt = sizes[idx][0]
            dw = float(getattr(imgs[idx], "_pvw_disp_w", 0) or 1)
            scale = dw / max(pw_pt, 1.0)
            page = doc.get_page(idx)
            if page is None:
                return
            rect = self._pdf_make_rect(
                sel["x1"], sel["y1"], sel["x2"], sel["y2"])
            reg = page.get_selected_region(scale, sel["style"], rect)
            if reg is not None:
                rects = []
                for k in range(reg.num_rectangles()):
                    rc = reg.get_rectangle(k)
                    rects.append((rc.x, rc.y, rc.width, rc.height))
                sel["rects"] = rects
        except Exception as e:
            dbg("docs/_pdf_sel_recompute_rects: suppressed: %s" % e)

    def _pdf_sel_extract_text(self, sel):
        doc = getattr(self, "_pdf_doc", None)
        idx = sel.get("page_idx", -1)
        if doc is None or idx < 0:
            sel["text"] = ""
            return ""
        try:
            page = doc.get_page(idx)
            if page is None:
                sel["text"] = ""
                return ""
            rect = self._pdf_make_rect(
                sel["x1"], sel["y1"], sel["x2"], sel["y2"])
            text = _pdf_clean_text(page.get_selected_text(sel["style"], rect))
            sel["text"] = text
            return text
        except Exception as e:
            dbg("docs/_pdf_sel_extract_text: suppressed: %s" % e)
            sel["text"] = ""
            return ""

    def _pdf_sel_clear(self):
        old = getattr(self, "_pdf_sel", None)
        self._pdf_sel = None
        if old is not None and self._pdf_imgs:
            oidx = old.get("page_idx", -1)
            if 0 <= oidx < len(self._pdf_imgs):
                try:
                    self._pdf_imgs[oidx].queue_draw()
                except Exception:
                    pass

    def _pdf_set_primary(self, text):
        if not text:
            return
        try:
            sel_primary = getattr(Gdk, "SELECTION_PRIMARY", None)
            if sel_primary is not None:
                Gtk.Clipboard.get(sel_primary).set_text(text, -1)
        except Exception:
            pass

    def _pdf_copy_text(self, text):
        if not text or not text.strip():
            self._pdf_flash_status(_("No text"))
            return False
        try:
            cb = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
            cb.set_text(text, -1)
            try:
                cb.store()
            except Exception:
                pass
            self._pdf_flash_status(_("Copied"))
            return True
        except Exception as e:
            dbg("docs/_pdf_copy_text: suppressed: %s" % e)
            return False

    def _pdf_select_all_page(self, idx):
        sizes = getattr(self, "_pdf_page_sizes", None) or []
        if (getattr(self, "_destroyed", False) or not self._pdf_imgs
                or idx < 0 or idx >= len(sizes)
                or idx >= len(self._pdf_imgs)):
            return
        self._pdf_sel_clear()
        pw_pt, ph_pt = sizes[idx]
        sel = {
            "page_idx": idx,
            "x1": 0.0,
            "y1": 0.0,
            "x2": pw_pt,
            "y2": ph_pt,
            "start_px": (0.0, 0.0),
            "style": Poppler.SelectionStyle.GLYPH,
            "rects": [],
            "text": "",
            "dragging": False,
            "moved": True,
        }
        self._pdf_sel_recompute_rects(sel)
        text = self._pdf_sel_extract_text(sel)
        if text:
            self._pdf_sel = sel
            self._pdf_set_primary(text)
            self._pdf_imgs[idx].queue_draw()
        else:
            self._pdf_flash_status(_("No text"))

    def _pdf_sel_highlight_rgba(self, widget):
        try:
            ok, col = widget.get_style_context().lookup_color(
                "theme_selected_bg_color")
            if ok and col is not None:
                return (col.red, col.green, col.blue, 0.35)
        except Exception:
            pass
        return (0.21, 0.52, 0.89, 0.35)

    def _on_pdf_page_draw(self, da, cr, idx):
        pb = getattr(da, "_pvw_pb", None)
        if pb is not None:
            try:
                Gdk.cairo_set_source_pixbuf(cr, pb, 0, 0)
                cr.paint()
            except Exception as e:
                dbg("docs/_on_pdf_page_draw: paint suppressed: %s" % e)
        sel = getattr(self, "_pdf_sel", None)
        if sel is not None and sel.get("page_idx") == idx and sel.get("rects"):
            try:
                r, g, b, a = self._pdf_sel_highlight_rgba(da)
                cr.set_source_rgba(r, g, b, a)
                for rx, ry, rw, rh in sel["rects"]:
                    cr.rectangle(rx, ry, rw, rh)
                cr.fill()
            except Exception as e:
                dbg("docs/_on_pdf_page_draw: highlight suppressed: %s" % e)
        return False

    def _on_pdf_page_btn_press(self, da, event, idx):
        if getattr(self, "_destroyed", False):
            return False
        btn = getattr(event, "button", 0)
        if btn == 3:
            self._pdf_show_context_menu(event, idx)
            return True
        if btn != 1:
            return False
        try:
            da.grab_focus()
        except Exception:
            pass
        px, py = self._pdf_widget_to_pt(idx, event.x, event.y)
        ev_type = getattr(event, "type", None)
        dbl = getattr(Gdk.EventType, "DOUBLE_BUTTON_PRESS",
                      getattr(Gdk.EventType, "_2BUTTON_PRESS", None))
        tpl = getattr(Gdk.EventType, "TRIPLE_BUTTON_PRESS",
                      getattr(Gdk.EventType, "_3BUTTON_PRESS", None))
        if (tpl is not None and ev_type == tpl) or (
                dbl is not None and ev_type == dbl):
            style = (Poppler.SelectionStyle.LINE
                     if (tpl is not None and ev_type == tpl)
                     else Poppler.SelectionStyle.WORD)
            self._pdf_sel_clear()
            sel = {
                "page_idx": idx,
                "x1": px,
                "y1": py,
                "x2": px,
                "y2": py,
                "start_px": (float(event.x), float(event.y)),
                "style": style,
                "rects": [],
                "text": "",
                "dragging": False,
                "moved": True,
            }
            self._pdf_sel_recompute_rects(sel)
            text = self._pdf_sel_extract_text(sel)
            if text:
                self._pdf_sel = sel
                self._pdf_set_primary(text)
            da.queue_draw()
            return True

        self._pdf_sel_clear()
        self._pdf_sel = {
            "page_idx": idx,
            "x1": px,
            "y1": py,
            "x2": px,
            "y2": py,
            "start_px": (float(event.x), float(event.y)),
            "style": Poppler.SelectionStyle.GLYPH,
            "rects": [],
            "text": "",
            "dragging": True,
            "moved": False,
        }
        da.queue_draw()
        return True

    def _on_pdf_page_motion(self, da, event, idx):
        sel = getattr(self, "_pdf_sel", None)
        if (not sel or not sel.get("dragging")
                or sel.get("page_idx") != idx
                or getattr(self, "_destroyed", False)):
            return False
        sx, sy = sel["start_px"]
        if not sel["moved"]:
            dx = float(event.x) - sx
            dy = float(event.y) - sy
            if dx * dx + dy * dy < 9.0:
                return True
            sel["moved"] = True
        px, py = self._pdf_widget_to_pt(idx, event.x, event.y)
        sel["x2"] = px
        sel["y2"] = py
        self._pdf_sel_recompute_rects(sel)
        da.queue_draw()
        return True

    def _on_pdf_page_btn_release(self, da, event, idx):
        if getattr(event, "button", 0) != 1:
            return False
        sel = getattr(self, "_pdf_sel", None)
        if not sel or not sel.get("dragging") or sel.get("page_idx") != idx:
            return False
        sel["dragging"] = False
        if not sel.get("moved"):
            self._pdf_sel = None
            da.queue_draw()
            return True
        px, py = self._pdf_widget_to_pt(idx, event.x, event.y)
        sel["x2"] = px
        sel["y2"] = py
        self._pdf_sel_recompute_rects(sel)
        text = self._pdf_sel_extract_text(sel)
        if text:
            self._pdf_set_primary(text)
        else:
            self._pdf_sel = None
        da.queue_draw()
        return True

    def _on_pdf_page_key_press(self, da, event, idx):
        if getattr(self, "_destroyed", False):
            return False
        keyval = getattr(event, "keyval", 0)
        state = getattr(event, "state", 0)
        ctrl = bool(state & getattr(Gdk.ModifierType, "CONTROL_MASK", 0))
        if ctrl and keyval in (
                getattr(Gdk, "KEY_c", -1), getattr(Gdk, "KEY_C", -1)):
            sel = getattr(self, "_pdf_sel", None)
            if sel is not None and sel.get("text"):
                self._pdf_copy_text(sel["text"])
                return True
        elif ctrl and keyval in (
                getattr(Gdk, "KEY_a", -1), getattr(Gdk, "KEY_A", -1)):
            self._pdf_select_all_page(idx)
            return True
        elif keyval == getattr(Gdk, "KEY_Escape", -1):
            if getattr(self, "_pdf_sel", None) is not None:
                self._pdf_sel_clear()
                return True
        return False

    def _pdf_show_context_menu(self, event, idx):
        try:
            menu = Gtk.Menu()
            sel = getattr(self, "_pdf_sel", None)
            has_sel = bool(sel is not None and sel.get("text"))

            mi_copy = Gtk.MenuItem(label=_("Copy"))
            mi_copy.set_sensitive(has_sel)
            if has_sel:
                txt = sel["text"]
                mi_copy.connect(
                    "activate", lambda *_a, t=txt: self._pdf_copy_text(t))
            menu.append(mi_copy)

            mi_all = Gtk.MenuItem(label=_("Select all on page"))
            mi_all.connect(
                "activate", lambda *_a, i=idx: self._pdf_select_all_page(i))
            menu.append(mi_all)

            mi_page = Gtk.MenuItem(label=_("Copy page text"))
            mi_page.connect(
                "activate",
                lambda *_a, i=idx: self._pdf_copy_text(
                    self._pdf_extract_page_text(i)))
            menu.append(mi_page)

            menu.show_all()
            self._pdf_ctx_menu = menu
            if hasattr(menu, "popup_at_pointer"):
                menu.popup_at_pointer(event)
            else:
                menu.popup(None, None, None, None,
                           getattr(event, "button", 3),
                           getattr(event, "time", 0))
        except Exception as e:
            dbg("docs/_pdf_show_context_menu: suppressed: %s" % e)

    def _make_pdf_hdr_btn(self, icon_names, fallback, tooltip, callback):
        btn = Gtk.Button()
        btn.set_image(Gtk.Image.new_from_icon_name(
            pick_icon(icon_names, fallback), Gtk.IconSize.MENU))
        btn.set_relief(Gtk.ReliefStyle.NONE)
        try:
            btn.set_can_focus(False)
        except Exception:
            pass
        btn.set_tooltip_text(tooltip)
        btn.connect("clicked", callback)
        return btn

    def _pdf_update_nav(self):
        count = max(1, getattr(self, "_pdf_count", 1) or 1)
        cur = _pdf_clamp_page(getattr(self, "_pdf_cur_page", 1) or 1, count)
        if self._pdf_page_label is not None:
            try:
                self._pdf_page_label.set_text(
                    _("Page %d of %d") % (cur, count))
            except Exception as e:
                dbg("docs/_pdf_update_nav: label suppressed: %s" % e)
        if getattr(self, "_pdf_prev_btn", None) is not None:
            try:
                self._pdf_prev_btn.set_sensitive(cur > 1)
            except Exception:
                pass
        if getattr(self, "_pdf_next_btn", None) is not None:
            try:
                self._pdf_next_btn.set_sensitive(cur < count)
            except Exception:
                pass

    def _on_pdf_page_jump_clicked(self, btn):
        if getattr(self, "_destroyed", False):
            return
        count = max(1, getattr(self, "_pdf_count", 1) or 1)
        if count <= 1:
            return
        if getattr(self, "_pdf_jump_popover", None) is not None:
            try:
                self._pdf_jump_popover.popdown()
            except Exception:
                pass
            self._pdf_jump_popover = None
        try:
            pop = Gtk.Popover()
            pop.set_relative_to(btn)
            row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
            row.set_border_width(8)
            lbl = Gtk.Label(label=_("Go to page:"))
            spin = Gtk.SpinButton.new_with_range(1, count, 1)
            spin.set_numeric(True)
            spin.set_digits(0)
            spin.set_value(_pdf_clamp_page(
                getattr(self, "_pdf_cur_page", 1) or 1, count))
            btn_go = Gtk.Button()
            btn_go.set_image(Gtk.Image.new_from_icon_name(
                pick_icon(("go-jump-symbolic", "go-next-symbolic"),
                          "go-jump"),
                Gtk.IconSize.MENU))
            btn_go.set_tooltip_text(_("Jump to page"))

            def _do_jump(*_a):
                try:
                    spin.update()
                except Exception:
                    pass
                try:
                    target = spin.get_value_as_int()
                except Exception:
                    target = int(spin.get_value())
                try:
                    pop.popdown()
                except Exception:
                    pass
                self._pdf_jump_to(target)

            spin.connect("activate", _do_jump)
            btn_go.connect("clicked", _do_jump)
            row.pack_start(lbl, False, False, 0)
            row.pack_start(spin, False, False, 0)
            row.pack_start(btn_go, False, False, 0)
            pop.add(row)
            self._pdf_jump_popover = pop
            pop.show_all()
            if hasattr(pop, "popup"):
                pop.popup()
            spin.grab_focus()
            try:
                spin.select_region(0, -1)
            except Exception:
                pass
        except Exception as e:
            dbg("docs/_on_pdf_page_jump_clicked: suppressed: %s" % e)

    def _pdf_page_y_offset(self, idx):
        if idx <= 0 or not self._pdf_imgs:
            return 0.0
        try:
            a = self._pdf_imgs[idx].get_allocation()
            if a is not None and a.y > 0:
                return float(a.y)
        except Exception:
            pass
        # Fallback before GTK layout finishes: sum scaled page heights.
        y = 0.0
        target = self._pdf_last_w or self._preview_width()
        srcs = self._pdf_src or []
        for i in range(min(idx, len(srcs))):
            src = srcs[i]
            sw, sh = src.get_width(), src.get_height()
            if sw > 0 and sh > 0:
                f = min(float(target) / sw, 1.0)
                y += max(1, int(sh * f)) + _PDF_BOX_SPACING
        return y

    def _pdf_scroll_to_index(self, idx):
        if (getattr(self, "_destroyed", False)
                or not self._pdf_imgs or self._pdf_scroll is None):
            return
        idx = max(0, min(len(self._pdf_imgs) - 1, int(idx)))
        try:
            target = self._pdf_last_w or self._preview_width()
            if (idx < len(self._pdf_scaled)
                    and self._pdf_scaled[idx] != target):
                self._pdf_scale_one(idx, target)
            vadj = self._pdf_scroll.get_vadjustment()
            if vadj is not None:
                y = self._pdf_page_y_offset(idx)
                upper = vadj.get_upper()
                page_sz = vadj.get_page_size()
                if upper > page_sz:
                    y = max(0.0, min(upper - page_sz, y))
                self._pdf_jumping = True
                try:
                    vadj.set_value(y)
                finally:
                    self._pdf_jumping = False
        except Exception as e:
            dbg("docs/_pdf_scroll_to_index: suppressed: %s" % e)
        self._pdf_cur_page = idx + 1
        self._pdf_update_nav()

    def _pdf_scroll_to_index_idle(self, idx, gen):
        if (getattr(self, "_destroyed", False)
                or gen != self._pdf_gen
                or not self._pdf_imgs or idx >= len(self._pdf_imgs)):
            return False
        self._pdf_scroll_to_index(idx)
        return False

    def _pdf_jump_to(self, page_num):
        if getattr(self, "_destroyed", False) or not self._pdf_count:
            return
        page = _pdf_clamp_page(page_num, self._pdf_count)
        idx = page - 1
        self._pdf_cur_page = page
        self._pdf_update_nav()
        if self._pdf_imgs and idx < len(self._pdf_imgs):
            self._pdf_pending_jump = None
            self._pdf_scroll_to_index(idx)
            try:
                GLib.idle_add(self._pdf_scroll_to_index_idle,
                              idx, self._pdf_gen)
            except Exception:
                pass
        else:
            # Page is still being rendered by _pdf_idle_step – remember target.
            self._pdf_pending_jump = idx

    def _pdf_extract_page_text(self, idx):
        doc = getattr(self, "_pdf_doc", None)
        if doc is None or idx < 0:
            return ""
        try:
            if idx >= doc.get_n_pages():
                return ""
            page = doc.get_page(idx)
            if page is None:
                return ""
            return _pdf_clean_text(page.get_text())
        except Exception as e:
            dbg("docs/_pdf_extract_page_text: suppressed: %s" % e)
            return ""

    def _pdf_flash_status(self, msg):
        lbl = getattr(self, "_pdf_status_lbl", None)
        if lbl is None or getattr(self, "_destroyed", False):
            return
        if getattr(self, "_pdf_status_timer", 0):
            try:
                GLib.source_remove(self._pdf_status_timer)
            except Exception:
                pass
            self._pdf_status_timer = 0
        try:
            lbl.set_text(msg)
            lbl.show()
        except Exception:
            return
        gen = self._pdf_gen

        def _hide():
            self._pdf_status_timer = 0
            if (not getattr(self, "_destroyed", False)
                    and gen == self._pdf_gen
                    and getattr(self, "_pdf_status_lbl", None) is lbl):
                try:
                    lbl.hide()
                except Exception:
                    pass
            return False

        try:
            self._pdf_status_timer = GLib.timeout_add(1800, _hide)
        except Exception:
            self._pdf_status_timer = 0

    def _on_pdf_copy_clicked(self, btn):
        if getattr(self, "_destroyed", False):
            return
        sel = getattr(self, "_pdf_sel", None)
        if sel is not None and sel.get("text"):
            self._pdf_copy_text(sel["text"])
            return
        idx = max(0, (getattr(self, "_pdf_cur_page", 1) or 1) - 1)
        self._pdf_copy_text(self._pdf_extract_page_text(idx))

    # → REF DOC-DOC-8
    def _pdf_idle_step(self, doc, path, src_w, count, i, gen, invert=None):
        # 1.26.0: accelerate slightly (up to 3 pages/tick) while catching up
        # to a direct page jump request, without starving the GTK main loop.
        pend = getattr(self, "_pdf_pending_jump", None)
        burst = 3 if (pend is not None and i <= pend) else 1
        for _ in range(burst):
            try:
                # Abort if the panel is gone, a newer render pass ran
                # (generation bumped), or the PDF view was disposed.
                if (getattr(self, "_destroyed", False)
                        or gen != self._pdf_gen or self._pdf_box is None):
                    return False
                page = doc.get_page(i)
                pb = self._pdf_page_pixbuf(page, src_w, invert=invert)
                pw_pt, ph_pt = page.get_size()
                da = self._pdf_make_page_widget(i)
                self._pdf_box.pack_start(da, False, False, 0)
                da.show()
                self._pdf_src.append(pb)
                self._pdf_imgs.append(da)
                self._pdf_scaled.append(0)
                self._pdf_page_sizes.append((float(pw_pt), float(ph_pt)))
                # Scale only the new page – _apply_pdf_scale returns early
                # via its width threshold if the panel width did not change.
                self._pdf_scale_one(i, self._preview_width())
                if (self._pdf_pending_jump is not None
                        and i == self._pdf_pending_jump):
                    target_idx = self._pdf_pending_jump
                    self._pdf_pending_jump = None
                    self._pdf_scroll_to_index(target_idx)
                    try:
                        GLib.idle_add(self._pdf_scroll_to_index_idle,
                                      target_idx, gen)
                    except Exception:
                        pass
            except Exception as exc:
                dbg("PDF page %d not renderable: %s" % (i + 1, exc))
            i += 1
            if i >= count:
                return False
        GLib.idle_add(self._pdf_idle_step, doc, path, src_w, count, i, gen,
                      invert)
        return False

    # → REF DOC-DOC-9
    def _on_pdf_scrolled(self, adj):
        if (getattr(self, "_destroyed", False)
                or getattr(self, "_pdf_jumping", False)):
            return False
        imgs = self._pdf_imgs
        if not imgs or self._pdf_page_label is None:
            return False
        # P4: single early-exiting range query yields both the current
        # page indicator and the visible slice for lazy scaling.
        lo, hi = self._pdf_visible_range(adj)
        page = lo + 1
        if page != getattr(self, "_pdf_cur_page", 0):
            self._pdf_cur_page = page
            self._pdf_update_nav()
        # K14: pages scrolled into view scale right away when the
        # background pass has not reached them yet.
        try:
            target = self._pdf_last_w or self._preview_width()
            hooked = 0
            for i in range(lo, hi + 1):
                if (i < len(self._pdf_scaled)
                        and self._pdf_scaled[i] != target):
                    self._pdf_scale_one(i, target)
                    hooked += 1
            if hooked > 0 or debug_log_active():
                dbg("docs/_on_pdf_scrolled: pos %d, page %d, scaled %d "
                    "page(s) -> %d px" % (adj.get_value(), page, hooked, target))
        except Exception as e:
            dbg("docs/_on_pdf_scrolled: suppressed: %s" % e)
        return False

    # → REF DOC-DOC-10
    def _pdf_scale_one(self, idx, target):
        # K14/P4: index-based – skip scale_simple when already at native
        # source dimensions (no upscaling).
        src = self._pdf_src[idx]
        da = self._pdf_imgs[idx]
        sw, sh = src.get_width(), src.get_height()
        f = min(float(target) / sw, 1.0)   # never upscale
        w = max(1, int(sw * f))
        h = max(1, int(sh * f))
        if w == sw and h == sh:
            pb = src
        else:
            pb = src.scale_simple(w, h, GdkPixbuf.InterpType.BILINEAR)
        da._pvw_pb = pb
        da._pvw_disp_w = w
        da._pvw_disp_h = h
        da.set_size_request(w, h)
        sel = getattr(self, "_pdf_sel", None)
        if sel is not None and sel.get("page_idx") == idx:
            self._pdf_sel_recompute_rects(sel)
        # K16: scaling inside the resize pass paints stale – force it.
        da.queue_draw()
        self._pdf_scaled[idx] = target

    # → REF DOC-DOC-11
    def _apply_pdf_scale(self):
        if getattr(self, "_destroyed", False):
            return
        srcs = self._pdf_src
        imgs = self._pdf_imgs
        if not srcs or not imgs:
            return
        target = self._preview_width()
        if abs(target - self._pdf_last_w) < 8:
            return
        old = self._pdf_last_w
        self._pdf_last_w = target
        self._pdf_scale_gen += 1
        gen = self._pdf_scale_gen
        dbg("docs/_apply_pdf_scale: %d px -> %d px, %d page(s)"
            % (old, target, len(srcs)))
        try:
            lo, hi = self._pdf_visible_range()
            # K15: after a big jump (reset button) the first pages
            # scale synchronously; drag crossings stay light (K12).
            wide = abs(target - old) >= 40
            sync_max = 6 if wide else 1
            for i in range(len(srcs)):
                if self._pdf_scaled[i] == target:
                    continue
                if i < sync_max or (wide and lo <= i <= hi):
                    self._pdf_scale_one(i, target)
                elif not wide or i > hi:
                    break
        except Exception as e:
            dbg("docs/_apply_pdf_scale: suppressed: %s" % e)
        if not getattr(self, "_pdf_relayout_idle", 0):
            self._pdf_relayout_idle = GLib.idle_add(self._pdf_relayout)
        if len(srcs) > 1:
            GLib.idle_add(self._pdf_scale_step, target, gen)

    # → REF DOC-DOC-20
    def _pdf_visible_range(self, adj=None):
        # K14/P4: page indices inside the scroll viewport with early exit
        # once pages lie strictly below the viewport bottom.
        lo, hi = 0, 0
        try:
            if adj is None:
                adj = self._pdf_scroll.get_vadjustment()
            top = adj.get_value()
            page_sz = adj.get_page_size()
            bottom = top + page_sz
            first = None
            last = 0
            for i, img in enumerate(self._pdf_imgs):
                a = img.get_allocation()
                if a.y + a.height > top:
                    if page_sz > 0 and a.y >= bottom:
                        if first is not None:
                            break
                        continue
                    if first is None:
                        first = i
                    last = i
                    if page_sz <= 0:
                        break
            if first is not None:
                lo, hi = first, last
        except Exception as e:
            dbg("docs/_pdf_visible_range: suppressed: %s" % e)
        return lo, hi

    def _pdf_relayout(self):
        # K18: the follow-up allocation pass never runs (queue_resize
        # is absorbed) – reallocate the viewport as a scroll does.
        self._pdf_relayout_idle = 0
        if getattr(self, "_destroyed", False) or self._pdf_box is None:
            return False
        try:
            box = self._pdf_box
            scroll = self._pdf_scroll
            if box is not None:
                box.queue_resize()
            if scroll is not None:
                adj = scroll.get_hadjustment()
                old_box = (box.get_allocated_width()
                           if box is not None else -1)
                old_upper = adj.get_upper()
                vp = scroll.get_child()
                if vp is not None:
                    vp.queue_resize()
                    vp.size_allocate(vp.get_allocation())
                scroll.queue_draw()
                win = scroll.get_window()
                if win is not None:
                    win.invalidate_rect(None, True)
                    win.process_updates(True)
                if box is not None and self._pdf_imgs and debug_log_active():
                    dbg("docs/_pdf_relayout: box %d -> %d px, "
                        "h.upper %d -> %d px, page 1 alloc %d px"
                        % (old_box, box.get_allocated_width(),
                           old_upper, adj.get_upper(),
                           self._pdf_imgs[0].get_allocated_width()))
        except Exception as e:
            dbg("docs/_pdf_relayout: suppressed: %s" % e)
        return False

    def _pdf_scale_step(self, target, gen):
        # K12/B1: stale pass – panel gone, newer resize, or clear ran.
        if (getattr(self, "_destroyed", False)
                or gen != self._pdf_scale_gen or self._pdf_box is None):
            dbg("docs/_pdf_scale_step: stale (gen %d/%d, box %s)"
                % (gen, self._pdf_scale_gen,
                   "gone" if self._pdf_box is None else "live"))
            return False
        done = 0
        lo = hi = 0
        try:
            # K14/P4: scale visible viewport pages FIRST so deep-scrolled
            # pages never wait behind earlier off-screen pages, then
            # scale up to 4 remaining off-screen pages per idle tick.
            n = len(self._pdf_src)
            lo, hi = self._pdf_visible_range()
            for i in range(max(0, lo), min(hi + 1, n)):
                if self._pdf_scaled[i] != target:
                    self._pdf_scale_one(i, target)
                    done += 1
            batch = 0
            for i in range(n):
                if self._pdf_scaled[i] == target:
                    continue
                if batch >= 4:
                    break
                self._pdf_scale_one(i, target)
                done += 1
                batch += 1
        except Exception as e:
            dbg("docs/_pdf_scale_step: suppressed: %s" % e)
        if done > 0 or debug_log_active():
            dbg("docs/_pdf_scale_step: %d page(s) -> %d px (lo %d, hi %d)"
                % (done, target, lo, hi))
        for w in self._pdf_scaled:
            if w != target:
                GLib.idle_add(self._pdf_scale_step, target, gen)
                break
        return False

    # → REF DOC-DOC-12
    def _render_office(self, path):
        if HAVE_POPPLER and SOFFICE:
            cached = self._office_cached_pdf(path)
            if cached:
                try:
                    self._render_pdf(cached)
                    return
                except Exception as exc:
                    dbg("Office PDF preview failed (%s): %s"
                        % (path, exc))
                    # Remove half-packed leftovers of the PDF view
                    # before packing the thumbnail.
                    self._clear_content()
                    # Invalid cache PDF: remember it as failed, or
                    # every redraw would convert again.
                    self._office_failed.add(path)
            failed = path in self._office_failed
            self._render_office_thumb(path, converting=not failed)
            self._office_start_job(path)
            return
        self._render_office_thumb(path, converting=False)

    # → REF DOC-DOC-13
    def _render_office_thumb(self, path, converting=False):
        # F39: office formats without a ZIP part (binary + RTF) – the
        # thumbnail/text route leads nowhere here (→ REF DOC-LEGACY-1).
        if os.path.splitext(path)[1].lower() in _OFFICE_NOZIP_EXTS:
            self._office_nozip_hint(converting)
            return
        try:
            thumb, text = self._office_package_data(path, want_text=False)
        except Exception as e:
            # K2 (2026-10-30): only the hint line looks empty – the
            # file icon gives the error message a visual anchor.
            self._render_generic()
            pack_hint(self._content,
                      _("The office document could not be opened: %s") % e)
            return
        shown = False
        if thumb:
            try:
                # 0.9.2: guarded loader with a decode cap.
                pb = _pixbuf_from_bytes(thumb)
                if pb is not None:
                    # F92: same dark-mode fallback as the PDF route
                    # (→ REF DOC-INVERT-1) - invert light thumbnails.
                    if (self._doc_invert_wanted()
                            and self._pixbuf_mean_luma(pb) >= 90.0):
                        pb = self._invert_pixbuf(pb)
                    # → REF DOC-UPSCALE-1
                    scroll = self._scaled_image(pb, 1600, upscale=True,
                                                keep_height=True,
                                                max_upscale=1.0)
                    self._content.pack_start(scroll, False, False, 0)
                    shown = True
            except Exception as e:
                dbg("docs/_render_office_thumb: suppressed: %s" % e)
        # P4: only parse content.xml / word/document.xml if no thumbnail
        # was embedded or decoding the embedded thumbnail failed.
        if not shown and text is None:
            try:
                _t, text = self._office_package_data(path, want_text=True)
            except Exception:
                text = ""
        # Text only as a fallback preview if no thumbnail was embedded.
        if not shown and text and text.strip():
            # 0.9.1: via the shared TextView helper (previously
            # built identically inline).
            self._text_view(text, font="Monospace 9")
            shown = True
        if not shown:
            pack_hint(self._content, _("No embedded preview and no text "
                       "found – view the file via the open button."))
        if converting:
            pack_hint(self._content, _("Sharp preview is being created in "
                       "the background (LibreOffice) – one moment …"))

    # → REF DOC-DOC-14
    def _office_nozip_hint(self, converting):
        if converting:
            pack_hint(self._content, _("Sharp preview is being created in "
                       "the background (LibreOffice) – one moment …"))
        elif SOFFICE and HAVE_POPPLER:
            # F39: conversion ran but produced no result (broken
            # file) – do not retry endlessly.
            pack_hint(self._content, _("The sharp preview could not be "
                       "created – view the file via the open button."))
        else:
            pack_hint(self._content, _("No preview possible – install "
                       "LibreOffice (package libreoffice-core), then the "
                       "preview converts in sharp quality."))

    # → REF DOC-DOC-15
    def _office_package_data(self, path, want_text=True):
        with zipfile.ZipFile(path) as zf:
            names = set(zf.namelist())
            thumb = None
            for member in _OFFICE_THUMBS:
                if member in names:
                    # 0.9.2: read cap – a crafted DOCX
                    # could pack a giant thumbnail bomb.
                    try:
                        thumb = _zf_read_capped(zf, member,
                                                _OFFICE_THUMB_CAP)
                    except Exception:
                        thumb = None
                    break
            if thumb is not None and not want_text:
                return thumb, None
            return thumb, _extract_office_text(zf, names)

    # --- Office: sharp preview via LibreOffice ------------------------------

    _OFFICE_TIMEOUT_SEC = 45.0          # S8: hard timeout per soffice job
    _OFFICE_POLL_MS = 150               # S8: non-blocking child poll cadence
    _OFFICE_KILL_GRACE_SEC = 2.0        # S8: SIGTERM -> SIGKILL grace period

    @staticmethod
    def _soffice_profile_uri(profile_dir):
        # S8: isolated per-job UserInstallation URI so conversions never
        # collide with an open LibreOffice window or read/mutate the real
        # user profile.
        raw = os.fsencode(os.path.abspath(profile_dir))
        quoted = urllib.parse.quote_from_bytes(
            b"/" + raw.lstrip(b"/"), safe=b"/")
        return "file://%s" % quoted

    @classmethod
    def _soffice_argv(cls, path, outdir, profile_dir):
        return [
            SOFFICE,
            "-env:UserInstallation=%s"
            % cls._soffice_profile_uri(profile_dir),
            "--headless",
            "--invisible",
            "--nocrashreport",
            "--nodefault",
            "--nofirststartwizard",
            "--nologo",
            "--norestore",
            "--nolockcheck",
            "--convert-to", "pdf",
            "--outdir", outdir,
            os.path.abspath(path),
        ]

    @staticmethod
    def _kill_proc_group(proc, sig):
        try:
            os.killpg(proc.pid, sig)
        except Exception:
            try:
                if sig == signal.SIGKILL:
                    proc.kill()
                else:
                    proc.terminate()
            except Exception:
                pass

    def _spawn_soffice_job(self, path, prefix, done_cb):
        if not os.path.isfile(path):
            raise ValueError("not a regular file")
        tmpdir = tempfile.mkdtemp(prefix=prefix)
        profile_dir = os.path.join(tmpdir, "profile")
        out_pdf = os.path.join(
            tmpdir, os.path.splitext(os.path.basename(path))[0] + ".pdf")
        try:
            proc = subprocess.Popen(
                self._soffice_argv(path, tmpdir, profile_dir),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
                close_fds=True,
            )
        except Exception:
            shutil.rmtree(tmpdir, ignore_errors=True)
            raise
        deadline = time.monotonic() + self._OFFICE_TIMEOUT_SEC
        state = {"kill_at": None, "timed_out": False}

        def _poll():
            rc = proc.poll()
            if rc is not None:
                done_cb(proc.pid, rc, (path, tmpdir, out_pdf, state["timed_out"]))
                return False
            now = time.monotonic()
            destroyed = getattr(self, "_destroyed", False)
            if destroyed or now >= deadline:
                if state["kill_at"] is None:
                    state["timed_out"] = not destroyed
                    self._kill_proc_group(proc, signal.SIGTERM)
                    state["kill_at"] = now + self._OFFICE_KILL_GRACE_SEC
                elif now >= state["kill_at"]:
                    self._kill_proc_group(proc, signal.SIGKILL)
                    try:
                        proc.wait(timeout=1.0)
                    except Exception:
                        pass
                    done_cb(proc.pid, -signal.SIGKILL,
                            (path, tmpdir, out_pdf, state["timed_out"]))
                    return False
            return True

        GLib.timeout_add(self._OFFICE_POLL_MS, _poll)
        return proc.pid

    # → REF DOC-DOC-16
    def _office_cached_pdf(self, path):
        try:
            cache_pdf = office_cache_path(path)
            st_cache = os.stat(cache_pdf)
            if not stat.S_ISREG(st_cache.st_mode) or st_cache.st_size <= 0:
                return None
            st_src = os.stat(path)
            if st_cache.st_mtime >= st_src.st_mtime:
                return cache_pdf
        except FileNotFoundError:
            return None
        except Exception as e:
            dbg("docs/_office_cached_pdf: suppressed: %s" % e)
        return None

    # → REF DOC-DOC-17
    def _office_fail(self, path):
        self._office_failed.add(path)
        if len(self._office_failed) > 256:
            self._office_failed.clear()

    # → REF DOC-DOC-18
    def _office_start_job(self, path):
        if self._office_job is not None:
            return          # a conversion is already running
        if not SOFFICE or not HAVE_POPPLER:
            return
        if path in self._office_failed:
            return          # already failed – no endless retries
        self._office_job = path
        try:
            self._spawn_soffice_job(
                path, "previewer-office-", self._office_job_done)
        except Exception as exc:
            dbg("LibreOffice conversion not started (%s): %s"
                % (path, exc))
            self._office_job = None

    # → REF DOC-DOC-19
    def _office_job_done(self, pid, status, data):
        path, tmpdir, out_pdf, timed_out = data
        self._office_job = None
        # 0.9.1: panel already torn down (window closed, tab gone) –
        # drop the result and just clean up the temp dir.
        if getattr(self, "_destroyed", False):
            shutil.rmtree(tmpdir, ignore_errors=True)
            return
        try:
            if not timed_out and os.path.exists(out_pdf):
                cache_ok = False
                try:
                    # P4: atomic cross-device publication into cache dir.
                    _office_cache_store(out_pdf, office_cache_path(path))
                    # F70: bound the cache right where it grows.
                    office_cache_evict()
                    cache_ok = True
                except Exception as exc:
                    dbg("Office cache write failed: %s"
                        % exc)
                if not cache_ok:
                    # → REF DOC-B4-1
                    self._office_fail(path)
                    if self._path == path:
                        try:
                            # Remove the transitional thumbnail with
                            # its hint – it would cover the sharp view.
                            self._clear_content()
                            self._render_pdf(out_pdf)
                        except Exception as exc:
                            dbg("Office PDF from temp dir not "
                                "displayable (%s): %s" % (path, exc))
                elif self._path == path:
                    self._render()   # show the sharp page view
            else:
                # Remember a failed/timed-out conversion – prevents an
                # endless loop of retry attempts.
                self._office_fail(path)
                if timed_out:
                    dbg("LibreOffice conversion timed out (%s)" % path)
                elif self._path == path:
                    dbg("LibreOffice conversion without result "
                        "(status %s) – thumbnail stays" % status)
                    dbg("Hint: LibreOffice component packages "
                        "installed? (writer/calc/impress)")
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)
        # If the current selection is waiting for its conversion,
        # start the next one right away (none is running anymore).
        try:
            cur = self._path
            if (cur and os.path.splitext(cur.lower())[1] in _OFFICE_EXTS
                    and cur not in self._office_failed
                    and self._office_cached_pdf(cur) is None
                    and self._office_job is None):
                self._office_start_job(cur)
        except Exception as e:
            dbg("docs/_office_job_done: suppressed: %s" % e)

    # → REF DOC-PRINT-1
    def _print_document(self, path):
        # F77: print button – the GTK print dialog opens for the
        # LibreOffice PDF of the office file: cached PDF first,
        # else ONE background conversion (isolated profile, S8).
        # F80/1.9.0: a PDF file prints directly – poppler only,
        # no LibreOffice hop.
        is_pdf = path.lower().endswith(".pdf")
        if not HAVE_POPPLER or (not is_pdf and not SOFFICE):
            dbg("docs/_print_document: no poppler/soffice")
            return
        if is_pdf:
            self._print_pdf(path, path)
            return
        pdf = self._office_cached_pdf(path)
        if pdf is not None:
            self._print_pdf(path, pdf)
            return
        if self._office_job is not None or self._print_job is not None:
            dbg("docs/_print_document: conversion busy")
            return
        self._print_job = path
        self._btn_print.set_sensitive(False)
        try:
            self._spawn_soffice_job(
                path, "previewer-print-", self._print_job_done)
        except Exception as exc:
            dbg("Print conversion not started (%s): %s" % (path, exc))
            self._print_job = None
            self._btn_print.set_sensitive(True)

    # → REF DOC-PRINT-1
    def _print_job_done(self, pid, status, data):
        path, tmpdir, out_pdf, timed_out = data
        self._print_job = None
        if not getattr(self, "_destroyed", False):
            self._btn_print.set_sensitive(True)
        try:
            if getattr(self, "_destroyed", False):
                return
            if timed_out or not os.path.exists(out_pdf):
                if timed_out:
                    dbg("Print conversion timed out: %s" % path)
                else:
                    dbg("Print conversion without result (status %s): %s"
                        % (status, path))
                if self._path == path:
                    pack_hint(self._content, _(
                        "Could not convert the document for printing."))
                return
            try:
                # Same cache as the preview – the sharp page view and
                # the print share one conversion per file version.
                _office_cache_store(out_pdf, office_cache_path(path))
                office_cache_evict()
            except Exception as exc:
                dbg("Print cache write failed: %s" % exc)
                if self._path == path:
                    self._print_pdf(path, out_pdf)
                return
            if self._path == path:
                self._print_pdf(path, office_cache_path(path))
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

    # → REF DOC-PRINT-1
    def _print_pdf(self, path, pdf):
        # F77: the GTK print dialog (PrintOperation); the pages
        # come from the Poppler document and render with
        # render_for_printing (print resolution), scaled onto the
        # paper. The dialog window is created by GTK itself – the
        # center_window rule does not apply to it.
        try:
            doc = Poppler.Document.new_from_file(
                GLib.filename_to_uri(pdf), None)
        except Exception as exc:
            dbg("Could not open the print PDF (%s): %s" % (pdf, exc))
            if self._path == path:
                pack_hint(self._content, _(
                    "Could not convert the document for printing."))
            return
        op = Gtk.PrintOperation()
        op.set_n_pages(doc.get_n_pages())
        op.set_job_name("nemo-previewer-ng – " + os.path.basename(path))
        op.connect("draw-page", self._print_draw_page, doc)
        # B23: the document carries its own page geometry – print it
        # 1:1. Paper size and orientation come from the first page,
        # margins stay 0 (the document already has its own); the
        # default printable area shrank the page into wide borders.
        try:
            w_pt, h_pt = doc.get_page(0).get_size()
            if w_pt > 0 and h_pt > 0:
                if w_pt > h_pt:
                    pw, ph = h_pt, w_pt
                    orient = Gtk.PageOrientation.LANDSCAPE
                else:
                    pw, ph = w_pt, h_pt
                    orient = Gtk.PageOrientation.PORTRAIT
                size = Gtk.PaperSize.new_custom(
                    "previewer-doc", os.path.basename(path),
                    pw, ph, Gtk.Unit.POINTS)
                ps = Gtk.PageSetup()
                ps.set_paper_size(size)
                ps.set_orientation(orient)
                ps.set_top_margin(0, Gtk.Unit.POINTS)
                ps.set_bottom_margin(0, Gtk.Unit.POINTS)
                ps.set_left_margin(0, Gtk.Unit.POINTS)
                ps.set_right_margin(0, Gtk.Unit.POINTS)
                op.set_default_page_setup(ps)
                op.set_property("print-settings", Gtk.PrintSettings())
                dbg("docs/_print_pdf: page setup %s, %.0f x %.0f pt,"
                    " margins 0" % (os.path.basename(path), w_pt, h_pt))
        except Exception as exc:
            dbg("docs/_print_pdf: page setup suppressed: %s" % exc)
        try:
            op.run(Gtk.PrintOperationAction.PRINT_DIALOG,
                   self.get_toplevel())
        except Exception as exc:
            dbg("Print dialog failed (%s): %s" % (path, exc))

    # → REF DOC-PRINT-1
    def _print_draw_page(self, operation, context, page_nr, doc):
        # F77: one Poppler page per print page – points on both
        # sides, so the uniform scale fits the paper. B23: with the
        # document page setup the scale is 1.0; the min() stays as
        # the fallback for mixed page sizes.
        page = doc.get_page(page_nr)
        cr = context.get_cairo_context()
        pw, ph = context.get_width(), context.get_height()
        doc_w, doc_h = page.get_size()
        if doc_w > 0 and doc_h > 0:
            cr.scale(min(pw / doc_w, ph / doc_h),
                     min(pw / doc_w, ph / doc_h))
        page.render_for_printing(cr)


PREVIEWER_VERSION = "1.28.2"
dbg("previewer_render_docs %s loaded (F31: PDF/office renderer; "
    "page caps and LibreOffice cache stay)"
    % PREVIEWER_VERSION)