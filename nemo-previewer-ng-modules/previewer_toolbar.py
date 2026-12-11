#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_toolbar.py – Version 1.28.2

Panel toolbar and settings window: action bar, preview toggle,
Ctrl+Alt+P shortcut and all preference widgets.
"""

import sys
import os
import shutil
import stat

import gi

gi.require_version('Gtk', '3.0')

from gi.repository import Gtk, GLib, Gio

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from previewer_util import (
    _,
    dbg,
    set_debug_log,
    pick_icon,
    pack_hint,
    DEFAULT_PREVIEW_MAX_WIDTH,
    CONF_INT_BOUNDS, CONF_FONT_SAMPLE_MAX_LEN,
    clamp_config_int,
    sanitize_config_enum,
    sanitize_font_sample_text,
    sanitize_archive_dir,
    TOGGLE_ACCEL_KEY, TOGGLE_ACCEL_MODS,
)
from previewer_render_docs import HAVE_POPPLER, SOFFICE, _OFFICE_EXTS
from previewer_render_text import HAVE_PANGOCAIRO, _PRINT_TEXT_EXTS

# F81: file types the archive button handles – office documents,
# PDF, EML and Markdown.
_ARCHIVE_EXTS = set(_OFFICE_EXTS) | {".pdf", ".eml", ".md", ".markdown"}
# P2: binary media/image/document/archive/font formats that cannot be
# kernel-executable ELF or shebang scripts – skip opening them on click.
_XBIT_SKIP_EXTS = frozenset(_OFFICE_EXTS) | frozenset((
    ".pdf", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".ico",
    ".tif", ".tiff", ".heic", ".heif", ".hif", ".avif", ".svg",
    ".mp3", ".flac", ".ogg", ".opus", ".m4a", ".wav", ".wma",
    ".mp4", ".mkv", ".webm", ".avi", ".mov", ".m4v", ".ogv",
    ".epub", ".fb2", ".mobi", ".prc", ".azw", ".azw3",
    ".ttf", ".otf", ".ttc", ".woff",
    ".deb", ".rpm", ".zip", ".gz", ".bz2", ".xz", ".7z", ".tar", ".rar",
    ".eml", ".md", ".markdown", ".html", ".htm", ".xhtml", ".css",
    ".json", ".xml", ".csv", ".tsv", ".vcf", ".ics", ".db", ".sqlite",
    ".sqlite3",
))


# =============================== Toolbar ====================================


# → REF TB-DOC-1
class PreviewToolbarMixin:

    def _build_toolbar(self, window):
        # --- F19: toolbar at the bottom of the preview column (0.11.0) ---
        # → REF TB-F19-1
        self._toolbar_sep = Gtk.Separator(
            orientation=Gtk.Orientation.HORIZONTAL)
        self.pack_start(self._toolbar_sep, False, False, 0)
        self._toolbar = Gtk.ActionBar()
        # F93 (1.24.1): the open button moved from the panel header
        # into the bottom toolbar – LEFTMOST position (user wish);
        # same icon, tooltip and handler as before.
        self._btn_open = Gtk.Button.new_from_icon_name(
            pick_icon(("document-edit-symbolic", "document-edit",
                       "edit-symbolic", "text-editor-symbolic"),
                      "document-open-symbolic"),
            Gtk.IconSize.BUTTON)
        self._btn_open.set_tooltip_text(
            _("Open with the default application"))
        self._btn_open.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_open.connect("clicked", self._on_open_clicked)
        self._toolbar.pack_start(self._btn_open)
        # F93: two run buttons for executable files – terminal run
        # (window stays open) and direct start; visibility lives in
        # _update_run_buttons (refreshed with the x-bit machinery).
        self._btn_run_term = Gtk.Button.new_from_icon_name(
            pick_icon(("utilities-terminal-symbolic",
                       "utilities-terminal"), "utilities-terminal"),
            Gtk.IconSize.BUTTON)
        self._btn_run_term.set_tooltip_text(_(
            "Run in a terminal window (stays open after exit)"))
        self._btn_run_term.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_run_term.set_no_show_all(True)
        self._btn_run_term.connect(
            "clicked", self._on_run_terminal_clicked)
        self._toolbar.pack_start(self._btn_run_term)
        self._btn_run = Gtk.Button.new_from_icon_name(
            pick_icon(("media-playback-start-symbolic",
                       "media-playback-start"),
                      "media-playback-start"),
            Gtk.IconSize.BUTTON)
        self._btn_run.set_tooltip_text(_("Run the program"))
        self._btn_run.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_run.set_no_show_all(True)
        self._btn_run.connect("clicked", self._on_run_clicked)
        self._toolbar.pack_start(self._btn_run)
        # F74 (x-bit): owner execute-bit toggle right of the run
        # buttons; visibility and red state live in _update_xbit_button.
        self._btn_xbit = Gtk.Button.new_from_icon_name(
            pick_icon(("gtk-execute", "system-run-symbolic",
                       "system-run"), "system-run"),
            Gtk.IconSize.BUTTON)
        self._btn_xbit.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_xbit.set_no_show_all(True)
        self._btn_xbit.connect("clicked", self._on_xbit_clicked)
        self._toolbar.pack_start(self._btn_xbit)
        try:
            css = Gtk.CssProvider()
            css.load_from_data(
                b"button.pvw-xbit-set { background: rgba(246,97,81,0.45); }")
            self._btn_xbit.get_style_context().add_provider(
                css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        except Exception as e:
            dbg("toolbar/_build_toolbar xbit css: suppressed: %s" % e)
        # F77: print button for office documents – opens the GTK
        # print dialog for the LibreOffice PDF of the file.
        self._btn_print = Gtk.Button.new_from_icon_name(
            "document-print-symbolic", Gtk.IconSize.BUTTON)
        self._btn_print.set_tooltip_text(_("Print document"))
        self._btn_print.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_print.set_no_show_all(True)
        self._btn_print.connect("clicked", self._on_print_clicked)
        self._toolbar.pack_start(self._btn_print)
        # F81: archive button – moves the previewed file to the
        # archive folder chosen in the settings; the icon prefers
        # an archive-specific symbolic name and falls back to the
        # standard list-add-symbolic (never a colored icon).
        self._btn_archive = Gtk.Button.new_from_icon_name(
            self._archive_icon_name(), Gtk.IconSize.BUTTON)
        self._btn_archive.set_tooltip_text(
            _("Move file to archive folder"))
        self._btn_archive.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_archive.set_no_show_all(True)
        self._btn_archive.connect("clicked", self._on_archive_clicked)
        self._toolbar.pack_start(self._btn_archive)
        self._btn_settings = Gtk.Button.new_from_icon_name(
            "preferences-system-symbolic", Gtk.IconSize.BUTTON)
        self._btn_settings.set_tooltip_text(_("Settings"))
        self._btn_settings.set_relief(Gtk.ReliefStyle.NONE)
        self._btn_settings.connect("clicked", self._on_settings_clicked)
        self._toolbar.pack_end(self._btn_settings)
        self.pack_start(self._toolbar, False, False, 0)
        # → REF TB-CSS-1
        try:
            css = Gtk.CssProvider()
            css.load_from_data(
                b"actionbar { padding-top: 3px; padding-bottom: 4px; }")
            self._toolbar.get_style_context().add_provider(
                css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        except Exception as e:
            dbg("toolbar/_build_toolbar: suppressed: %s" % e)

        # keyboard shortcut to unhide the panel
        try:
            accel = Gtk.AccelGroup()
            window.add_accel_group(accel)
            accel.connect(TOGGLE_ACCEL_KEY, TOGGLE_ACCEL_MODS,
                          Gtk.AccelFlags.VISIBLE, self._on_toggle_accel)
        except Exception as e:
            dbg("toolbar/_build_toolbar: suppressed: %s" % e)

    # → REF TB-DOC-2
    def _on_settings_clicked(self, button):
        self._open_settings_aux()

    # → REF TB-DOC-3
    def _open_settings_aux(self):
        # F66 part 1: same frames and distances as the former
        # settings window, but in the aux column (→ REF PAN-AUX-1).
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
        box.set_border_width(12)
        box.pack_start(self._settings_frame_general(), False, False, 0)
        box.pack_start(self._settings_frame_text(), False, False, 0)
        box.pack_start(self._settings_frame_docs(), False, False, 0)
        box.pack_start(self._settings_frame_fonts(), False, False, 0)
        box.pack_start(self._settings_frame_archive(), False, False, 0)
        self._open_aux("settings", _("Nemo Previewer NG – Settings"), box,
                       trigger=self._btn_settings)

    # → REF TB-FRAME-1
    def _settings_frame(self, title):
        # F91: uniform settings fieldset - bold label; the 8 px
        # padding belongs on the inner box, never on the frame.
        frame = Gtk.Frame(label=_(title))
        lw = frame.get_label_widget()
        if lw is not None:
            lw.set_markup("<b>" + GLib.markup_escape_text(
                _(title)) + "</b>")
        return frame

    # → REF TB-DOC-4
    def _settings_frame_general(self):
        frame = self._settings_frame("General")
        fbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        fbox.set_border_width(8)
        frame.add(fbox)

        chk = Gtk.CheckButton(label=_("Show preview side panel at launch"))
        chk.set_tooltip_text(
            _("Uncheck to keep the preview side panel hidden after "
              "Nemo starts (Ctrl+Alt+P shows it again at any time)"))
        chk.set_active(self._conf_show_at_start)
        chk.connect("toggled", self._on_show_at_start_toggled)
        fbox.pack_start(chk, False, False, 0)

        # F48: folder contents list on/off – default on; off shows the
        # plain folder icon with file info (→ REF PAN-FOLDER-2).
        chk = Gtk.CheckButton(
            label=_("Show folder contents in the preview"))
        chk.set_tooltip_text(
            _("Uncheck to show only the plain folder icon with file "
              "info instead of the contents list"))
        chk.set_active(self._conf_folder_contents)
        chk.connect("toggled", self._on_folder_contents_toggled)
        fbox.pack_start(chk, False, False, 0)

        # F65: debug logging – mirrors dbg into the log file under
        # XDG_STATE_HOME (env var NEMO_PREVIEWER_NG_DEBUG always wins).
        chk = Gtk.CheckButton(
            label=_("Debug logging (write log file)"))
        chk.set_tooltip_text(
            _("Mirror the debug output into "
              "~/.local/state/nemo-previewer-ng/previewer.log – rotates "
              "at 512 KB, keeps one backup; NEMO_PREVIEWER_NG_DEBUG=1 "
              "switches it on without any setting"))
        chk.set_active(self._conf_debug_log)
        chk.connect("toggled", self._on_debug_log_toggled)
        fbox.pack_start(chk, False, False, 0)

        # F69: info table font size as a spin – metadata tables in
        # the preview and in the "more" windows.
        mrow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        mrow.pack_start(Gtk.Label(label=_("Info table font size (px)")),
                        False, False, 0)
        meta_lo, meta_hi = CONF_INT_BOUNDS["meta_font_size"]
        adj = Gtk.Adjustment(value=self._conf_meta_font_size,
                             lower=meta_lo, upper=meta_hi, step_increment=1,
                             page_increment=2)
        self._settings_metasize_spin = Gtk.SpinButton.new(adj, 1.0, 0)
        self._settings_metasize_spin.set_tooltip_text(
            _("Font size of the info tables (file metadata in the "
              "preview and the tag windows) – 0 keeps the theme's "
              "normal size, applies immediately."))
        self._settings_metasize_spin.connect(
            "value-changed", self._on_meta_size_changed)
        mrow.pack_start(self._settings_metasize_spin, False, False, 0)
        fbox.pack_start(mrow, False, False, 0)

        # → REF TB-F12-1
        wrow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        lbl_width = Gtk.Label(label=_("Default width at launch"))
        lbl_width.set_halign(Gtk.Align.START)
        wrow.pack_start(lbl_width, False, False, 0)
        pw_lo, pw_hi = CONF_INT_BOUNDS["panel_width"]
        adj = Gtk.Adjustment(value=self._panel_width,
                             lower=pw_lo, upper=pw_hi,
                             step_increment=10, page_increment=50)
        self._settings_spin = Gtk.SpinButton.new(adj, 1.0, 0)
        self._settings_spin.set_value(self._panel_width)
        self._settings_spin.set_tooltip_text(
            _("Width of the preview side panel Nemo opens with at "
              "every start – dragging the divider applies only to "
              "the current session"))
        self._settings_spin.connect("value-changed",
                                    self._on_start_width_changed)
        wrow.pack_start(self._settings_spin, False, False, 0)
        fbox.pack_start(wrow, False, False, 0)

        # F90: default width of the secondary column – the column
        # that opens for the settings and the "more" views; manual
        # divider drags still win for the session (1.2.1).
        arow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        albl = Gtk.Label(label=_("Secondary column width (px)"))
        albl.set_halign(Gtk.Align.START)
        arow.pack_start(albl, False, False, 0)
        aw_lo, aw_hi = CONF_INT_BOUNDS["aux_width"]
        aadj = Gtk.Adjustment(value=self._conf_aux_width,
                              lower=aw_lo, upper=aw_hi,
                              step_increment=10, page_increment=50)
        self._settings_auxwidth_spin = Gtk.SpinButton.new(aadj, 1.0, 0)
        self._settings_auxwidth_spin.set_tooltip_text(
            _("Default width of the secondary column (the one that "
              "opens for the settings and the more views) – applies "
              "when the column opens; dragging the divider overrides "
              "it for the current session"))
        self._settings_auxwidth_spin.connect(
            "value-changed", self._on_aux_width_changed)
        arow.pack_start(self._settings_auxwidth_spin, False, False, 0)
        fbox.pack_start(arow, False, False, 0)

        # F94: maximum preview width – the divider cannot drag the
        # column past it; 0 keeps the column unlimited.
        mrow2 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                        spacing=8)
        mlbl = Gtk.Label(label=_("Maximum preview width (px)"))
        mlbl.set_halign(Gtk.Align.START)
        mrow2.pack_start(mlbl, False, False, 0)
        mw_lo, mw_hi = CONF_INT_BOUNDS["preview_max_width"]
        madj = Gtk.Adjustment(value=self._conf_preview_max_width,
                              lower=mw_lo, upper=mw_hi,
                              step_increment=10, page_increment=100)
        self._settings_maxwidth_spin = Gtk.SpinButton.new(madj, 1.0, 0)
        self._settings_maxwidth_spin.set_tooltip_text(
            _("Largest allowed width of the preview column – the "
              "divider cannot drag it wider; 0 means no limit. The "
              "arrow button in the header jumps to this width."))
        self._settings_maxwidth_spin.connect(
            "value-changed", self._on_max_width_changed)
        mrow2.pack_start(self._settings_maxwidth_spin, False, False, 0)
        fbox.pack_start(mrow2, False, False, 0)
        return frame

    # → REF TB-DOC-5
    def _settings_frame_text(self):
        frame = self._settings_frame("Text files")
        fbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        fbox.set_border_width(8)
        frame.add(fbox)

        ln = Gtk.CheckButton(
            label=_("Show line numbers (not copyable)"))
        ln.set_tooltip_text(
            _("Line numbers in the left margin of the text preview. "
              "The numbers are drawn outside the text – only the "
              "text itself is selected and copied."))
        ln.set_active(self._conf_text_linenumbers)
        ln.connect("toggled", self._on_linenumbers_toggled)
        fbox.pack_start(ln, False, False, 0)
        # F44: syntax highlighting as a switch – default on, saved
        # immediately and applied live.
        syn = Gtk.CheckButton(
            label=_("Syntax highlighting in source code files"))
        syn.set_tooltip_text(
            _("Colour source code (.py, .sh, .c …) in the text preview – "
              "requires the optional package gir1.2-gtksource-4; "
              "when unchecked, the plain text always shows."))
        syn.set_active(self._conf_text_syntax)
        syn.connect("toggled", self._on_syntax_toggled)
        fbox.pack_start(syn, False, False, 0)
        # F25: extra line spacing as a spin – 0 is the normal line
        # height, applies immediately to the text preview.
        srow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        srow.pack_start(Gtk.Label(label=_("Line spacing (px)")),
                        False, False, 0)
        ls_lo, ls_hi = CONF_INT_BOUNDS["text_line_spacing"]
        adj = Gtk.Adjustment(value=self._conf_text_line_spacing,
                             lower=ls_lo, upper=ls_hi, step_increment=1,
                             page_increment=2)
        self._settings_spacing_spin = Gtk.SpinButton.new(adj, 1.0, 0)
        self._settings_spacing_spin.set_tooltip_text(
            _("Extra space between the lines of a text preview – 0 is "
              "the normal line height, applies immediately."))
        self._settings_spacing_spin.connect(
            "value-changed", self._on_line_spacing_changed)
        srow.pack_start(self._settings_spacing_spin, False, False, 0)
        fbox.pack_start(srow, False, False, 0)
        # F69: text preview font size as a spin – 0 keeps the theme
        # size; the CSS rule applies it live.
        trow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        trow.pack_start(Gtk.Label(label=_("Preview font size (px)")),
                        False, False, 0)
        ts_lo, ts_hi = CONF_INT_BOUNDS["text_font_size"]
        adj = Gtk.Adjustment(value=self._conf_text_font_size,
                             lower=ts_lo, upper=ts_hi, step_increment=1,
                             page_increment=2)
        self._settings_textsize_spin = Gtk.SpinButton.new(adj, 1.0, 0)
        self._settings_textsize_spin.set_tooltip_text(
            _("Font size of the text previews (plain text, Markdown, "
              "source code) – 0 keeps the theme's normal size, "
              "applies immediately."))
        self._settings_textsize_spin.connect(
            "value-changed", self._on_text_size_changed)
        trow.pack_start(self._settings_textsize_spin, False, False, 0)
        fbox.pack_start(trow, False, False, 0)
        # F87: Mermaid diagrams - opt-in; JavaScript in the Markdown
        # webview stays off unless this is checked (the vendor file
        # vendor/mermaid.min.js ships with the extension).
        mer = Gtk.CheckButton(
            label=_("Render Mermaid diagrams (JavaScript)"))
        mer.set_tooltip_text(
            _("Render mermaid code blocks in the Markdown preview "
              "as diagrams - loads the bundled mermaid.min.js from "
              "the extension folder (previewer-res: scheme, strict "
              "content security policy); when unchecked, the "
              "diagram source stays an ordinary code block. Applies "
              "to the preview and to the print."))
        mer.set_active(self._conf_mermaid_render)
        mer.connect("toggled", self._on_mermaid_toggled)
        fbox.pack_start(mer, False, False, 0)
        # F89: MathJax formulas - opt-in like Mermaid; the vendor
        # files (mathjax-config.js, mathjax-tex-svg.js) ship with
        # the extension and ride the same previewer-res: scheme.
        mx = Gtk.CheckButton(
            label=_("Render formulas (MathJax)"))
        mx.set_tooltip_text(
            _("Render TeX formulas in the Markdown preview ($...$, "
              "$$...$$) - loads the bundled MathJax from the "
              "extension folder (previewer-res: scheme, strict "
              "content security policy); when unchecked, the "
              "formulas stay plain text. Applies to the preview "
              "and to the print."))
        mx.set_active(self._conf_mathjax_render)
        mx.connect("toggled", self._on_mathjax_toggled)
        fbox.pack_start(mx, False, False, 0)
        # F87: print margins - ONE value for all four sides, used by
        # the text print paths (Markdown, e-mail, plain text); the
        # office/PDF print keeps the document's own layout.
        mrow2 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                        spacing=8)
        mrow2.pack_start(Gtk.Label(label=_("Print margins (mm)")),
                         False, False, 0)
        pm_lo, pm_hi = CONF_INT_BOUNDS["print_margin_mm"]
        madj = Gtk.Adjustment(value=self._conf_print_margin_mm,
                              lower=pm_lo, upper=pm_hi, step_increment=1,
                              page_increment=5)
        self._settings_margin_spin = Gtk.SpinButton.new(madj, 1.0, 0)
        self._settings_margin_spin.set_tooltip_text(
            _("Page margins for printing Markdown, e-mail and plain "
              "text - one value for all four sides (3-50 mm); the "
              "PDF and Office print always uses the document's own "
              "layout."))
        self._settings_margin_spin.connect(
            "value-changed", self._on_print_margin_changed)
        mrow2.pack_start(self._settings_margin_spin, False, False, 0)
        fbox.pack_start(mrow2, False, False, 0)
        return frame

    # → REF TB-DOC-6
    def _settings_frame_docs(self):
        frame = self._settings_frame("Documents (PDF and Office)")
        fbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=8)
        fbox.set_border_width(8)
        frame.add(fbox)

        lim = Gtk.CheckButton(
            label=_("Limit preview pages (performance)"))
        lim.set_tooltip_text(
            _("Uncheck to display PDF and Office documents completely "
              "without a limit – with very large documents this "
              "costs more memory and time."))
        lim.set_active(self._conf_doc_page_limit)
        lim.connect("toggled", self._on_doc_limit_toggled)
        fbox.pack_start(lim, False, False, 0)

        prow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        lbl_pages = Gtk.Label(label=_("Maximum number of pages"))
        lbl_pages.set_halign(Gtk.Align.START)
        prow.pack_start(lbl_pages, False, False, 0)
        dp_lo, dp_hi = CONF_INT_BOUNDS["doc_max_pages"]
        padj = Gtk.Adjustment(value=self._conf_doc_max_pages,
                              lower=dp_lo, upper=dp_hi,
                              step_increment=1, page_increment=10)
        self._settings_pages_spin = Gtk.SpinButton.new(padj, 1.0, 0)
        self._settings_pages_spin.set_value(self._conf_doc_max_pages)
        self._settings_pages_spin.set_sensitive(self._conf_doc_page_limit)
        self._settings_pages_spin.set_tooltip_text(
            _("Number of pages that PDF and Office previews show at "
              "most – applies live, also to the document currently "
              "displayed."))
        self._settings_pages_spin.connect(
            "value-changed", self._on_doc_max_pages_changed)
        prow.pack_start(self._settings_pages_spin, False, False, 0)
        fbox.pack_start(prow, False, False, 0)
        # F92/B5: dark-mode mode for documents (→ REF TB-DOC-6).
        irow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        ilab = Gtk.Label(label=_("Dark mode for documents"), xalign=0.0)
        irow.pack_start(ilab, False, False, 0)
        self._settings_doc_invert_combo = Gtk.ComboBoxText()
        for val, text in (("auto", _("Auto (dark theme)")),
                          ("always", _("Always")),
                          ("never", _("Never"))):
            self._settings_doc_invert_combo.append(val, text)
        mode = getattr(self, "_conf_doc_invert", "auto")
        if mode not in ("auto", "always", "never"):
            mode = "auto"
        self._settings_doc_invert_combo.set_active_id(mode)
        self._settings_doc_invert_combo.set_tooltip_text(
            _("Invert light PDF and Office pages in a dark theme"))
        self._settings_doc_invert_combo.connect(
            "changed", self._on_doc_invert_changed)
        irow.pack_end(self._settings_doc_invert_combo, False, False, 0)
        fbox.pack_start(irow, False, False, 0)
        return frame

    # → REF TB-DOC-7
    def _settings_frame_fonts(self):
        frame = self._settings_frame("Fonts")
        frow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        frow.set_border_width(8)
        frame.add(frow)
        flabel = Gtk.Label(label=_("Waterfall sample text"))
        flabel.set_halign(Gtk.Align.START)
        frow.pack_start(flabel, False, False, 0)
        self._settings_font_entry = Gtk.Entry()
        self._settings_font_entry.set_max_length(CONF_FONT_SAMPLE_MAX_LEN)
        self._settings_font_entry.set_text(self._conf_font_sample_text)
        self._settings_font_entry.set_tooltip_text(
            _("Text for the font preview – applies live to the font "
              "currently displayed. Empty text stays unsaved."))
        self._settings_font_entry.connect(
            "changed", self._on_font_sample_changed)
        frow.pack_start(self._settings_font_entry, True, True, 0)
        return frame

    # → REF TB-ARCHIVE-2
    def _settings_frame_archive(self):
        frame = self._settings_frame("Archive")
        frow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                       spacing=8)
        frow.set_border_width(8)
        frame.add(frow)
        alabel = Gtk.Label(label=_("Archive folder"))
        alabel.set_halign(Gtk.Align.START)
        frow.pack_start(alabel, False, False, 0)
        self._settings_archive_chooser = Gtk.FileChooserButton.new(
            _("Archive folder"), Gtk.FileChooserAction.SELECT_FOLDER)
        self._settings_archive_chooser.set_tooltip_text(
            _("Folder that the archive button moves files to – for "
              "example a Paperless \"consume\" directory."))
        if self._conf_archive_dir and os.path.isdir(self._conf_archive_dir):
            self._settings_archive_chooser.set_filename(
                self._conf_archive_dir)
        self._settings_archive_chooser.connect(
            "file-set", self._on_archive_dir_set)
        frow.pack_start(self._settings_archive_chooser, True, True, 0)
        return frame

    def _on_archive_dir_set(self, chooser):
        # Save immediately – no separate save button needed.
        folder = sanitize_archive_dir(chooser.get_filename() or "")
        if folder == self._conf_archive_dir:
            return
        self._conf_archive_dir = folder
        self._config_save()

    def _on_show_at_start_toggled(self, chk):
        # Save immediately – no separate save button needed.
        self._conf_show_at_start = chk.get_active()
        self._config_save()

    # → REF TB-DOC-16
    def _on_debug_log_toggled(self, chk):
        # F65: save immediately, then switch the util flag live and
        # refresh the header dot; the env var stays stronger.
        self._conf_debug_log = chk.get_active()
        self._config_save()
        set_debug_log(chk.get_active())
        self._update_rec_dot()
        dbg("settings: debug logging toggle -> %s" % chk.get_active())

    # → REF TB-DOC-8
    def _on_folder_contents_toggled(self, chk):
        self._conf_folder_contents = chk.get_active()
        self._config_save()
        if self._path and os.path.isdir(self._path):
            self._render()

    # → REF TB-DOC-9
    def _on_font_sample_changed(self, entry):
        t = sanitize_font_sample_text(entry.get_text(), "")
        if t and t != self._conf_font_sample_text:
            self._conf_font_sample_text = t
            self._config_save()
            if self._path and os.path.splitext(
                    self._path.lower())[1] in (".ttf", ".otf", ".ttc",
                                                ".woff"):
                self._render()

    # → REF TB-DOC-10
    def _on_linenumbers_toggled(self, chk):
        self._conf_text_linenumbers = chk.get_active()
        self._config_save()
        if self._last_textish and self._path:
            self._render()

    # → REF TB-DOC-17
    def _on_line_spacing_changed(self, spin):
        # F25: the value lands in memory at once; saving and the
        # re-render wait for the spin to go QUIET (400 ms).
        if getattr(self, "_destroyed", False):
            return
        value = clamp_config_int(
            "text_line_spacing", spin.get_value(),
            self._conf_text_line_spacing)
        if value == self._conf_text_line_spacing:
            return
        self._conf_text_line_spacing = value
        if self._spacing_render_id is not None:
            try:
                GLib.source_remove(self._spacing_render_id)
            except Exception as e:
                dbg("toolbar/_on_line_spacing_changed: suppressed: %s" % e)
            self._spacing_render_id = None
        self._spacing_render_id = GLib.timeout_add(
            400, self._on_line_spacing_quiet)

    # → REF TB-DOC-17
    def _on_line_spacing_quiet(self):
        # F25/B1: fires once after the spin is quiet – one config
        # write and ONE re-render of the open text preview.
        self._spacing_render_id = None
        if getattr(self, "_destroyed", False):
            return False
        self._config_save()
        if self._last_textish and self._path:
            self._render()
        return False

    # → REF TB-DOC-18
    def _on_text_size_changed(self, spin):
        # B12 (1.3.2): the text size also rides IN the font
        # descriptions of explicit fonts – the CSS reload alone no
        # longer restyles the open text preview. F25 pattern:
        # render once after the spin went QUIET (400 ms).
        if getattr(self, "_destroyed", False):
            return
        value = clamp_config_int(
            "text_font_size", spin.get_value(),
            self._conf_text_font_size)
        if value == self._conf_text_font_size:
            return
        self._conf_text_font_size = value
        if self._textsize_render_id is not None:
            try:
                GLib.source_remove(self._textsize_render_id)
            except Exception as e:
                dbg("toolbar/_on_text_size_changed: suppressed: %s" % e)
            self._textsize_render_id = None
        self._textsize_render_id = GLib.timeout_add(
            400, self._on_text_size_quiet)

    # → REF TB-DOC-23
    def _on_mermaid_toggled(self, chk):
        # F87: persist the opt-in and re-render the current text
        # preview so the toggle applies live (same pattern as the
        # syntax highlighting switch).
        self._conf_mermaid_render = chk.get_active()
        self._config_save()
        if self._last_textish and self._path:
            self._render()

    # → REF TB-DOC-23
    def _on_mathjax_toggled(self, chk):
        # F89: persist the opt-in and re-render the current text
        # preview so the toggle applies live (same pattern as the
        # mermaid switch).
        self._conf_mathjax_render = chk.get_active()
        self._config_save()
        if self._last_textish and self._path:
            self._render()

    # → REF TB-DOC-23
    def _on_print_margin_changed(self, spin):
        # F87: persist the margin; it takes effect on the NEXT print
        # (the page setup is built per print job), no re-render
        # needed.
        value = clamp_config_int(
            "print_margin_mm", spin.get_value(),
            self._conf_print_margin_mm)
        if value == self._conf_print_margin_mm:
            return
        self._conf_print_margin_mm = value
        self._config_save()

    # → REF TB-DOC-18
    def _on_text_size_quiet(self):
        # B12/B1: fires once after the spin is quiet – one config
        # write and ONE re-render of the open text preview.
        self._textsize_render_id = None
        if getattr(self, "_destroyed", False):
            return False
        self._config_save()
        if self._last_textish and self._path:
            self._render()
        return False

    def _on_meta_size_changed(self, spin):
        # F69: save only – the reloaded CSS rule restyles the
        # open info tables live (no re-render needed).
        value = clamp_config_int(
            "meta_font_size", spin.get_value(),
            self._conf_meta_font_size)
        if value == self._conf_meta_font_size:
            return
        self._conf_meta_font_size = value
        self._config_save()

    # → REF TB-DOC-11
    def _on_syntax_toggled(self, chk):
        self._conf_text_syntax = chk.get_active()
        self._config_save()
        if self._last_textish and self._path:
            self._render()

    # → REF TB-DOC-12
    def _on_doc_limit_toggled(self, chk):
        self._conf_doc_page_limit = chk.get_active()
        self._config_save()
        if self._settings_pages_spin is not None:
            self._settings_pages_spin.set_sensitive(chk.get_active())
        self._rerender_docs()

    # → REF TB-DOC-13
    def _on_doc_max_pages_changed(self, spin):
        try:
            value = clamp_config_int(
                "doc_max_pages", spin.get_value(),
                self._conf_doc_max_pages)
            if value == self._conf_doc_max_pages:
                return
            self._conf_doc_max_pages = value
            self._config_save()
            self._rerender_docs()
        except Exception as e:
            dbg("toolbar/_on_doc_max_pages_changed: suppressed: %s" % e)

    # → REF TB-DOC-24
    def _on_doc_invert_changed(self, combo):
        # F92: persist the dark-mode mode for documents and re-render.
        raw = combo.get_active_id()
        val = sanitize_config_enum("doc_invert", raw, self._conf_doc_invert)
        if val == self._conf_doc_invert:
            return
        self._conf_doc_invert = val
        self._config_save()
        self._rerender_docs()

    # → REF TB-DOC-14
    def _rerender_docs(self):
        if self._last_docview and self._path:
            self._render()

    # → REF TB-DOC-15
    def _on_start_width_changed(self, spin):
        try:
            value = clamp_config_int(
                "panel_width", spin.get_value(), self._panel_width)
            if value == self._panel_width:
                return
            self._panel_width = value
            self._config_save()
            self._apply_panel_width_live()
            # F96: the configured width moved – the stateful
            # header arrow may flip (panel mixin shares self).
            self._update_maxw_button()
        except Exception as e:
            dbg("toolbar/_on_start_width_changed: suppressed: %s" % e)

    def _on_aux_width_changed(self, spin):
        # F90: persist the secondary column default width; it
        # applies on the NEXT open of the column – manual divider
        # drags still win for the session (1.2.1).
        try:
            value = clamp_config_int(
                "aux_width", spin.get_value(), self._conf_aux_width)
            if value == self._conf_aux_width:
                return
            self._conf_aux_width = value
            self._config_save()
        except Exception as e:
            dbg("toolbar/_on_aux_width_changed: suppressed: %s" % e)

    # → REF TB-DOC-25
    def _on_max_width_changed(self, spin):
        # F94: stage the new value and wait briefly (350 ms) before
        # committing it, so typing digits like "7" -> "70" -> "700"
        # never triggers mid-typing size-allocate clamping or config
        # write storms.
        try:
            value = clamp_config_int(
                "preview_max_width", spin.get_value(),
                getattr(self, "_conf_preview_max_width",
                        DEFAULT_PREVIEW_MAX_WIDTH))
            cur_pending = getattr(
                self, "_pending_max_width",
                getattr(self, "_conf_preview_max_width",
                        DEFAULT_PREVIEW_MAX_WIDTH))
            if (value == cur_pending
                    and getattr(self, "_maxwidth_timer_id", None) is not None):
                return
            if (value == getattr(self, "_conf_preview_max_width",
                                 DEFAULT_PREVIEW_MAX_WIDTH)
                    and getattr(self, "_maxwidth_timer_id", None) is None):
                return
            if getattr(self, "_destroyed", False):
                return
            self._pending_max_width = value
            if getattr(self, "_maxwidth_timer_id", None) is not None:
                try:
                    GLib.source_remove(self._maxwidth_timer_id)
                except Exception as e:
                    dbg("toolbar/_on_max_width_changed: timer suppressed: %s"
                        % e)
                self._maxwidth_timer_id = None
            self._maxwidth_timer_id = GLib.timeout_add(
                350, self._on_max_width_quiet)
        except Exception as e:
            dbg("toolbar/_on_max_width_changed: suppressed: %s" % e)

    def _on_max_width_quiet(self):
        self._maxwidth_timer_id = None
        if getattr(self, "_destroyed", False):
            return False
        try:
            value = getattr(self, "_pending_max_width", None)
            if value is None:
                return False
            self._pending_max_width = None
            if value == getattr(self, "_conf_preview_max_width",
                                DEFAULT_PREVIEW_MAX_WIDTH):
                return False
            self._conf_preview_max_width = value
            self._config_save()
            self._apply_max_width()
            self._update_maxw_button()
        except Exception as e:
            dbg("toolbar/_on_max_width_quiet: suppressed: %s" % e)
        return False

    def _on_toggle_accel(self, group, accelerable, key, mods):
        # F66: the toggle hides the whole shell (column + aux),
        # never the panel alone.
        if self._aux_shell.get_visible():
            self._aux_shell.hide()
        else:
            self._aux_shell.show_all()
        return True

    # → REF TB-DOC-19
    def _xbit_probe(self, path):
        # F74/P1/P2: single non-blocking open + fstat + 4-byte read
        # returning (is_candidate, is_executable). Skips directories,
        # special files, and non-executable media/document/markup
        # extensions without touching disk.
        if not path:
            return False, False
        if (path == getattr(self, "_path", None)
                and getattr(self, "_last_is_reg", None) is False):
            return False, False
        ext = os.path.splitext(path.lower())[1]
        if ext in _XBIT_SKIP_EXTS:
            return False, False
        fd = -1
        try:
            open_flags = (os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
                          | getattr(os, "O_NOFOLLOW", 0))
            fd = os.open(path, open_flags)
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                return False, False
            head = os.read(fd, 4)
            is_cand = head.startswith(b"\x7fELF") or head.startswith(b"#!")
            return is_cand, (is_cand and bool(st.st_mode & 0o111))
        except Exception as e:
            dbg("toolbar/_xbit_probe: suppressed: %s" % e)
            return False, False
        finally:
            if fd >= 0:
                try:
                    os.close(fd)
                except OSError:
                    pass

    def _xbit_candidate(self, path):
        return self._xbit_probe(path)[0]

    @staticmethod
    def _xbit_add_mask(mode):
        # S8: only grant execute bits where the corresponding read bit
        # is already set (0600 -> 0700, 0640 -> 0750, 0644 -> 0755);
        # never expose private files as group/world-executable.
        mask = (mode & 0o444) >> 2
        return mask if mask else 0o100

    # → REF TB-DOC-20
    def _on_xbit_clicked(self, button):
        # F74/S8: remove all execute bits (u/g/o), or add execute bits
        # masked to existing read bits so private files stay private.
        path = self._path
        if not path:
            return
        fd = -1
        try:
            open_flags = (os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
                          | getattr(os, "O_NOFOLLOW", 0))
            fd = os.open(path, open_flags)
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                return
            mode = stat.S_IMODE(st.st_mode)
            if mode & 0o111:
                os.fchmod(fd, mode & ~0o111)
                dbg("toolbar/xbit: %s: x-bits removed (u/g/o)"
                    % os.path.basename(path))
            else:
                xmask = self._xbit_add_mask(mode)
                os.fchmod(fd, mode | xmask)
                dbg("toolbar/xbit: %s: x-bits set (mask 0%o)"
                    % (os.path.basename(path), xmask))
            self._update_xbit_button()
        except Exception as e:
            dbg("toolbar/_on_xbit_clicked: suppressed: %s" % e)
        finally:
            if fd >= 0:
                try:
                    os.close(fd)
                except OSError:
                    pass

    # → REF TB-DOC-21
    def _update_xbit_button(self):
        # F74/P1/P2: single refresh point (render/toggle/monitor):
        # visibility, tooltip, red state and the live file monitor.
        # Uses _xbit_probe() (one fstat, zero extra stat/open) and
        # passes executable state to _update_run_buttons.
        path = self._path
        on = False
        try:
            if path and len(self._names) == 1:
                is_cand, on = self._xbit_probe(path)
            else:
                is_cand = False
            if is_cand:
                self._btn_xbit.show()
                self._xbit_watch(path)
            else:
                self._btn_xbit.hide()
                self._xbit_watch(None)
        except Exception as e:
            self._btn_xbit.hide()
            dbg("toolbar/_update_xbit_button: suppressed: %s" % e)
        ctx = self._btn_xbit.get_style_context()
        if on:
            ctx.add_class("pvw-xbit-set")
            self._btn_xbit.set_tooltip_text(_(
                "Executable – click to remove the executable bit"))
        else:
            ctx.remove_class("pvw-xbit-set")
            self._btn_xbit.set_tooltip_text(_(
                "Make the file executable"))
        # F93: the run buttons share the same visibility domain and
        # the same file monitor – this keeps them in sync on every
        # render, chmod and toggle as well.
        self._update_run_buttons(on=on)

    # → REF TB-DOC-22
    def _xbit_watch(self, path):
        # F74/B1: one Gio file monitor on the previewed file – a
        # permission flip from outside refreshes the button live;
        # never arm a new monitor once teardown started.
        try:
            if getattr(self, "_xbit_mon", None) is not None:
                self._xbit_mon.cancel()
                self._xbit_mon = None
            if not path or getattr(self, "_destroyed", False):
                return
            mon = Gio.File.new_for_path(path).monitor_file(
                Gio.FileMonitorFlags.NONE, None)
            mon.connect("changed", self._on_xbit_file_changed)
            self._xbit_mon = mon
        except Exception as e:
            dbg("toolbar/_xbit_watch: suppressed: %s" % e)

    # → REF TB-DOC-22
    def _on_xbit_file_changed(self, mon, gfile, other, event):
        # F74/B1: inotify IN_ATTRIB path (permissions dialog) – skip if
        # the panel was already torn down; otherwise refresh safely.
        if getattr(self, "_destroyed", False):
            return
        self._update_xbit_button()

    # → REF TB-RUN-3
    def _update_run_buttons(self, on=None):
        # F93/P1: the two run buttons are visible exactly when a single
        # executable file is previewed (ELF/shebang + execute bit).
        if on is None:
            on = False
            try:
                path = self._path
                if path and len(self._names) == 1:
                    _is_cand, on = self._xbit_probe(path)
            except Exception as e:
                dbg("toolbar/_update_run_buttons: suppressed: %s" % e)
        if on:
            self._btn_run_term.show()
            self._btn_run.show()
        else:
            self._btn_run_term.hide()
            self._btn_run.hide()

    # → REF TB-RUN-1
    def _on_run_terminal_clicked(self, button):
        # F93/S8: run the program in a terminal window that stays open;
        # cwd and executable path are passed as positional parameters so
        # no untrusted path is ever interpolated into shell code.
        path = self._path
        if not path or not os.path.isfile(path):
            return
        abs_path = os.path.abspath(path)
        if not os.access(abs_path, os.X_OK):
            return
        cwd = os.path.dirname(abs_path) or "."
        script = (
            'cd -- "$1" || exit 1\n'
            '"$2"\n'
            's=$?\n'
            'echo\n'
            'echo "Exit status: $s"\n'
            'echo "Press Enter to close ..."\n'
            'read _\n'
        )
        argv = None
        term = ""
        for term, arg in (("x-terminal-emulator", "-e"),
                          ("gnome-terminal", "--"),
                          ("mate-terminal", "-x"),
                          ("xfce4-terminal", "-x"),
                          ("konsole", "-e"),
                          ("xterm", "-e"),
                          ("tilix", "-e")):
            exe = shutil.which(term)
            if exe:
                argv = [exe, arg, "/bin/bash", "-c", script,
                        "--", cwd, abs_path]
                break
        if argv is None:
            dbg("toolbar/run_terminal: no terminal emulator found")
            return
        try:
            pid = GLib.spawn_async(
                argv,
                working_directory=cwd,
                flags=GLib.SpawnFlags.DO_NOT_REAP_CHILD
                | GLib.SpawnFlags.STDOUT_TO_DEV_NULL
                | GLib.SpawnFlags.STDERR_TO_DEV_NULL)[0]
            GLib.child_watch_add(GLib.PRIORITY_DEFAULT, pid,
                                 lambda p, *_a: GLib.spawn_close_pid(p))
            dbg("toolbar/run_terminal: %s via %s (pid %s)"
                % (os.path.basename(abs_path), term, pid))
        except Exception as e:
            dbg("toolbar/_on_run_terminal_clicked: suppressed: %s" % e)

    # → REF TB-RUN-2
    def _on_run_clicked(self, button):
        # F93/S8: start the program directly (detached, no terminal,
        # no /bin/bash -c shell hop) with working_directory set natively.
        path = self._path
        if not path or not os.path.isfile(path):
            return
        abs_path = os.path.abspath(path)
        if not os.access(abs_path, os.X_OK):
            return
        cwd = os.path.dirname(abs_path) or "."
        try:
            pid = GLib.spawn_async(
                [abs_path],
                working_directory=cwd,
                flags=GLib.SpawnFlags.DO_NOT_REAP_CHILD
                | GLib.SpawnFlags.STDOUT_TO_DEV_NULL
                | GLib.SpawnFlags.STDERR_TO_DEV_NULL)[0]
            GLib.child_watch_add(GLib.PRIORITY_DEFAULT, pid,
                                 lambda p, *_a: GLib.spawn_close_pid(p))
            dbg("toolbar/run: %s (pid %s)"
                % (os.path.basename(abs_path), pid))
        except Exception as e:
            dbg("toolbar/_on_run_clicked: suppressed: %s" % e)

    # → REF TB-PRINT-1
    def _on_print_clicked(self, button):
        # F77: print the previewed office document – the docs
        # mixin converts/caches and runs the GTK print dialog.
        # F78: Markdown/EML print directly from the preview text.
        # F80: a PDF falls through to _print_document and prints
        # directly (poppler only).
        path = self._path
        if not path or not os.path.isfile(path):
            return
        ext = os.path.splitext(path.lower())[1]
        if ext in _PRINT_TEXT_EXTS:
            self._print_text_document(path)
        else:
            self._print_document(path)

    # → REF TB-PRINT-1
    def _update_print_button(self):
        # F77: same refresh points as the x-bit button – visible
        # only for a SINGLE office file (and only when the
        # conversion stack exists: soffice + poppler). F78: also
        # for a single Markdown/EML file (text print path, needs
        # PangoCairo instead of the office stack). F80: also for
        # a single PDF (direct poppler print, no office stack).
        on = False
        try:
            if self._path and len(self._names) == 1:
                ext = os.path.splitext(self._path.lower())[1]
                if ext in _OFFICE_EXTS and SOFFICE and HAVE_POPPLER:
                    on = True
                elif ext == ".pdf" and HAVE_POPPLER:
                    # F80: PDF prints directly (poppler only).
                    on = True
                elif ext in _PRINT_TEXT_EXTS and HAVE_PANGOCAIRO:
                    on = True
        except Exception as e:
            dbg("toolbar/_update_print_button: suppressed: %s" % e)
        if on:
            self._btn_print.show()
        else:
            self._btn_print.hide()

    def _archive_icon_name(self):
        # F81: archive-specific symbolic icon when the theme has
        # one, else the standard list-add-symbolic – has_icon only
        # matches real symbolic names, so no colored icon appears.
        theme = Gtk.IconTheme.get_default()
        for name in ("archive-insert-symbolic",
                     "add-files-to-archive-symbolic"):
            if theme.has_icon(name):
                return name
        return "list-add-symbolic"

    # → REF TB-ARCHIVE-1
    def _on_archive_clicked(self, button):
        # F81: move the previewed file to the configured archive
        # folder; without a folder the settings open instead.
        path = self._path
        if not path:
            return
        target = self._conf_archive_dir
        if not target or not os.path.isdir(target):
            dbg("toolbar/_on_archive_clicked: no archive folder set")
            self._open_settings_aux()
            return
        try:
            dest = self._archive_move_safe(path, target)
            dbg("toolbar/_on_archive_clicked: %s -> %s" % (path, dest))
            # The file is gone – clear the preview; Nemo drops the
            # row on its own via its file monitor.
            self.set_selection([], None)
        except Exception as e:
            dbg("toolbar/_on_archive_clicked: failed: %s" % e)
            try:
                self._clear_content()
                pack_hint(self._content,
                          _("Move to archive folder failed."))
                self._content.show_all()
            except Exception as e2:
                dbg("toolbar/_on_archive_clicked hint: suppressed: %s" % e2)

    def _archive_target_path(self, path, target_dir):
        # F81/S4: never overwrite existing files or dangling symlinks –
        # use lexists() and append a bounded numeric suffix.
        base = os.path.basename(path)
        if not base or base in (".", "..") or "/" in base or "\x00" in base:
            raise ValueError("invalid archive filename")
        dest = os.path.join(target_dir, base)
        if not os.path.lexists(dest):
            return dest
        root, ext = os.path.splitext(base)
        for n in range(2, 10002):
            cand = os.path.join(target_dir, "%s-%d%s" % (root, n, ext))
            if not os.path.lexists(cand):
                return cand
        raise FileExistsError("too many archive collisions")

    def _archive_move_safe(self, path, target_dir):
        # F81/S4: atomic, symlink-safe move that never follows a symlink
        # at dest and never overwrites an existing target.
        st = os.lstat(path)
        is_link = stat.S_ISLNK(st.st_mode)
        if not is_link and not stat.S_ISREG(st.st_mode):
            raise ValueError("only regular files or symlinks can be archived")
        link_target = os.readlink(path) if is_link else None
        for _attempt in range(64):
            dest = self._archive_target_path(path, target_dir)
            if is_link:
                try:
                    os.symlink(link_target, dest)
                except FileExistsError:
                    continue
                try:
                    os.unlink(path)
                except Exception:
                    try:
                        os.unlink(dest)
                    except OSError:
                        pass
                    raise
                return dest

            # Same-filesystem atomic move without overwrite (os.link
            # fails with FileExistsError on existing files or symlinks).
            try:
                os.link(path, dest)
                os.unlink(path)
                return dest
            except FileExistsError:
                continue
            except OSError:
                # Cross-filesystem or filesystem without hardlinks
                # (FAT/exFAT/SMB): copy via O_CREAT|O_EXCL|O_NOFOLLOW.
                pass

            src_fd = -1
            dst_fd = -1
            created = False
            try:
                src_flags = (os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
                             | getattr(os, "O_NOFOLLOW", 0))
                src_fd = os.open(path, src_flags)
                src_st = os.fstat(src_fd)
                if not stat.S_ISREG(src_st.st_mode):
                    raise ValueError("source is not a regular file")
                dst_flags = (os.O_WRONLY | os.O_CREAT | os.O_EXCL
                             | getattr(os, "O_NOFOLLOW", 0))
                try:
                    dst_fd = os.open(dest, dst_flags, 0o600)
                except FileExistsError:
                    continue
                created = True
                with os.fdopen(src_fd, "rb") as sfh:
                    src_fd = -1
                    with os.fdopen(dst_fd, "wb") as dfh:
                        dst_fd = -1
                        shutil.copyfileobj(sfh, dfh, 65536)
                        dfh.flush()
                try:
                    shutil.copystat(path, dest, follow_symlinks=False)
                except OSError:
                    pass
                os.unlink(path)
                return dest
            except Exception:
                if created:
                    try:
                        os.unlink(dest)
                    except OSError:
                        pass
                raise
            finally:
                for fd in (src_fd, dst_fd):
                    if fd >= 0:
                        try:
                            os.close(fd)
                        except OSError:
                            pass
        raise FileExistsError("could not allocate unique archive target")

    # → REF TB-ARCHIVE-1
    def _update_archive_button(self):
        # F81: same refresh points as the print button – visible
        # only for a SINGLE office/PDF/EML/Markdown file. Without
        # a configured folder the click opens the settings.
        on = False
        try:
            if self._path and len(self._names) == 1:
                ext = os.path.splitext(self._path.lower())[1]
                if ext in _ARCHIVE_EXTS:
                    on = True
        except Exception as e:
            dbg("toolbar/_update_archive_button: suppressed: %s" % e)
        if on:
            self._btn_archive.show()
        else:
            self._btn_archive.hide()


PREVIEWER_VERSION = "1.28.2"
dbg("previewer_toolbar %s loaded (F29: action bar, settings dialog, "
    "Ctrl+Alt+P shortcut as its own mixin)"
    % PREVIEWER_VERSION)