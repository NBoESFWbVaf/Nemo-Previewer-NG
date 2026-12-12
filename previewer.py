#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer.py – Version 1.28.5

Entry point and Nemo integration: injects the preview panel into
every Nemo window (single-pane and F3 dual-pane), loads the seven
modules from the nemo-previewer-ng-modules subfolder and enforces
the version lock.
"""

import sys
import traceback
import urllib.parse
import weakref

import gi

gi.require_version('Nemo', '3.0')
gi.require_version('Gtk', '3.0')
gi.require_version('Atk', '1.0')

from gi.repository import GObject, Nemo, Gtk, GLib, Atk

# Find sibling modules, however nemo-python loaded this file.
import os
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)
# 0.35.0: the seven modules live in the nemo-previewer-ng-modules
# subfolder, placed first on the import path (→ REF ENT-MODDIR-1).
_MODDIR = os.path.join(_HERE, "nemo-previewer-ng-modules")
if os.path.isdir(_MODDIR) and _MODDIR not in sys.path:
    sys.path.insert(0, _MODDIR)

from previewer_util import (
    _,
    dbg, diag, VERBOSE_DIAG, debug_log_active,
    walk, type_name,
    PANEL_WIDTH, POLL_MS,
    pick_icon,
    install_step_trace,
)
# F45: set the step trace right after the util import – module imports
# and every function then run under the hook (→ REF UT-TRACE-1).
install_step_trace()
# 0.35.0: confirm the module subfolder in the log (→ REF ENT-MODDIR-1).
dbg("Module dir: %s"
    % (_MODDIR if os.path.isdir(_MODDIR)
       else "(flat install)"))
from previewer_select import (
    find_view, find_views, find_active_view,
    view_slot, view_pane, is_pane_inactive, pane_side_for_view,
    is_nemo_view, is_widget_alive, is_widget_attached,
    widget_key, _widget_in_subtree,
    selection_signals, SelectionReader,
    _atk_children, _dump_widget_tree,
)
from previewer_panel import PreviewPanel

# PREVIEWER_VERSION must be identical in all eight modules; the entry
# point checks loaded modules and warns about outdated copies.
PREVIEWER_VERSION = "1.28.5"
import previewer_util
import previewer_select
import previewer_panel
import previewer_toolbar
import previewer_render_media
import previewer_render_docs
import previewer_render_text

for _mod in (previewer_util, previewer_select, previewer_panel,
             previewer_toolbar, previewer_render_media,
             previewer_render_docs, previewer_render_text):
    _ver = getattr(_mod, "PREVIEWER_VERSION", None)
    if _ver != PREVIEWER_VERSION:
        # Plain print – a version mismatch must stay visible even
        # with debug logging switched off.
        print("[previewer] WARNING: %s.py is version %r, expected %r – "
              "replace the old file with the current one!"
              % (_mod.__name__, _ver, PREVIEWER_VERSION))

# ============================== Provider ===================================

# Widget name used to identify our toggle buttons inside Nemo toolbars without
# storing strong references or custom Python attributes on Nemo C GObjects.
_TOGGLE_WIDGET_NAME = "previewer-toggle-btn"


def _on_toolbar_toggle_cb(btn, st_ref):
    st = st_ref()
    if st is not None:
        st._on_toolbar_toggle(btn)


# → REF ENT-DOC-1
class PanelState:

    def __init__(self, window):
        self.window = window
        self.panel = PreviewPanel(window)
        self.hpaned = Gtk.Paned.new(Gtk.Orientation.HORIZONTAL)
        self.dir_path = None
        # 1.28.4: NEVER hold strong Python references or custom Python
        # attributes on Nemo's transient widgets (NemoWindowPane,
        # NemoWindowSlot, NemoView, GtkToolbar, GtkTreeSelection, crowbar).
        # Keeping extra C refcounts or PyGObject toggle-refs prevented
        # gtk_container_remove() in nemo_window_close_pane() from disposing
        # a closed F3 pane, leaving zombie panes whose NULL window triggered
        # nemo_window_get_active_slot: assertion failed (NEMO_IS_WINDOW).
        self.view_key = 0
        self.tracked_view_keys = set()
        self.tracked_obj_keys = {}
        self.slot_dirs = {}
        self.pane_dirs = {}
        self.crowbar_dirs = {}
        self._cleanup_hooked = set()
        self.pane_side = None
        self._focus_hid = 0
        self.poll_id = 0
        self._refresh_idle_id = 0
        self._toolbar_idle_id = 0
        self.destroyed = False
        self.last_sel = None
        self.pos_pending = True
        self.none_dbg_at = 0
        self._a11y_dumps = 0
        self._syncing_toggle = False
        self.hpaned.connect("size-allocate", self._on_size_allocate)
        # F46 X (0.34.1): paint the Paned handle window – in light mode
        # the left edge otherwise showed black.
        self.hpaned.connect("draw", self._on_hpaned_draw)
        # P3: track shell visibility from creation so Ctrl+Alt+P works
        # even without a toolbar toggle button and refreshes immediately
        # when the panel is unhidden.
        self.panel.aux_shell.connect(
            "notify::visible", self._on_panel_visibility)
        # 1.28.0: instant Dual-Pane switch when focus moves between panes
        # (mouse click, F6, Tab); clicks inside the preview panel are ignored.
        try:
            self._focus_hid = self.window.connect(
                "set-focus", _on_window_focus, weakref.ref(self))
        except Exception as e:
            dbg("previewer/PanelState: set-focus connect suppressed: %s" % e)

    def get_active_view(self):
        """Resolve the currently active live NemoView on demand (zero ref retained)."""
        if self.destroyed or self.window is None:
            return None
        views = find_views(self.window)
        if not views:
            return None
        return find_active_view(
            self.window, views=views, current_view_key=self.view_key)

    def _find_toggle_in(self, host):
        """Return our live preview toggle button inside host, or None."""
        if host is None:
            return None
        try:
            if isinstance(host, Gtk.Widget) and host.in_destruction():
                return None
            children = host.get_children()
        except Exception:
            return None
        for child in children:
            try:
                if (child is not None
                        and not child.in_destruction()
                        and child.get_name() == _TOGGLE_WIDGET_NAME):
                    return child
            except Exception:
                continue
        return None

    def _all_live_toggles(self):
        """Return all live preview toggle buttons across HeaderBar / NemoToolbars."""
        if self.destroyed or self.window is None:
            return []
        toggles = []
        try:
            if self.window.in_destruction():
                return []
            bar = self.window.get_titlebar()
        except Exception:
            bar = None
        if isinstance(bar, Gtk.HeaderBar):
            btn = self._find_toggle_in(bar)
            if btn is not None:
                toggles.append(btn)
            return toggles
        for toolbar in self._find_target_toolbars():
            btn = self._find_toggle_in(toolbar)
            if btn is not None:
                toggles.append(btn)
        return toggles

    def _schedule_toolbar_sync(self):
        """Defer toolbar toggle installation/sync to idle (never mutate inside set-focus)."""
        if self.destroyed or self._toolbar_idle_id:
            return
        st_ref = weakref.ref(self)

        def _run():
            st = st_ref()
            if st is None:
                return False
            st._toolbar_idle_id = 0
            if not st.destroyed:
                st._install_toolbar_toggle()
            return False

        self._toolbar_idle_id = GLib.idle_add(_run)

    def _find_target_toolbars(self):
        """Return all live, attached Nemo main Gtk.Toolbar widgets in the window."""
        all_bars = []
        preferred = []
        if self.destroyed or self.window is None:
            return []
        try:
            if self.window.in_destruction():
                return []
        except Exception:
            return []
        aux_shell = getattr(self.panel, "aux_shell", None)
        # Iterative DFS (no recursive closure cycle that could pin GtkToolbar
        # references in a closure cell until cyclic GC runs).
        stack = [self.window]
        while stack:
            widget = stack.pop()
            if widget is None or widget is aux_shell:
                continue
            try:
                if isinstance(widget, Gtk.Widget) and widget.in_destruction():
                    continue
                if widget is not self.window and not is_widget_attached(widget):
                    continue
            except Exception:
                continue
            if isinstance(widget, Gtk.Toolbar):
                all_bars.append(widget)
                in_nemo_tb = False
                cur = widget
                steps = 0
                while cur is not None and steps < 8:
                    if type_name(cur) == "NemoToolbar":
                        in_nemo_tb = True
                        break
                    try:
                        cur = cur.get_parent()
                    except Exception:
                        break
                    steps += 1
                if in_nemo_tb or self._pos_after_view_buttons(widget) >= 0:
                    preferred.append(widget)
                continue
            if isinstance(widget, Gtk.Container):
                try:
                    children = widget.get_children()
                except Exception:
                    continue
                for child in reversed(children):
                    stack.append(child)
        return preferred if preferred else all_bars

    def _sync_single_toggle(self, btn):
        try:
            visible = bool(self.panel.aux_shell.get_visible())
            if not btn.in_destruction() and btn.get_active() != visible:
                self._syncing_toggle = True
                try:
                    btn.set_active(visible)
                finally:
                    self._syncing_toggle = False
        except Exception as e:
            dbg("previewer/_sync_single_toggle: suppressed: %s" % e)

    # → REF ENT-DOC-2
    def _install_toolbar_toggle(self):
        # Idempotent across single-pane and F3 Dual-Pane: every live
        # NemoToolbar (left & right pane) gets its own synced toggle button
        # so switching focus between panes never hides the icon (→ REF ENT-TOGGLE-1).
        if self.destroyed or self.window is None:
            return
        try:
            if self.window.in_destruction():
                return
        except Exception:
            return
        icon = pick_icon(("builder-view-right-pane-symbolic",
                          "view-right-pane", "sidebar-show-symbolic",
                          "sidebar-symbolic"), "pan-end-symbolic")
        # Route 1: title bar as GtkHeaderBar (CSD desktops) – add the
        # button at the far right via pack_end.
        try:
            bar = self.window.get_titlebar()
        except Exception:
            bar = None
        if isinstance(bar, Gtk.HeaderBar):
            try:
                if bar.in_destruction():
                    return
            except Exception:
                return
            existing = self._find_toggle_in(bar)
            if existing is not None:
                self._sync_single_toggle(existing)
                return
            btn = Gtk.ToggleButton()
            btn.set_image(Gtk.Image.new_from_icon_name(
                icon, Gtk.IconSize.BUTTON))
            btn.set_relief(Gtk.ReliefStyle.NONE)
            self._pack_toggle(btn, bar, icon, "title bar",
                              lambda b: bar.pack_end(b))
            return
        # Route 2: classic Nemo – each NemoWindowPane owns a NemoToolbar
        # wrapping a GtkToolbar; install a synced button in every live one.
        toolbars = self._find_target_toolbars()
        if not toolbars:
            return
        for toolbar in toolbars:
            existing = self._find_toggle_in(toolbar)
            if existing is not None:
                self._sync_single_toggle(existing)
                continue
            btn = Gtk.ToggleToolButton()
            btn.set_icon_name(icon)
            pos = self._pos_after_view_buttons(toolbar)
            self._pack_toggle(
                btn, toolbar, icon, "toolbar",
                lambda b, _tb=toolbar, _p=pos: _tb.insert(b, _p))

    # → REF ENT-DOC-3
    def _pack_toggle(self, btn, host, icon, where, pack):
        btn.set_name(_TOGGLE_WIDGET_NAME)
        btn.set_tooltip_text(_("Preview side panel (Ctrl+Alt+P)"))
        # F40: sync the initial state – notify::visible only fires on
        # change; set_active before connecting triggers nothing (→ REF ENT-TOGGLE-1).
        self._syncing_toggle = True
        try:
            btn.set_active(self.panel.aux_shell.get_visible())
        finally:
            self._syncing_toggle = False
        btn.connect("toggled", _on_toolbar_toggle_cb, weakref.ref(self))
        pack(btn)
        btn.show()
        dbg("Preview toggle placed in Nemo's %s (icon: %s)" % (where, icon))

    # → REF ENT-DOC-4
    def _find_first_widget(self, widget, pred):
        if widget is getattr(self.panel, "aux_shell", None):
            return None
        if pred(widget):
            return widget
        if isinstance(widget, Gtk.Container):
            for child in widget.get_children():
                found = self._find_first_widget(child, pred)
                if found is not None:
                    return found
        return None

    # → REF ENT-DOC-5
    def _pos_after_view_buttons(self, toolbar):
        pos = -1
        for item in toolbar.get_children():
            child = item.get_child()
            if child is not None and self._has_view_icon(child):
                pos = toolbar.get_item_index(item)
        return -1 if pos < 0 else pos + 1

    # → REF ENT-DOC-6
    def _has_view_icon(self, widget):
        if isinstance(widget, Gtk.Image):
            try:
                name = widget.get_icon_name()[0]
            except Exception:
                name = None
            if name and name.startswith("view-"):
                return True
        if isinstance(widget, Gtk.Container):
            for child in widget.get_children():
                if self._has_view_icon(child):
                    return True
        return False

    # → REF ENT-DOC-7
    def _on_toolbar_toggle(self, btn):
        if self.destroyed or self._syncing_toggle:
            return
        # F66: the toggle switches the whole shell (preview column
        # plus aux column), never the panel alone.
        if btn.get_active():
            self.panel.aux_shell.show_all()
        else:
            self.panel.aux_shell.hide()

    # → REF ENT-DOC-8
    def _on_panel_visibility(self, panel, prop):
        if self.destroyed:
            return
        try:
            visible = bool(panel.get_visible())
            self._syncing_toggle = True
            try:
                for btn in self._all_live_toggles():
                    try:
                        if not btn.in_destruction() and btn.get_active() != visible:
                            btn.set_active(visible)
                    except Exception:
                        pass
            finally:
                self._syncing_toggle = False
            if visible:
                # P3: selection polling pauses while hidden; catch up
                # immediately when the user shows the panel again.
                _refresh_soon(self)
        except Exception as e:
            dbg("previewer/_on_panel_visibility: suppressed: %s" % e)

    # → REF ENT-DOC-9
    def _on_hpaned_draw(self, paned, cr):
        if self.destroyed:
            return False
        try:
            self.panel._paint_background(paned, cr)
        except Exception as e:
            dbg("previewer/_on_hpaned_draw: suppressed: %s" % e)
        return False

    def _on_size_allocate(self, paned, alloc):
        if self.destroyed or not self.pos_pending:
            return
        # F12: start width from the config; without config the
        # default PANEL_WIDTH (350 px) applies – since 0.41.0 the
        # settings spin button value wins, not dragged widths.
        width = getattr(self.panel, "_panel_width", None) or PANEL_WIDTH
        if alloc.width > width + 200:
            paned.set_position(alloc.width - width)
            self.pos_pending = False


def _uri_to_dir(uri):
    try:
        path, _host = GLib.filename_from_uri(uri)
        return path
    except Exception:
        try:
            parsed = urllib.parse.urlparse(uri)
            return urllib.parse.unquote(parsed.path)
        except Exception:
            return None


def _on_keyed_widget_destroyed(widget, st_ref, bucket_name, key):
    """Purge an integer-keyed cache entry when its C widget is destroyed."""
    st = st_ref()
    if st is None:
        return
    getattr(st, bucket_name).pop(key, None)
    st._cleanup_hooked.discard((bucket_name, key))


def _hook_key_cleanup(st, widget, bucket_name, key):
    tag = (bucket_name, key)
    if not key or tag in st._cleanup_hooked:
        return
    try:
        widget.connect(
            "destroy", _on_keyed_widget_destroyed,
            weakref.ref(st), bucket_name, key)
        st._cleanup_hooked.add(tag)
    except Exception:
        pass


def _cache_slot_pane_dir(st, slot, pane, dir_path):
    """Cache dir_path by integer slot/pane keys (zero widget refs retained)."""
    if not dir_path or st.destroyed:
        return
    if slot is not None and is_widget_attached(slot):
        s_key = widget_key(slot)
        if s_key:
            st.slot_dirs[s_key] = dir_path
            _hook_key_cleanup(st, slot, "slot_dirs", s_key)
    if pane is not None and is_widget_attached(pane):
        p_key = widget_key(pane)
        if p_key:
            st.pane_dirs[p_key] = dir_path
            _hook_key_cleanup(st, pane, "pane_dirs", p_key)


def _register_crowbar_dir(st, crowbar, dir_path):
    """Associate a Nemo location crowbar's slot & pane keys with its folder path."""
    if not dir_path or st.destroyed or not is_widget_attached(crowbar):
        return 0, 0
    slot = view_slot(crowbar)
    pane = view_pane(crowbar)
    s_key = widget_key(slot) if slot is not None else 0
    p_key = widget_key(pane) if pane is not None else 0
    cb_key = widget_key(crowbar)
    if cb_key:
        st.crowbar_dirs[cb_key] = (s_key, p_key, dir_path)
        _hook_key_cleanup(st, crowbar, "crowbar_dirs", cb_key)
    _cache_slot_pane_dir(st, slot, pane, dir_path)
    return s_key, p_key


def _resolve_dir_for_view(st, view, live_count=None):
    """Resolve the folder path for a specific NemoView (supports Dual-Pane)."""
    if view is not None and is_widget_alive(view):
        slot = view_slot(view)
        s_key = widget_key(slot) if slot is not None else 0
        if s_key:
            d = st.slot_dirs.get(s_key)
            if d:
                return d
            for cb_s, _cb_p, d in reversed(list(st.crowbar_dirs.values())):
                if cb_s == s_key and d:
                    return d
        pane = view_pane(view)
        p_key = widget_key(pane) if pane is not None else 0
        if p_key:
            d = st.pane_dirs.get(p_key)
            if d:
                return d
            for _cb_s, cb_p, d in reversed(list(st.crowbar_dirs.values())):
                if cb_p == p_key and d:
                    return d
        # In Dual-Pane, never feed the OTHER pane's shared st.dir_path into
        # fallback readers when this view's folder is not yet known; let
        # vtable get_uri() or the pane's own crowbar supply it.
        if live_count is None:
            live_count = len(st.tracked_view_keys)
        if live_count >= 2:
            return None
    return st.dir_path


def _update_pane_side(st, active_view, views):
    if st.destroyed or st.window is None:
        return
    side = pane_side_for_view(active_view, views, window=st.window)
    if side != st.pane_side:
        st.pane_side = side
        setter = getattr(st.panel, "set_pane_indicator", None)
        if callable(setter):
            setter(side)


def _on_view_destroyed(view, st_ref, v_key):
    """Purge key state immediately when Nemo destroys a pane's NemoView (F3 close)."""
    st = st_ref()
    if st is None:
        return
    st.tracked_view_keys.discard(v_key)
    st.tracked_obj_keys.pop(v_key, None)
    if st.view_key == v_key:
        st.view_key = 0
    if not st.destroyed:
        # Defer UI/pane-indicator updates to idle; never touch Nemo widgets
        # synchronously inside a GTK destroy emission.
        _refresh_soon(st)


def _on_view_signal_cb(emitter, *args):
    st_ref, v_key, sig_name = args[-3], args[-2], args[-1]
    st = st_ref()
    if st is None or st.destroyed or st.window is None:
        return
    _handle_view_signal(st, emitter, sig_name, v_key)


def _handle_view_signal(st, emitter, sig_name, v_key):
    if st.destroyed or st.window is None:
        return
    try:
        if st.window.in_destruction():
            return
    except Exception:
        return
    views = find_views(st.window)
    target_view = None
    for v in views:
        if widget_key(v) == v_key:
            target_view = v
            break
    if target_view is None:
        return
    diag("Signal %s received (%s)" % (sig_name, type_name(emitter)))
    # In Dual-Pane (F3), promote the signaling view only if it holds focus
    # or is the sole pane without nemo-inactive-pane; background reloads in
    # the inactive pane never steal st.view_key.
    if len(views) <= 1:
        st.view_key = v_key
        _update_pane_side(st, target_view, views)
    else:
        try:
            focus = st.window.get_focus()
            if focus is not None and focus.in_destruction():
                focus = None
        except Exception:
            focus = None
        in_focus = (focus is not None and _widget_in_subtree(focus, target_view))
        promote = in_focus
        if not promote:
            active_by_css = [v for v in views if not is_pane_inactive(v)]
            if len(active_by_css) == 1 and active_by_css[0] is target_view:
                promote = True
        if promote and st.view_key != v_key:
            st.view_key = v_key
            _update_pane_side(st, target_view, views)
    _dump_a11y_once(st, target_view)
    _refresh_soon(st)


def _sync_tracked_views(st, views):
    """Keep selection signals connected to ALL live mapped NemoViews (zero refs held)."""
    live_views = [v for v in views if is_widget_alive(v)]
    live_keys = {widget_key(v) for v in live_views if widget_key(v)}
    for stale_key in list(st.tracked_view_keys):
        if stale_key not in live_keys:
            st.tracked_view_keys.discard(stale_key)
            st.tracked_obj_keys.pop(stale_key, None)
            if st.view_key == stale_key:
                st.view_key = 0
    added_any = False
    st_ref = weakref.ref(st)
    for v in live_views:
        v_key = widget_key(v)
        if not v_key:
            continue
        is_new = v_key not in st.tracked_view_keys
        if is_new:
            try:
                v.connect("destroy", _on_view_destroyed, st_ref, v_key)
            except Exception as e:
                dbg("previewer/_sync_tracked_views: destroy hook suppressed: %s" % e)
            st.tracked_view_keys.add(v_key)
            st.tracked_obj_keys[v_key] = set()
            added_any = True
        connected_keys = st.tracked_obj_keys.setdefault(v_key, set())
        if not connected_keys:
            try:
                _connect_view_signals(st, v, v_key, connected_keys)
            except Exception:
                traceback.print_exc()
    if added_any:
        # 1.28.4: defer toolbar sync to idle so opening an F3 pane never
        # mutates NemoToolbar re-entrantly.
        st._schedule_toolbar_sync()


def _enclosing_live_view(widget):
    """Walk parent pointers from widget up to an enclosing live NemoView."""
    cur = widget
    steps = 0
    while cur is not None and steps < 32:
        try:
            if isinstance(cur, Gtk.Widget) and cur.in_destruction():
                return None
        except Exception:
            return None
        if is_nemo_view(cur) and is_widget_alive(cur):
            return cur
        try:
            cur = cur.get_parent()
        except Exception:
            return None
        steps += 1
    return None


def _on_window_focus(window, focus_widget, st_ref):
    """React when focus moves between left and right F3 panes (no sync widget mutation)."""
    st = st_ref()
    if st is None or st.destroyed or focus_widget is None:
        return
    try:
        if window.in_destruction():
            return
        if isinstance(focus_widget, Gtk.Widget) and focus_widget.in_destruction():
            return
        # Clicking inside our own preview panel must never alter active pane.
        if _widget_in_subtree(focus_widget, st.panel.aux_shell):
            return
        matched = _enclosing_live_view(focus_widget)
        if matched is None:
            pane = view_pane(focus_widget)
            if pane is not None and is_widget_attached(pane):
                views = find_views(window)
                pane_hits = [v for v in views if _widget_in_subtree(v, pane)]
                if len(pane_hits) == 1:
                    matched = pane_hits[0]
        if matched is not None:
            m_key = widget_key(matched)
            if m_key and m_key != st.view_key:
                st.view_key = m_key
                dbg("Dual-Pane focus switched to %s" % type_name(matched))
                _refresh_soon(st)
                st._schedule_toolbar_sync()
            elif len(st.tracked_view_keys) >= 2:
                st._schedule_toolbar_sync()
            return
        # Brand-new F3 pane may receive focus before the next poll tick.
        if (is_widget_attached(st.hpaned)
                and _widget_in_subtree(focus_widget, st.hpaned)):
            _refresh_soon(st)
            st._schedule_toolbar_sync()
    except Exception as e:
        dbg("previewer/_on_window_focus: suppressed: %s" % e)


def _live_view(st):
    # 1.28.0: resolve the active NemoView across single-pane and F3 dual-pane
    # and keep signal tracking synchronized across all mapped views.
    if st.destroyed or st.window is None:
        return None
    views = find_views(st.window)
    _sync_tracked_views(st, views)
    if views:
        active = find_active_view(
            st.window, views=views, current_view_key=st.view_key)
        if active is not None:
            st.view_key = widget_key(active)
            _update_pane_side(st, active, views)
            return active
    return None


# → REF ENT-DOC-10
def _reconcile(st):
    window = st.window
    if st.destroyed or window is None:
        return None
    try:
        if window.in_destruction():
            return None
    except Exception:
        return None
    views = find_views(window)
    if not views:
        return None
    view = find_active_view(
        window, views=views, current_view_key=st.view_key)
    if view is None:
        return None

    # Steady-state fast-path (single-pane AND F3 dual-pane once injected):
    # once st.hpaned is live inside the window with an attached child1, NEVER
    # detach or re-parent content_paned mid-session – unparenting Nemo's
    # content_paned tears NemoPlacesSidebar/NemoWindowPane out of NemoWindow.
    try:
        if (not st.hpaned.in_destruction()
                and st.hpaned.get_parent() is not None
                and st.hpaned.get_child1() is not None
                and not st.hpaned.get_child1().in_destruction()):
            _sync_tracked_views(st, views)
            st._view_ok(view)
            _update_pane_side(st, view, views)
            return view
    except Exception:
        pass

    try:
        kids = window.get_children()
    except Exception:
        return None
    top_box = kids[0] if kids else None
    if not isinstance(top_box, Gtk.Container):
        dbg("Injection: unexpected window structure (%s)"
            % type_name(top_box))
        return None

    # Injection target: the widget DIRECTLY under the main box on the
    # path up from the view – found by following parent pointers.
    target = None
    node = view
    while node is not None:
        parent = node.get_parent()
        if parent is top_box:
            target = node
            break
        node = parent

    if target is None:
        chain = []
        node = view
        while node is not None:
            chain.append(type_name(node))
            node = node.get_parent()
        dbg("Injection: view not under main box – chain: %s"
            % " < ".join(chain))
        return None

    # If the view already sits under our HPaned, the found node IS our
    # own HPaned – already injected; re-injecting would destroy the tree.
    if target is st.hpaned:
        _sync_tracked_views(st, views)
        st._view_ok(view)
        _update_pane_side(st, view, views)
        return view

    # Already correctly injected?
    if (st.hpaned.get_parent() is top_box
            and st.hpaned.get_child1() is target):
        _sync_tracked_views(st, views)
        st._view_ok(view)
        _update_pane_side(st, view, views)
        return view

    # Inject anew: undo the old state (only reachable if child1 was gone)
    _detach(st)

    try:
        if isinstance(top_box, Gtk.Box):
            pos = top_box.child_get_property(target, "position")
            top_box.remove(target)
            st.hpaned.pack1(target, True, False)
            st.hpaned.pack2(st.panel.aux_shell, False, False)
            top_box.pack_start(st.hpaned, True, True, 0)
            top_box.reorder_child(st.hpaned, pos)
        elif isinstance(top_box, Gtk.Grid):
            left = top_box.child_get_property(target, "left-attach")
            top = top_box.child_get_property(target, "top-attach")
            width = top_box.child_get_property(target, "width")
            height = top_box.child_get_property(target, "height")
            # Validate BEFORE removing anything – otherwise the widget
            # tree can be destroyed beyond repair.
            if (not all(isinstance(v, int) and v >= 0 for v in (left, top))
                    or not all(isinstance(v, int) and v >= 1
                               for v in (width, height))):
                dbg("Injection: grid props unreadable "
                    "(%r, %r, %r, %r) – aborted, Nemo untouched"
                    % (left, top, width, height))
                return None
            top_box.remove(target)
            st.hpaned.pack1(target, True, False)
            st.hpaned.pack2(st.panel.aux_shell, False, False)
            top_box.attach(st.hpaned, left, top, width, height)
        else:
            dbg("Injection: main box neither Box nor Grid (%s)"
                % type_name(top_box))
            return None
        st.pos_pending = True
        st.hpaned.show()
        st.panel.aux_shell.show_all()
        # F12: apply the config only AFTER show_all – requested
        # invisibility would otherwise be overridden at startup.
        _apply = getattr(st.panel, "apply_start_settings", None)
        if callable(_apply):
            _apply()
        dbg("Panel injected at window edge (target: %s)"
            % type_name(target))
    except Exception:
        traceback.print_exc()
        return None

    _sync_tracked_views(st, views)
    st._view_ok(view)
    _update_pane_side(st, view, views)
    return view


# → REF ENT-DOC-11
def _detach(st):
    parent = st.hpaned.get_parent()
    if parent is None:
        return
    try:
        child1 = st.hpaned.get_child1()
        if child1 is None:
            parent.remove(st.hpaned)
            return
        if isinstance(parent, Gtk.Box):
            pos = parent.child_get_property(st.hpaned, "position")
            parent.remove(st.hpaned)
            st.hpaned.remove(child1)
            parent.pack_start(child1, True, True, 0)
            parent.reorder_child(child1, pos)
        elif isinstance(parent, Gtk.Grid):
            left = parent.child_get_property(st.hpaned, "left-attach")
            top = parent.child_get_property(st.hpaned, "top-attach")
            width = parent.child_get_property(st.hpaned, "width")
            height = parent.child_get_property(st.hpaned, "height")
            parent.remove(st.hpaned)
            st.hpaned.remove(child1)
            parent.attach(child1, left, top, width, height)
        else:
            parent.remove(st.hpaned)
            st.hpaned.remove(child1)
            parent.add(child1)
    except Exception:
        traceback.print_exc()


# → REF ENT-DOC-12
def _connect_view_signals(st, view, v_key=0, connected_keys=None):
    names_found = set()
    st_ref = weakref.ref(st)
    if not v_key:
        v_key = widget_key(view)
    if connected_keys is None:
        connected_keys = set()

    for w in walk(view):
        if not is_widget_alive(w):
            continue
        w_key = widget_key(w)
        if w_key and w_key not in connected_keys:
            w_hooked = False
            for sig in selection_signals(w):
                try:
                    w.connect(sig, _on_view_signal_cb, st_ref, v_key, sig)
                except Exception:
                    continue
                names_found.add(sig)
                w_hooked = True
            if w_hooked:
                connected_keys.add(w_key)
        # 1.28.3/1.28.4: GtkTreeSelection is a GObject (not a Gtk.Widget child
        # in walk()), so connect its "changed" signal explicitly using a
        # cycle-free module-level callback (no strong refs to w, tsel or view).
        if isinstance(w, Gtk.TreeView):
            try:
                tsel = w.get_selection()
                t_key = widget_key(tsel) if tsel is not None else 0
                if tsel is not None and t_key and t_key not in connected_keys:
                    tsel.connect(
                        "changed", _on_view_signal_cb,
                        st_ref, v_key, "GtkTreeSelection::changed")
                    connected_keys.add(t_key)
                    names_found.add("GtkTreeSelection::changed")
            except Exception:
                pass

    # Never register signal handlers on ATK objects: they are often
    # short-lived on folder changes and caused disconnect warnings.

    diag("View connected: %s – selection signals: %s"
        % (type_name(view), ", ".join(sorted(names_found)) or "none"))
    return connected_keys


# → REF ENT-DOC-13
def _dump_a11y_once(st, view=None):
    if not VERBOSE_DIAG:
        return
    if st._a11y_dumps >= 2 or view is None:
        return
    st._a11y_dumps += 1
    tag = "a11y[%s]" % type_name(view)
    try:
        if not isinstance(view, Gtk.Widget) or not view.get_mapped():
            return
        root = view.get_accessible()
        if root is None:
            dbg("%s: no accessible available" % tag)
            return
    except Exception:
        dbg("%s: no accessible available" % tag)
        return
    budget = [45]

    def rec(acc, depth):
        if acc is None or depth > 10 or budget[0] <= 0:
            return
        n = -1
        try:
            n = acc.get_n_children()
        except Exception as exc:
            n = -1
            # Log the cause of the seemingly empty a11y tree once.
            if not getattr(_dump_a11y_once, "_n_children_err", None):
                _dump_a11y_once._n_children_err = repr(exc)
                dbg("%s: get_n_children() failed: %r – "
                    "probing remaining children via ref_child()"
                    % (tag, exc))
        try:
            role = acc.get_role()
            try:
                role = role.value_nick
            except Exception:
                role = str(role)
        except Exception:
            role = "?"
        try:
            name = acc.get_name() or ""
        except Exception:
            name = ""
        extra = []
        try:
            extra.append("AtkSel=%d" % acc.get_selection_count())
        except Exception:
            pass
        try:
            ss = acc.get_state_set()
            if ss is not None:
                if ss.contains_state(Atk.StateType.SELECTED):
                    extra.append("SELECTED")
                if ss.contains_state(Atk.StateType.FOCUSED):
                    extra.append("FOCUSED")
                if ss.contains_state(Atk.StateType.ACTIVE):
                    extra.append("ACTIVE")
        except Exception:
            pass
        budget[0] -= 1
        dbg("%s d%d children=%d role=%s name=%r %s"
            % (tag, depth, n, role, name, " ".join(extra)))
        for child in _atk_children(acc, max_children=60):
            rec(child, depth + 1)

    rec(root, 0)
    dbg("%s – end of dump" % tag)


# → REF ENT-DOC-14
def _view_ok(self, view):
    v_key = widget_key(view)
    if v_key and self.view_key != v_key:
        self.view_key = v_key
        self._a11y_dumps = 0
        if v_key not in self.tracked_view_keys and self.window is not None:
            _sync_tracked_views(self, find_views(self.window))
        _dump_a11y_once(self, view)
        _refresh_soon(self)
    # F40 (1.28.1/1.28.4): ensure every live NemoToolbar (left & right
    # pane in F3 Dual-Pane) has an attached preview toggle button.
    self._install_toolbar_toggle()


PanelState._view_ok = _view_ok


def _refresh(st, view=None):
    try:
        if st.destroyed or st.window is None:
            return
        # P3: when the injected panel is hidden and no audio playback
        # or Dauerplay is active, skip selection polling and rendering
        # until the user reveals the panel again.
        try:
            if (st.hpaned.get_parent() is not None
                    and not st.panel.aux_shell.get_visible()
                    and not getattr(st.panel, "_dauerplay", False)
                    and not getattr(st.panel, "_progress_timer", 0)):
                return
        except Exception:
            pass
        # Reuse the view already resolved by _reconcile, or resolve the
        # active view across single-pane / F3 dual-pane.
        views = find_views(st.window)
        if view is None or not is_widget_alive(view):
            _sync_tracked_views(st, views)
            view = find_active_view(
                st.window, views=views, current_view_key=st.view_key)
            if view is not None:
                st.view_key = widget_key(view)
                _update_pane_side(st, view, views)
        if view is None or not is_widget_alive(view):
            return
        live_count = len(views)
        view_dir = _resolve_dir_for_view(st, view, live_count=live_count)
        names, resolved_dir, strategy = SelectionReader.read_with_dir(
            view, view_dir)
        # If vtable resolved an authoritative parent dir for a pane whose
        # slot predated get_widget, cache it by integer key (zero refs).
        if resolved_dir and resolved_dir != view_dir:
            _cache_slot_pane_dir(
                st, view_slot(view), view_pane(view), resolved_dir)
        effective_dir = resolved_dir or view_dir
        if effective_dir and live_count <= 1:
            st.dir_path = effective_dir
        # Diagnostics per concrete view type, not once per window:
        # Nemo may swap ListView for IconView on view switches.
        if VERBOSE_DIAG:
            diag_key = "_selection_diag_" + type_name(view)
            if not getattr(st, diag_key, False):
                setattr(st, diag_key, True)
                _dump_widget_tree(view)
        if names is None:
            # No strategy could read – throttled debug message
            now = GLib.get_monotonic_time()
            if now - st.none_dbg_at > 5000000:  # at most every 5 seconds
                st.none_dbg_at = now
                dbg("Selection unreadable (view: %s)" % type_name(view))
            return
        # 1.28.0: key on (dir, names) so switching between two panes that
        # hold files with the same basename still refreshes the preview.
        sel_key = (effective_dir, tuple(names))
        if sel_key != st.last_sel:
            if debug_log_active():
                if len(names) > 8:
                    dbg("Selection changed: %r … (%d total, via %s, dir=%s)"
                        % (names[:5], len(names), strategy, effective_dir))
                else:
                    dbg("Selection changed: %r (via %s, dir=%s)"
                        % (names, strategy, effective_dir))
            st.last_sel = sel_key
            st.panel.set_selection(names, effective_dir)
    except Exception:
        traceback.print_exc()


# → REF ENT-DOC-15
def _refresh_soon(st):
    # P3: coalesce rapid signal bursts into a single idle pass.
    if st.destroyed or st._refresh_idle_id:
        return
    st_ref = weakref.ref(st)

    def _run():
        s = st_ref()
        if s is None:
            return False
        s._refresh_idle_id = 0
        if not s.destroyed:
            _refresh(s)
        return False

    st._refresh_idle_id = GLib.idle_add(_run)


# → REF ENT-DOC-16
def _poll(st_ref):
    st = st_ref() if isinstance(st_ref, weakref.ReferenceType) else st_ref
    if st is None or st.destroyed:
        if st is not None:
            st.poll_id = 0
        return False
    try:
        view = _reconcile(st)
        _refresh(st, view=view)
    except Exception:
        traceback.print_exc()
    return True


# → REF ENT-DOC-17
def _on_window_destroyed(window, st_ref):
    st = st_ref() if isinstance(st_ref, weakref.ReferenceType) else st_ref
    if st is not None:
        # B1: mark teardown immediately so queued idle callbacks and
        # crowbar retries bail out without touching the dead window.
        st.destroyed = True
        for attr in ("poll_id", "_refresh_idle_id", "_toolbar_idle_id"):
            try:
                sid = getattr(st, attr, 0)
                if sid:
                    GLib.source_remove(sid)
                setattr(st, attr, 0)
            except Exception as e:
                dbg("previewer/_on_window_destroyed: %s suppressed: %s"
                    % (attr, e))
        try:
            if st._focus_hid and window.handler_is_connected(st._focus_hid):
                window.disconnect(st._focus_hid)
            st._focus_hid = 0
        except Exception as e:
            dbg("previewer/_on_window_destroyed: focus hid suppressed: %s" % e)
        try:
            st.tracked_view_keys.clear()
            st.tracked_obj_keys.clear()
            st.slot_dirs.clear()
            st.pane_dirs.clear()
            st.crowbar_dirs.clear()
            st._cleanup_hooked.clear()
            st.view_key = 0
            st.window = None
        except Exception as e:
            dbg("previewer/_on_window_destroyed: cleanup suppressed: %s" % e)
    try:
        if getattr(window, "_previewer_state", None) is st:
            window._previewer_state = None
    except Exception:
        pass
    return False


def _get_state(window):
    st = getattr(window, "_previewer_state", None)
    if st is None:
        st = PanelState(window)
        window._previewer_state = st
        st_ref = weakref.ref(st)
        # 0.9.1: tear down the timer when the window disappears.
        try:
            window.connect("destroy", _on_window_destroyed, st_ref)
        except Exception as e:
            dbg("previewer/_get_state: suppressed: %s" % e)
        st.poll_id = GLib.timeout_add(POLL_MS, _poll, st_ref)
        dbg("PanelState created for window")
    return st


# → REF ENT-DOC-18
def _on_crowbar_placed(crowbar, window, uri, tries):
    st = getattr(window, "_previewer_state", None)
    if st is None or st.destroyed:
        return False
    try:
        if window.in_destruction() or crowbar.in_destruction():
            return False
    except Exception:
        return False
    if not is_widget_attached(crowbar):
        tries[0] += 1
        return tries[0] < 40  # not placed yet → keep waiting
    new_dir = _uri_to_dir(uri)
    cb_slot_key, cb_pane_key = _register_crowbar_dir(st, crowbar, new_dir)
    view = _reconcile(st)
    # Only reset selection when the placed crowbar belongs to the active
    # view's slot/pane (or single-pane); background reloads in the inactive
    # pane leave the active preview untouched.
    if view is not None and is_widget_alive(view) and new_dir:
        v_slot = view_slot(view)
        v_pane = view_pane(view)
        v_slot_key = widget_key(v_slot) if v_slot is not None else 0
        v_pane_key = widget_key(v_pane) if v_pane is not None else 0
        live_count = len(find_views(window))
        same_target = (
            live_count <= 1
            or (cb_slot_key and v_slot_key == cb_slot_key)
            or (cb_pane_key and v_pane_key == cb_pane_key)
            or (not cb_slot_key and not cb_pane_key))
        if same_target:
            if live_count <= 1:
                st.dir_path = new_dir
            st.last_sel = None
            _refresh(st, view=view)
            return False
    if view is not None and is_widget_alive(view):
        _refresh(st, view=view)
    return False


# ------- Provider class (dynamic, so NameAndDescProvider stays optional) ----

# → REF ENT-DOC-19
def _is_desktop_window(window):
    # P3: a window that already owns a PanelState was verified as a
    # normal browser window – skip walking its full widget tree on
    # every folder navigation.
    if getattr(window, "_previewer_state", None) is not None:
        return False
    name = type_name(window)
    # Cinnamon/Nemo versions differ in their concrete type names.
    if "desktop" in name.lower():
        return True
    # Extra widget-tree check: desktop icon views must never serve
    # as the anchor for the injection.
    try:
        for child in walk(window):
            if type_name(child) == "NemoDesktopIconView":
                return True
    except Exception as e:
        dbg("previewer/_is_desktop_window: suppressed: %s" % e)
    return False


# → REF ENT-DOC-20
def _get_widget(self, uri, window):
    window_type = type_name(window)
    dbg("get_widget called for %s (window type: %s)" % (uri, window_type))
    if _is_desktop_window(window):
        dbg("Desktop window detected – no preview panel")
        return None
    st = _get_state(window)
    new_dir = _uri_to_dir(uri)
    # In single-pane mode clear immediately on folder switch; in Dual-Pane
    # (F3) wait for _on_crowbar_placed so we know which pane navigated.
    live_count = len(st.tracked_view_keys)
    if live_count <= 1:
        if new_dir != st.dir_path:
            st.last_sel = None
            st.panel.set_selection([], new_dir)
        st.dir_path = new_dir
    elif st.dir_path is None:
        st.dir_path = new_dir
    crowbar = Gtk.Box()
    crowbar.set_size_request(-1, 0)
    crowbar.set_no_show_all(True)
    tries = [0]
    GLib.idle_add(_on_crowbar_placed, crowbar, window, uri, tries)
    return crowbar


def _get_name_and_desc(self):
    return ["previewer:::" +
            _("Docked preview of the selected file") + ":::"]


_bases = [GObject.GObject, Nemo.LocationWidgetProvider]
if hasattr(Nemo, "NameAndDescProvider"):
    _bases.append(Nemo.NameAndDescProvider)

_provider_dict = {
    "get_widget": _get_widget,
    "get_name_and_desc": _get_name_and_desc,
}

Provider = type("NemoPreviewerNGProvider", tuple(_bases), _provider_dict)


# ------------------------- Gtk protocol filter -------------------------------
# → REF ENT-FILTER-1

_GTK_FOREACH_MSG = "gtk_container_foreach: assertion 'GTK_IS_CONTAINER"


def _install_log_filter():
    def handler(domain, level, message, *user_data):
        if message and _GTK_FOREACH_MSG in message:
            return
        try:
            GLib.log_default_handler(domain, level, message)
        except Exception as e:
            dbg("previewer/handler: suppressed: %s" % e)
    try:
        GLib.log_set_handler("Gtk",
                             GLib.LogLevelFlags.LEVEL_CRITICAL, handler)
    except Exception as e:
        dbg("previewer/handler: suppressed: %s" % e)


_install_log_filter()

dbg("previewer (entry) v%s ready" % PREVIEWER_VERSION)