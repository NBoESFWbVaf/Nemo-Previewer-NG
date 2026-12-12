#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_select.py – Version 1.28.5

Selection detection: reads the currently selected file from the
Nemo view via selection signals, vtable access and GTK/ATK
fallbacks, with Dual-Pane (F3) active-pane and slot tracking.
"""

from collections import deque
import os
import sys
import traceback
import urllib.parse
import ctypes

import gi

gi.require_version('Gtk', '3.0')
gi.require_version('Atk', '1.0')

from gi.repository import GObject, Gtk, Gio, GLib, Atk

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from previewer_util import dbg, diag, VERBOSE_DIAG, type_name, walk

# P3: pre-bind C function types and PyCapsule helpers once at module
# load instead of allocating ctypes type objects on every poll tick.
_C_PTR_TO_PTR_FN = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p)
_C_PTR_TO_INT_FN = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_void_p)
_PYCAPSULE_FUNCS = None
_NEMO_VIEW_GTYPE = None
_SIGNAL_CACHE = {}
_ATK_NODE_BUDGET = 1200
# Per view-type proven strategy caches: a strategy is only treated as
# authoritative for empty results after it has actually returned a real
# non-empty selection on this Nemo build & view class (→ REF SEL-DOC-19).
_PROVEN_SOURCE = {}
_VTABLE_PROVEN_VIEWS = set()
_TREE_DIAG_DONE_KEYS = set()


def _pycapsule_funcs():
    global _PYCAPSULE_FUNCS
    if _PYCAPSULE_FUNCS is not None:
        return _PYCAPSULE_FUNCS
    try:
        get_pointer = ctypes.pythonapi.PyCapsule_GetPointer
        get_pointer.argtypes = [ctypes.py_object, ctypes.c_char_p]
        get_pointer.restype = ctypes.c_void_p
    except Exception:
        get_pointer = None
    try:
        get_name = ctypes.pythonapi.PyCapsule_GetName
        get_name.argtypes = [ctypes.py_object]
        get_name.restype = ctypes.c_char_p
    except Exception:
        get_name = None
    _PYCAPSULE_FUNCS = (get_pointer, get_name)
    return _PYCAPSULE_FUNCS


# → REF SEL-DOC-1
def _gobject_pointer(widget):
    capsule = None
    try:
        capsule = getattr(widget, "__gpointer__", None)
    except Exception:
        capsule = None
    if capsule is None:
        return None
    # Variant 1: some PyGObject builds return the address directly.
    if isinstance(capsule, int):
        return capsule
    get_pointer, get_name = _pycapsule_funcs()
    if get_pointer is None:
        return None
    try:
        # Try with the exact name first …
        if get_name is not None:
            try:
                name = get_name(capsule)
                ptr = get_pointer(capsule, name)
                if ptr:
                    return ptr
            except Exception as e:
                dbg("select/_gobject_pointer: suppressed: %s" % e)
        # … then nameless (a NULL name only accepts nameless capsules).
        return get_pointer(capsule, None)
    except Exception:
        return None


# → REF SEL-DOC-2
def _read_cptr(addr, offset=0):
    if not addr:
        return None
    try:
        return ctypes.c_void_p.from_address(addr + offset).value
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Native selection via the NemoView class vtable (peek_selection).
# → REF SEL-VTABLE-1

_NATIVE_VTABLE_API = None
_NATIVE_VTABLE_TRIED = False
_NATIVE_VTABLE_BROKEN = False
_VTABLE_GUARD_WARNED = False
_VTABLE_CRASH_WARNED = False


# → REF SEL-DOC-3
def _native_vtable_api():
    global _NATIVE_VTABLE_API, _NATIVE_VTABLE_TRIED
    global _NATIVE_VTABLE_BROKEN
    if _NATIVE_VTABLE_TRIED:
        return None if _NATIVE_VTABLE_BROKEN else _NATIVE_VTABLE_API
    _NATIVE_VTABLE_TRIED = True
    try:
        # → REF SEL-GTYPE-1
        gobj = ctypes.CDLL("libgobject-2.0.so.0")
        type_from_name = gobj.g_type_from_name
        type_from_name.argtypes = [ctypes.c_char_p]
        type_from_name.restype = ctypes.c_size_t
        view_gtype = type_from_name(b"NemoView")
        file_gtype = type_from_name(b"NemoFile")
        iface_gtype = type_from_name(b"NemoFileInfo")
        if not view_gtype or not file_gtype or not iface_gtype:
            dbg("VTable API: GTypes missing "
                "(NemoView=%r NemoFile=%r NemoFileInfo=%r)"
                % (view_gtype, file_gtype, iface_gtype))
            _NATIVE_VTABLE_BROKEN = True
            return None
        ptr_size = ctypes.sizeof(ctypes.c_void_p)
        parent_size = GObject.type_query(Gtk.ScrolledWindow).class_size
        api = {
            "view_gtype": view_gtype,
            "file_gtype": file_gtype,
            "iface_gtype": iface_gtype,
            # NemoViewClass: parent class + 12 pointers up to
            # peek_selection.
            "peek_offset": parent_size + 12 * ptr_size,
            # NemoFileInfoInterface: interface head (2 pointers), then
            # is_gone/get_name/get_uri.
            "iface_is_gone_off": 2 * ptr_size,
            "iface_name_off": 3 * ptr_size,
            "iface_uri_off": 4 * ptr_size,
        }
        glib = ctypes.CDLL("libglib-2.0.so.0")
        is_a = gobj.g_type_check_instance_is_a
        is_a.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        is_a.restype = ctypes.c_int
        iface_peek = gobj.g_type_interface_peek
        iface_peek.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        iface_peek.restype = ctypes.c_void_p
        g_free = glib.g_free
        g_free.argtypes = [ctypes.c_void_p]
        g_free.restype = None
        api["is_a"] = is_a
        api["iface_peek"] = iface_peek
        api["g_free"] = g_free
        api["ptr_size"] = ptr_size
        _NATIVE_VTABLE_API = api
        dbg("VTable API ready (peek_offset=%d, IntPtr=%d)"
            % (api["peek_offset"], ptr_size))
        return api
    except Exception as exc:
        dbg("VTable API setup failed: %s" % exc)
        _NATIVE_VTABLE_BROKEN = True
        return None


# --- Wildcall guard (0.9.2, audit "buffer overflow/OOM") --------------------
# → REF SEL-WILDCALL-1
_NEMO_TEXT_RANGES = None


# → REF SEL-DOC-4
def _nemo_addr_ranges():
    global _NEMO_TEXT_RANGES
    if _NEMO_TEXT_RANGES is not None:
        return _NEMO_TEXT_RANGES
    ranges = []
    try:
        with open("/proc/self/maps", "r", errors="replace") as fh:
            for line in fh:
                parts = line.split()
                if len(parts) < 6:
                    continue
                perms = parts[1]
                path = parts[5].lower()
                if "nemo" not in path or "x" not in perms:
                    continue
                lo, hi = parts[0].split("-", 1)
                ranges.append((int(lo, 16), int(hi, 16)))
    except Exception:
        ranges = None
    _NEMO_TEXT_RANGES = ranges
    return ranges


# → REF SEL-DOC-5
def _ptr_in_nemo(ranges, ptr):
    return bool(ranges) and any(lo <= ptr < hi for lo, hi in ranges)


# --- shared helpers (audit 0.9.1: this logic was previously
# duplicated identically in three places) ----------------------------------

# → REF SEL-DOC-6
def _name_from_uri(uri):
    try:
        return Gio.File.new_for_uri(uri).get_basename() or ""
    except Exception:
        try:
            return os.path.basename(urllib.parse.urlparse(uri).path)
        except Exception:
            return ""


def _uri_parent_dir(uri):
    if not uri or not isinstance(uri, str) or "://" not in uri:
        return None
    try:
        path, _host = GLib.filename_from_uri(uri)
        if path:
            return os.path.dirname(path)
    except Exception:
        pass
    try:
        parsed = urllib.parse.urlparse(uri)
        if parsed.scheme == "file" and parsed.path:
            return os.path.dirname(urllib.parse.unquote(parsed.path))
    except Exception:
        pass
    return None


def _iface_file_is_gone(api, file_ptr, ranges=None):
    try:
        file_class = _read_cptr(file_ptr)
        if not file_class:
            return True
        iface = api["iface_peek"](file_class, api["iface_gtype"])
        if not iface:
            return False
        if ranges is None:
            ranges = _nemo_addr_ranges()
        if ranges is None:
            return False
        gone_ptr = _read_cptr(iface, api["iface_is_gone_off"])
        if gone_ptr and _ptr_in_nemo(ranges, gone_ptr):
            return bool(_C_PTR_TO_INT_FN(gone_ptr)(file_ptr))
    except Exception:
        return False
    return False


def _iface_file_uri(api, file_ptr, ranges=None):
    try:
        file_class = _read_cptr(file_ptr)
        if not file_class:
            return ""
        iface = api["iface_peek"](file_class, api["iface_gtype"])
        if not iface:
            return ""
        if ranges is None:
            ranges = _nemo_addr_ranges()
        if ranges is None:
            return ""
        uri_ptr = _read_cptr(iface, api["iface_uri_off"])
        if uri_ptr and _ptr_in_nemo(ranges, uri_ptr):
            raw = _C_PTR_TO_PTR_FN(uri_ptr)(file_ptr)
            if raw:
                try:
                    return ctypes.string_at(raw).decode("utf-8", "replace")
                finally:
                    api["g_free"](raw)
    except Exception:
        return ""
    return ""


# → REF SEL-DOC-7
def _iface_file_name(api, file_ptr, ranges=None):
    try:
        file_class = _read_cptr(file_ptr)             # GTypeInstance.g_class
        if not file_class:
            return ""
        iface = api["iface_peek"](file_class, api["iface_gtype"])
        if not iface:
            return ""
        if ranges is None:
            ranges = _nemo_addr_ranges()
        if ranges is None:
            return ""
        name_ptr = _read_cptr(iface, api["iface_name_off"])
        if name_ptr and _ptr_in_nemo(ranges, name_ptr):
            raw = _C_PTR_TO_PTR_FN(name_ptr)(file_ptr)
            if raw:
                try:
                    return ctypes.string_at(raw).decode("utf-8", "replace")
                finally:
                    api["g_free"](raw)
        uri = _iface_file_uri(api, file_ptr, ranges=ranges)
        if uri:
            return _name_from_uri(uri)
    except Exception:
        return ""
    return ""


# → REF SEL-DOC-8
def _vtable_selection_info(view):
    global _NATIVE_VTABLE_BROKEN, _VTABLE_GUARD_WARNED
    if not is_widget_alive(view):
        return None, None, False
    api = _native_vtable_api()
    if api is None:
        return None, None, False
    ptr = _gobject_pointer(view)
    if not ptr or not api["is_a"](ptr, api["view_gtype"]):
        # Log once WHY the vtable route rejects this view –
        # otherwise this guard fails silently (see symbol view).
        if not _VTABLE_GUARD_WARNED:
            _VTABLE_GUARD_WARNED = True
            info = ["ptr=%r" % ptr]
            try:
                gp = view.__gpointer__
                info.append("__gpointer__=%r (%s)"
                            % (gp, type(gp).__name__))
            except Exception as exc:
                info.append("__gpointer__-Fehler: %r" % exc)
            try:
                # Never call is_a with a NULL pointer – that would
                # segfault the Nemo process (no try/except there).
                info.append("is_a=%r" % (api["is_a"](ptr, api["view_gtype"])
                                        if ptr else None))
            except Exception as exc:
                info.append("is_a-Fehler: %r" % exc)
            try:
                info.append("gtype=%s typ_ist_nemo_view=%s"
                            % (view.__gtype__,
                               GObject.type_is_a(
                                   view.__gtype__,
                                   GObject.type_from_name("NemoView"))))
            except Exception as exc:
                info.append("gtype-Fehler: %r" % exc)
            dbg("VTable guard failed (%s): %s"
                % (type_name(view), "; ".join(info)))
        return None, None, False
    try:
        class_ptr = _read_cptr(ptr)                 # GTypeInstance.g_class
        peek_ptr = _read_cptr(class_ptr, api["peek_offset"])
        if not peek_ptr:
            if not _NATIVE_VTABLE_BROKEN:
                dbg("VTable API: peek_selection pointer is NULL – disabled")
            _NATIVE_VTABLE_BROKEN = True
            return None, None, False
        # 0.9.2: wildcall guard – the pointer gets CALLED and must
        # therefore lie inside Nemo.
        ranges = _nemo_addr_ranges()
        if not _ptr_in_nemo(ranges, peek_ptr):
            if not _NATIVE_VTABLE_BROKEN:
                dbg("VTable API: peek_selection pointer outside "
                    "the Nemo libraries – disabled")
            _NATIVE_VTABLE_BROKEN = True
            return None, None, False
        peek = _C_PTR_TO_PTR_FN(peek_ptr)
        node = peek(ptr)
    except Exception as exc:
        if not _NATIVE_VTABLE_BROKEN:
            dbg("VTable API: peek_selection call failed: %s "
                "– disabled" % exc)
        _NATIVE_VTABLE_BROKEN = True
        return None, None, False

    names = []
    seen = set()
    saw_items = 0
    limit = 0
    first_dir = None
    ptr_size = api["ptr_size"]
    is_a = api["is_a"]
    file_gtype = api["file_gtype"]
    while node and node not in seen and limit < 4096:
        seen.add(node)
        data = _read_cptr(node)                     # GList.data = NemoFile*
        if data:
            saw_items += 1
            # Sanity check: the instance must really be a NemoFile (the
            # GType lives in the class, hence g_type_check_instance_is_a).
            if not is_a(data, file_gtype):
                if not _NATIVE_VTABLE_BROKEN:
                    dbg("VTable API: selection item not a NemoFile – "
                        "disabled")
                _NATIVE_VTABLE_BROKEN = True
                return None, None, False
            # 1.28.3: skip invalidated NemoFile entries during F5 reload
            # or pane teardown before calling get_name/get_uri via ctypes.
            if _iface_file_is_gone(api, data, ranges=ranges):
                node = _read_cptr(node, ptr_size)
                limit += 1
                continue
            # 0.9.1: name/URI via the shared interface helper
            # (previously implemented identically inline).
            name = _iface_file_name(api, data, ranges=ranges)
            if name:
                names.append(name)
                if first_dir is None:
                    uri = _iface_file_uri(api, data, ranges=ranges)
                    first_dir = _uri_parent_dir(uri)
        node = _read_cptr(node, ptr_size)           # GList.next
        limit += 1
    if saw_items > 0 and not names:
        # P3: non-empty GList whose names could not be extracted – let
        # fallback readers try instead of claiming an empty selection.
        return None, None, False
    return names, first_dir, True


def _vtable_selection_names(view):
    names, _dir, supported = _vtable_selection_info(view)
    return names, supported


# → REF SEL-DOC-9
def _nemo_file_name_from_ptr(file_ptr):
    api = _native_vtable_api()
    if not api or not file_ptr:
        return ""
    try:
        if not api["is_a"](file_ptr, api["file_gtype"]):
            return ""
    except Exception:
        return ""
    return _iface_file_name(api, file_ptr)


# → REF SEL-DOC-10
def _dump_widget_tree(view, max_widgets=100):
    if not VERBOSE_DIAG:
        return
    diag("Widget tree dump starts")
    count = 0
    for w in walk(view):
        if count >= max_widgets:
            diag("Widget tree dump truncated (limit %d)" % max_widgets)
            break
        count += 1
        methods = []
        for name in (
                "get_selection", "peek_selection", "get_selected_items",
                "get_selected_rows", "get_selected", "get_model",
                "get_selection_count", "get_selected_files",
                "get_selected_uris", "get_path_at_pos"):
            try:
                if callable(getattr(w, name, None)):
                    methods.append(name)
            except Exception as e:
                dbg("select/_dump_widget_tree: suppressed: %s" % e)
        try:
            mapped = bool(w.get_mapped())
        except Exception:
            mapped = False
        diag("Widget[%d]: %s mapped=%s methods=%s" %
            (count, type_name(w), mapped, ",".join(methods) or "-"))
    diag("Widget tree dump end (%d widgets)" % count)


# --------------------- Signal discovery & a11y helpers ----------------------

# GtkWidget clipboard/X11 selection signals are named "selection…"
# but have nothing to do with the FILE selection.
_CLIPBOARD_SIGNALS = {
    "selection-get", "selection-received", "selection-clear-event",
    "selection-request-event",
}


# → REF SEL-DOC-11
def _signals_of_gtype(gtype):
    out = []
    try:
        ids = GObject.signal_list_ids(gtype)
    except Exception:
        return out
    for sid in ids:
        try:
            q = GObject.signal_query(sid)
            name = q.signal_name
            if q.return_type != GObject.TYPE_NONE:
                continue   # handler would have to return a value – too risky
        except Exception:
            continue
        if name and "select" in name.lower() and name not in _CLIPBOARD_SIGNALS:
            out.append(name)
    return out


# → REF SEL-DOC-12
def selection_signals(widget):
    try:
        root_t = widget.__gtype__
    except Exception:
        return []
    cached = _SIGNAL_CACHE.get(root_t)
    if cached is not None:
        return list(cached)
    names = []
    seen = set()
    queue = [root_t]
    while queue:
        t = queue.pop(0)
        if t is None or t in seen:
            continue
        seen.add(t)
        for n in _signals_of_gtype(t):
            if n not in names:
                names.append(n)
        try:
            for itype in GObject.type_interfaces(t):
                queue.append(itype)
        except Exception as e:
            dbg("select/selection_signals: suppressed: %s" % e)
        try:
            parent = GObject.type_parent(t)
            if parent:
                queue.append(parent)
        except Exception as e:
            dbg("select/selection_signals: suppressed: %s" % e)
    res = tuple(sorted(names))
    if len(_SIGNAL_CACHE) < 256:
        _SIGNAL_CACHE[root_t] = res
    return list(res)


# → REF SEL-DOC-13
def _atk_children(acc, max_children=200):
    children = []
    n = -1
    try:
        n = acc.get_n_children()
    except Exception:
        n = -1
    if isinstance(n, int) and n >= 0:
        for i in range(min(n, max_children)):
            try:
                children.append(acc.ref_child(i))
            except Exception as e:
                dbg("select/_atk_children: suppressed: %s" % e)
        return children
    # Unknown child count: probe blindly; ref_child throws on the first
    # invalid index – the natural end.
    for i in range(max_children):
        try:
            children.append(acc.ref_child(i))
        except Exception:
            break
    return children


# → REF SEL-DOC-14
def _a11y_root(view):
    try:
        if not isinstance(view, Gtk.Widget) or not view.get_mapped():
            return None
        return view.get_accessible()
    except Exception:
        return None


# → REF SEL-DOC-15
def _atk_selection_objects(view, max_depth=12):
    implementors = []
    root = _a11y_root(view)
    if root is None:
        return implementors
    # BFS guarantees shallow containers (canvas/tree) are visited before
    # descending into hundreds of file leaf items.
    queue = deque([(root, 0)])
    visited = 0
    while queue and len(implementors) < 8 and visited < _ATK_NODE_BUDGET:
        acc, depth = queue.popleft()
        if acc is None or depth > max_depth:
            continue
        visited += 1
        try:
            acc.get_selection_count()
            implementors.append(acc)   # implements AtkSelection
        except Exception:
            pass
        if depth < max_depth and visited < _ATK_NODE_BUDGET:
            for child in _atk_children(acc):
                queue.append((child, depth + 1))
    return implementors


# → REF SEL-DOC-16
def is_nemo_view(w):
    global _NEMO_VIEW_GTYPE
    name = type_name(w)
    # NemoDesktopIconView belongs to the desktop background, not to a
    # normal file browser window – never inject a panel there.
    if name == "NemoDesktopIconView":
        return False
    if name in ("NemoIconView", "NemoListView", "NemoCompactView"):
        return True
    if name in ("NemoPlacesTreeView", "NemoTreeView", "NemoTreeSidebar",
                "NemoSearchRecentTreeView", "NemoQueryEditor"):
        return False
    try:
        if not _NEMO_VIEW_GTYPE:
            t = GObject.type_from_name("NemoView")
            if t:
                _NEMO_VIEW_GTYPE = t
        if _NEMO_VIEW_GTYPE:
            return GObject.type_is_a(w.__gtype__, _NEMO_VIEW_GTYPE)
    except Exception as e:
        dbg("select/is_nemo_view: suppressed: %s" % e)
    return False


# --- Dual-Pane (F3) view discovery & active-pane resolution (1.28.0) ------

def widget_key(obj):
    """Return a zero-refcount integer identity key for a GObject/widget."""
    if obj is None:
        return 0
    ptr = _gobject_pointer(obj)
    if ptr:
        return ptr
    return id(obj)


def is_widget_attached(widget):
    """Return True if widget is live, parented under a live Gtk.Window and not destroying."""
    if widget is None or not isinstance(widget, Gtk.Widget):
        return False
    try:
        if widget.in_destruction():
            return False
        if widget.get_parent() is None:
            return False
        top = widget.get_toplevel()
        if top is None or not isinstance(top, Gtk.Window):
            return False
        if top.in_destruction():
            return False
        return True
    except Exception:
        return False


def is_widget_alive(widget):
    """Return True if widget is mapped, realized, attached to a live window and not destroying."""
    if not is_widget_attached(widget):
        return False
    try:
        return bool(widget.get_mapped() and widget.get_realized())
    except Exception:
        return False


def _widget_in_subtree(widget, ancestor):
    if widget is None or ancestor is None:
        return False
    try:
        if (isinstance(widget, Gtk.Widget) and widget.in_destruction()) or (
                isinstance(ancestor, Gtk.Widget) and ancestor.in_destruction()):
            return False
    except Exception:
        return False
    if widget is ancestor:
        return True
    try:
        return bool(widget.is_ancestor(ancestor))
    except Exception:
        cur = widget
        steps = 0
        while cur is not None and steps < 64:
            if cur is ancestor:
                return True
            try:
                if isinstance(cur, Gtk.Widget) and cur.in_destruction():
                    return False
                cur = cur.get_parent()
            except Exception:
                return False
            steps += 1
        return False


def view_pane(widget):
    """Return the enclosing NemoWindowPane for a view or crowbar, else None."""
    cur = widget
    steps = 0
    while cur is not None and steps < 64:
        try:
            if isinstance(cur, Gtk.Widget) and cur.in_destruction():
                return None
        except Exception:
            return None
        name = type_name(cur)
        if name == "NemoWindowPane":
            return cur
        if ("pane" in name.lower()
                and not isinstance(cur, Gtk.Paned)
                and "paned" not in name.lower()):
            return cur
        try:
            cur = cur.get_parent()
        except Exception:
            break
        steps += 1
    return None


def view_slot(widget):
    """Return the enclosing NemoWindowSlot (or Notebook tab page), else None."""
    cur = widget
    nb_page = None
    steps = 0
    while cur is not None and steps < 64:
        try:
            if isinstance(cur, Gtk.Widget) and cur.in_destruction():
                return None
        except Exception:
            return None
        name = type_name(cur)
        if name == "NemoWindowSlot" or "windowslot" in name.lower():
            return cur
        try:
            parent = cur.get_parent()
        except Exception:
            parent = None
        if nb_page is None and parent is not None:
            pname = type_name(parent)
            if isinstance(parent, Gtk.Notebook) or "notebook" in pname.lower():
                nb_page = cur
        cur = parent
        steps += 1
    return nb_page


def is_pane_inactive(widget):
    """Return True if Nemo marked this view's pane with nemo-inactive-pane."""
    if widget is None:
        return False
    pane = view_pane(widget)
    cur = widget
    steps = 0
    while cur is not None and steps < 32:
        try:
            if isinstance(cur, Gtk.Widget) and cur.in_destruction():
                return True
            ctx = cur.get_style_context()
            if ctx is not None and ctx.has_class("nemo-inactive-pane"):
                return True
        except Exception:
            pass
        if cur is pane:
            break
        try:
            cur = cur.get_parent()
        except Exception:
            break
        steps += 1
    return False


def find_views(window):
    """Return all currently live, mapped, realized NemoView widgets in window."""
    views = []
    seen = set()
    try:
        if isinstance(window, Gtk.Widget) and window.in_destruction():
            return views
    except Exception:
        return views
    try:
        for w in walk(window):
            if not is_nemo_view(w):
                continue
            wid = id(w)
            if wid in seen:
                continue
            if is_widget_alive(w):
                seen.add(wid)
                views.append(w)
    except Exception as e:
        dbg("select/find_views: suppressed: %s" % e)
    return views


def find_active_view(window, current_view=None, views=None, current_view_key=0):
    """Resolve the active NemoView (supports single-pane and F3 dual-pane)."""
    if views is None:
        views = find_views(window)
    else:
        views = [v for v in views if is_widget_alive(v)]
    if not views:
        return None
    if len(views) == 1:
        return views[0]

    # 1. Focused widget inside a view or inside its enclosing NemoWindowPane.
    try:
        focus = window.get_focus()
        if focus is not None and focus.in_destruction():
            focus = None
    except Exception:
        focus = None
    if focus is not None:
        for v in views:
            if _widget_in_subtree(focus, v):
                return v
        pane_hits = []
        for v in views:
            p = view_pane(v)
            if p is not None and _widget_in_subtree(focus, p):
                pane_hits.append(v)
        if len(pane_hits) == 1:
            return pane_hits[0]

    # 2. Nemo's active-pane CSS marker (nemo-inactive-pane on inactive pane).
    active_by_css = [v for v in views if not is_pane_inactive(v)]
    if len(active_by_css) == 1:
        return active_by_css[0]

    # 3. Sticky active view (keeps active pane when focus is in preview panel).
    if current_view is not None and is_widget_alive(current_view) and current_view in views:
        return current_view
    if current_view_key:
        for v in views:
            if widget_key(v) == current_view_key:
                return v

    return views[0]


def pane_side_for_view(view, views, window=None):
    """Return 'left' or 'right' in Dual-Pane (2+ live views), else None."""
    live_views = [v for v in (views or []) if is_widget_alive(v)]
    if view is None or len(live_views) < 2 or view not in live_views:
        return None
    xs = []
    for idx, v in enumerate(live_views):
        x = None
        if window is not None:
            try:
                if not window.in_destruction():
                    res = v.translate_coordinates(window, 0, 0)
                    if isinstance(res, tuple) and len(res) >= 2:
                        x = res[0]
            except Exception:
                x = None
        if x is None:
            try:
                alloc = v.get_allocation()
                x = alloc.x
            except Exception:
                x = idx * 100
        xs.append((x, idx, v))
    xs.sort(key=lambda item: (item[0], item[1]))
    if xs[0][2] is view:
        return "left"
    return "right"


# → REF SEL-DOC-17
def find_view(window):
    return find_active_view(window)


# ============================ Selection readers =============================

# → REF SEL-DOC-18
class SelectionReader:

    @staticmethod
    # → REF SEL-DOC-19
    def read(view, dir_path):
        names, _resolved_dir, source = SelectionReader.read_with_dir(
            view, dir_path)
        return names, source

    @staticmethod
    def read_with_dir(view, dir_path):
        if not is_widget_alive(view):
            return None, dir_path, None
        vtype = type_name(view)
        vtable_dir = [None]

        def _fetch_vtable():
            names, vdir = SelectionReader._read_nemo_vtable_with_dir(
                view, dir_path)
            if vdir:
                vtable_dir[0] = vdir
            return names

        strategies = [
            # NemoView.peek_selection via the vtable is the
            # primary API when supported on this Nemo build.
            ("nemo-vtable", _fetch_vtable),
            ("iconview", lambda: SelectionReader._read_icon_view(
                view, dir_path)),
            ("treeview", lambda: SelectionReader._read_tree(
                view, dir_path)),
            ("atk-selection", lambda: SelectionReader._read_atk(view)),
            ("atk-states", lambda: SelectionReader._read_atk_states(view)),
            ("atk-focused", lambda: SelectionReader._read_atk_focused(
                view, dir_path)),
        ]
        # Try the last proven working strategy for this view class first
        # so active selections resolve in 1 step without blocking fallbacks.
        proven = _PROVEN_SOURCE.get(vtype)
        if proven and strategies[0][0] != proven:
            for idx, item in enumerate(strategies):
                if item[0] == proven:
                    strategies.insert(0, strategies.pop(idx))
                    break

        empty_source = None
        for source, fetch in strategies:
            try:
                names = fetch()
            except Exception:
                names = None
            if names:
                if source == "nemo-vtable":
                    # P3: peek_selection returns live NemoFile* entries
                    # directly; avoid O(N) os.path.exists() stats on
                    # large multi-selections (e.g. Ctrl+A).
                    clean = [n.strip() for n in names if (n or "").strip()]
                    if clean:
                        _PROVEN_SOURCE[vtype] = source
                        _VTABLE_PROVEN_VIEWS.add(vtype)
                        return clean, (vtable_dir[0] or dir_path), source
                    continue
                _PROVEN_SOURCE[vtype] = source
                return SelectionReader._filter(names, dir_path), dir_path, source
            if names == []:
                # Only treat an empty nemo-vtable result as authoritative
                # AFTER nemo-vtable has actually returned a non-empty
                # selection for this view class – a blind vtable must
                # never block GTK/ATK fallbacks (→ REF SEL-DOC-19).
                if source == "nemo-vtable" and vtype in _VTABLE_PROVEN_VIEWS:
                    return [], dir_path, source
                if empty_source is None:
                    empty_source = source
        if empty_source is not None:
            return [], dir_path, empty_source
        return None, dir_path, None

    @staticmethod
    def _filter(names, dir_path):
        out = []
        for n in names:
            n = (n or "").strip()
            if not n:
                continue
            if dir_path and ("/" in n or "\x00" in n or n in (".", "..")):
                continue
            if dir_path and not os.path.exists(os.path.join(dir_path, n)):
                # Name probably does not belong to a file entry
                continue
            out.append(n)
        if out:
            return out
        # Nothing resolvable? Keep the raw name – the panel then shows
        # WHAT was read (important for diagnostics).
        return [n.strip() for n in names if (n or "").strip()
                and not (dir_path and ("/" in n or "\x00" in n
                                       or n.strip() in (".", "..")))]

    @staticmethod
    # → REF SEL-DOC-20
    def _read_nemo_vtable_with_dir(view, dir_path):
        try:
            names, vdir, supported = _vtable_selection_info(view)
        except Exception as exc:
            global _VTABLE_CRASH_WARNED
            if not _VTABLE_CRASH_WARNED:
                _VTABLE_CRASH_WARNED = True
                dbg("VTable route: unexpected exception (%s): %r – %s"
                    % (type_name(view), exc,
                       traceback.format_exc().strip().splitlines()[-1]))
            return None, None
        if not supported:
            return None, None
        return names, vdir

    @staticmethod
    def _read_nemo_vtable(view, dir_path):
        names, _vdir = SelectionReader._read_nemo_vtable_with_dir(
            view, dir_path)
        return names

    @staticmethod
    # → REF SEL-DOC-21
    def _read_icon_view(view, dir_path):
        for w in walk(view):
            # Nemo may use its own widget class that is not typed as
            # Gtk.IconView but offers the same selection methods.
            try:
                get_selected_items = getattr(w, "get_selected_items", None)
                get_model = getattr(w, "get_model", None)
                if not callable(get_selected_items) or not callable(get_model):
                    continue
                model = get_model()
                paths = get_selected_items()
                names = []
                if model is None:
                    continue
                for path in paths[:4096]:
                    try:
                        it = model.get_iter(path)
                    except Exception:
                        continue
                    candidates = []
                    # Nemo model columns differ per version; check the
                    # file name against actual existence in the folder.
                    for col in range(min(8, model.get_n_columns())):
                        try:
                            val = model.get_value(it, col)
                        except Exception:
                            continue
                        if isinstance(val, str) and val.strip():
                            val = val.strip()
                            if val not in candidates:
                                candidates.append(val)
                    match = next((v for v in candidates if dir_path and
                                  os.path.exists(os.path.join(dir_path, v))), None)
                    if match:
                        names.append(match)
                # An empty list here is a valid, directly readable selection.
                return names
            except Exception:
                continue
        return None

    @staticmethod
    # → REF SEL-DOC-22
    def _read_atk(view):
        implementors = _atk_selection_objects(view)
        for acc in implementors:
            try:
                count = acc.get_selection_count()
                if count <= 0:
                    continue
                names = []
                for i in range(count):
                    obj = acc.ref_selection(i)
                    if obj is not None:
                        names.append(obj.get_name() or "")
                if names:
                    return names
            except Exception:
                continue
        if implementors:
            return []          # readable, but nothing selected
        return None

    @staticmethod
    # → REF SEL-DOC-23
    def _read_atk_states(view):
        root = _a11y_root(view)
        if root is None:
            return None
        selected = []
        queue = deque([(root, 0)])
        visited = 0
        while queue and visited < _ATK_NODE_BUDGET:
            acc, depth = queue.popleft()
            if acc is None or depth > 12:
                continue
            visited += 1
            name = ""
            try:
                name = acc.get_name() or ""
            except Exception as e:
                dbg("select/_read_atk_states: suppressed: %s" % e)
            if name:
                try:
                    states = acc.get_state_set()
                    if (states is not None and
                            states.contains_state(Atk.StateType.SELECTED)):
                        selected.append(name)
                except Exception:
                    pass
            if depth < 12 and visited < _ATK_NODE_BUDGET:
                for child in _atk_children(acc):
                    queue.append((child, depth + 1))
        return selected or None

    @staticmethod
    # → REF SEL-DOC-24
    def _read_atk_focused(view, dir_path):
        if not dir_path:
            return None
        root = _a11y_root(view)
        if root is None:
            return None
        hits = []
        queue = deque([(root, 0)])
        visited = 0
        while queue and len(hits) <= 1 and visited < _ATK_NODE_BUDGET:
            acc, depth = queue.popleft()
            if acc is None or depth > 12:
                continue
            visited += 1
            focused, name = False, ""
            try:
                name = (acc.get_name() or "").strip()
                ss = acc.get_state_set()
                focused = (ss is not None and
                           ss.contains_state(Atk.StateType.FOCUSED))
            except Exception:
                pass
            if focused and name and os.path.exists(
                    os.path.join(dir_path, name)):
                hits.append(name)
                if len(hits) > 1:
                    break
            if depth < 12 and visited < _ATK_NODE_BUDGET:
                for child in _atk_children(acc):
                    queue.append((child, depth + 1))
        if len(hits) == 1:
            return hits
        return None

    @staticmethod
    # → REF SEL-DOC-25
    def _tree_row_name(model, it, dir_path):
        # --- Stage 1: column 0 (NemoFile wrapper or raw pointer) ---
        fallback_name = ""
        try:
            raw = model.get_value(it, 0)
        except Exception:
            raw = None
        if raw is not None and not isinstance(raw, (int, float, str, bool)):
            for attr in ("get_name", "get_display_name"):
                try:
                    method = getattr(raw, attr, None)
                    if callable(method):
                        value = method()
                        if value:
                            fallback_name = os.path.basename(str(value))
                            break
                except Exception as e:
                    dbg("select/_tree_row_name: suppressed: %s" % e)
            if not fallback_name:
                for attr in ("get_uri",):
                    try:
                        method = getattr(raw, attr, None)
                        uri = method() if callable(method) else None
                        if uri and isinstance(uri, str) and "://" in uri:
                            fallback_name = (Gio.File.new_for_uri(
                                uri).get_basename() or "")
                            break
                    except Exception as e:
                        dbg("select/_tree_row_name: suppressed: %s" % e)
        elif isinstance(raw, int) and raw > 0:
            try:
                fallback_name = _nemo_file_name_from_ptr(raw)
            except Exception:
                fallback_name = ""

        # --- Stage 2: scan all string columns ---
        try:
            n_cols = model.get_n_columns()
        except Exception:
            n_cols = 0
        n_cols = min(n_cols, 64)
        candidates = []
        for col in range(1, n_cols):
            try:
                val = model.get_value(it, col)
            except Exception:
                continue
            if isinstance(val, str) and val.strip():
                candidates.append(val.strip())
        # Prefer a resolvable candidate that names a real file
        for cand in candidates:
            if dir_path and ("/" in cand or "\x00" in cand or cand in (".", "..")):
                continue
            if not dir_path or os.path.exists(os.path.join(dir_path, cand)):
                return cand
        if candidates:
            for cand in candidates:
                if not dir_path or ("/" not in cand and "\x00" not in cand
                                    and cand not in (".", "..")):
                    return cand
        return fallback_name or None

    @staticmethod
    # → REF SEL-DOC-26
    def _read_tree(view, dir_path):
        for w in walk(view):
            if isinstance(w, Gtk.TreeView):
                try:
                    tsel = w.get_selection()
                    model, paths = tsel.get_selected_rows()
                    # Log the actual GTK selection/model shape once per widget
                    # (keyed by integer pointer so no Python attribute/toggle-ref
                    # is ever attached to Nemo's C GtkTreeView).
                    w_key = widget_key(w)
                    if w_key and w_key not in _TREE_DIAG_DONE_KEYS:
                        if len(_TREE_DIAG_DONE_KEYS) >= 256:
                            _TREE_DIAG_DONE_KEYS.clear()
                        _TREE_DIAG_DONE_KEYS.add(w_key)
                        try:
                            ncols = model.get_n_columns() if model is not None else -1
                            nrows = model.iter_n_children(None) if model is not None else -1
                        except Exception:
                            ncols, nrows = -1, -1
                        try:
                            mode = tsel.get_mode()
                        except Exception:
                            mode = "?"
                        diag("GtkTreeView selection diagnostics: widget=%s, mode=%s, selected paths=%r, model columns=%s, model rows=%s" % (
                            type_name(w), mode, paths, ncols, nrows))
                    # A zero-row model may be a transient tree, not
                    # the file model – let ATK/native fallbacks inspect.
                    if model is None:
                        continue
                    try:
                        if model.iter_n_children(None) == 0:
                            continue
                    except Exception as e:
                        dbg("select/_read_tree: suppressed: %s" % e)
                    names = []
                    for p in paths[:4096]:
                        try:
                            it = model.get_iter(p)
                        except Exception:
                            continue
                        val = SelectionReader._tree_row_name(
                            model, it, dir_path)
                        if val:
                            names.append(val)
                    return names
                except Exception:
                    continue
        return None


# Version: checked at load time by the entry point (previewer.py).
PREVIEWER_VERSION = "1.28.5"
dbg("previewer_select %s loaded" % PREVIEWER_VERSION)