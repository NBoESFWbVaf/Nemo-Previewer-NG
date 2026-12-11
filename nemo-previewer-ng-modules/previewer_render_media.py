#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
nemo-previewer-ng
previewer_render_media.py – Version 1.28.4

Media renderers: images and SVG (EXIF-aware), audio with player
and seek bar, video info tiles.
"""

import os
import sys
import math
import re
import select
import shutil
import signal
import struct
import subprocess
import threading
import time
import traceback

import gi

gi.require_version('Gtk', '3.0')
gi.require_version('Gdk', '3.0')
gi.require_version('Pango', '1.0')
gi.require_version('GdkPixbuf', '2.0')

from gi.repository import Gtk, Gdk, GdkPixbuf, GLib, Gio, Pango

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from previewer_util import (
    _,
    dbg,
    MAX_IMAGE_HEIGHT, format_seconds,
    _pixbuf_from_bytes,
    pack_hint,
    pack_meta_grid,
    META_SIZE_CSS_CLASS,
    cover_round_path,
    pick_icon,
)

# --- Optional modules (missing ones just reduce the previews) ---

# GStreamer for audio/video metadata (Discoverer) and playback.
# K5: imported and initialized LAZILY on the first media render –
# the Nemo start no longer pays the Gst.init registry cost.
HAVE_GST = None
Gst = None
GstPbutils = None
_MAX_MEDIA_DUR_SEC = 100 * 365 * 86400


# → REF MED-DOC-47
def _ensure_gst():
    # K5: one-shot lazy GStreamer init; the result is cached in
    # HAVE_GST (None = undecided, True/False after the first try).
    global Gst, GstPbutils, HAVE_GST
    if HAVE_GST is None:
        HAVE_GST = False
        try:
            gi.require_version('Gst', '1.0')
            gi.require_version('GstPbutils', '1.0')
            from gi.repository import Gst as _gst, GstPbutils as _pb
            _gst.init(None)
            Gst, GstPbutils = _gst, _pb
            HAVE_GST = True
            dbg("media: GStreamer initialized lazily")
        except Exception as e:
            dbg("media/_ensure_gst: suppressed: %s" % e)
    return HAVE_GST

# librsvg for the SVG preview: GdkPixbuf has had no built-in SVG
# loader since gdk-pixbuf 2.42.
HAVE_RSVG = False
try:
    gi.require_version('Rsvg', '2.0')
    from gi.repository import Rsvg
    HAVE_RSVG = True
except Exception as e:
    dbg("media/module-level: suppressed: %s" % e)

# PangoCairo + pycairo to draw the placeholder cover tile (F18).
HAVE_PANGOCAIRO = False
try:
    import cairo  # pycairo
    gi.require_version('PangoCairo', '1.0')
    from gi.repository import PangoCairo
    HAVE_PANGOCAIRO = True
except Exception as e:
    dbg("media/module-level: suppressed: %s" % e)

# K3: Cairo alone suffices for the SVG-DPI route (see _rsvg_cairo_pb):
# render_document replaces the deprecated get_pixbuf() and renders big.
HAVE_CAIRO = False
try:
    import cairo  # pycairo
    HAVE_CAIRO = True
except Exception as e:
    dbg("media/module-level: suppressed: %s" % e)

# F50: exiftool lists ALL EXIF details in the "more" window; the
# absolute path goes into the ARGV spawn (no shell, no PATH search).
# Debian package: libimage-exiftool-perl.
EXIFTOOL = shutil.which("exiftool")


# F76: MP3 frame tables for the audio bitrate row – kbit/s by
# header bitrate index, keyed by the version bits (3 = MPEG1).
_MP3_BITRATES = {
    3: (0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224,
        256, 320, 0),
    2: (0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144,
        160, 0),
    0: (0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144,
        160, 0),
}
_MP3_RATES = {3: (44100, 48000, 32000), 2: (22050, 24000, 16000),
              0: (11025, 12000, 8000)}


# → REF MED-BITRATE-1
def _mp3_frame_at(data, off):
    # F76: parse one frame header; returns (kbit/s, frame size)
    # or None when the header is not plausible.
    if off + 4 > len(data):
        return None
    h = data[off:off + 4]
    if h[0] != 0xFF or h[1] & 0xE0 != 0xE0:
        return None
    ver, layer = (h[1] >> 3) & 0x03, (h[1] >> 1) & 0x03
    bri, sri = h[2] >> 4, (h[2] >> 2) & 0x03
    if ver == 1 or layer != 1 or bri in (0, 15) or sri == 3:
        return None
    kbps = _MP3_BITRATES[ver][bri]
    rate = _MP3_RATES[ver][sri]
    per_frame = 144 if ver == 3 else 72
    size = per_frame * kbps * 1000 // rate + (h[2] & 0x01)
    return kbps, size


def _mp3_bitrate_mode(path):
    # F76/P5: CBR/VBR detection without a dependency – single open +
    # fstat, C-level 0xFF sync jumps, and proper seek past large ID3v2
    # tags (e.g. embedded covers >64 KB).
    try:
        with open(path, "rb") as fh:
            size = os.fstat(fh.fileno()).st_size
            head = fh.read(65536)
            if len(head) >= 10 and head[:3] == b"ID3":
                skip = 10 + (((head[6] & 0x7F) << 21)
                             | ((head[7] & 0x7F) << 14)
                             | ((head[8] & 0x7F) << 7)
                             | (head[9] & 0x7F))
                if skip < len(head):
                    head = head[skip:]
                elif skip < size and skip <= 16 * 1024 * 1024:
                    fh.seek(skip)
                    head = fh.read(65536)
                else:
                    return None, None
            pos, first = 0, None
            limit = len(head) - 4
            while pos < limit:
                pos = head.find(b"\xff", pos, limit)
                if pos < 0:
                    break
                first = _mp3_frame_at(head, pos)
                if first:
                    break
                pos += 1
            if not first:
                return None, None
            win = head[pos + 4:pos + 4 + 96]
            if win.find(b"Xing") >= 0 or win.find(b"VBRI") >= 0:
                return "VBR", None
            if win.find(b"Info") >= 0:
                return "CBR", first[0]
            fh.seek(max(0, size - 131072))
            tail = fh.read(131072)
        if tail[-128:-125] == b"TAG":
            tail = tail[:-128]
        tpos = len(tail) - 4
        while tpos >= 0:
            tpos = tail.rfind(b"\xff", 0, tpos + 1)
            if tpos < 0:
                break
            last = _mp3_frame_at(tail, tpos)
            if last:
                return ("CBR", first[0]) if last[0] == first[0] else (
                    "VBR", None)
            tpos -= 1
        return None, first[0]
    except Exception as e:
        dbg("media/_mp3_bitrate_mode: suppressed: %s" % e)
        return None, None


# Process state for media probing (convention: module dict, no
# global): was the GI warm-up already done?
_MEDIA_STATE = {"warmed": False}


# → REF MED-DOC-1
def _media_gi_warmup():
    if _MEDIA_STATE["warmed"]:
        return
    _MEDIA_STATE["warmed"] = True

    def _touch(base, dotted):
        # Lazy path resolution: a missing symbol (e.g. Gst.PlayFlags
        # is absent from the Mint 22 binding) must never raise here.
        try:
            obj = base
            for part in dotted.split("."):
                obj = getattr(obj, part)
        except Exception as e:
            dbg("media/_touch: suppressed: %s" % e)

    for dotted in ("Discoverer.discover_uri",
                   "Discoverer.discover_uri_sync",
                   "DiscovererInfo.get_duration",
                   "DiscovererInfo.get_tags"):
        _touch(GstPbutils, dotted)
    for dotted in ("TagList.get_string",
                   "TagList.get_sample",
                   "Sample.get_buffer",
                   "Buffer.extract_dup",
                   "ElementFactory",
                   "State.PAUSED",
                   "State.PLAYING",
                   "State.NULL",
                   "SeekFlags.FLUSH",
                   "Format.TIME",
                   "Element.set_state",
                   "Element.get_state"):
        _touch(Gst, dotted)


# 0.9.2 (audit "buffer overflow/OOM"): caps against decompression
# and decoding bombs – crafted files must never blow up Nemo.
_IMAGE_FILE_CAP = 64 * 1024 * 1024   # image file: raw bytes before decoding
_MEDIA_IMAGE_CAP = 32 * 1024 * 1024  # embedded cover from media tags

# --- F36: photo metadata (EXIF) with stdlib only -----------------------------

_EXIF_TYPE_SIZE = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 7: 1, 9: 4, 10: 8}
# P5: only extract the EXIF/GPS/sub-IFD tags actually displayed,
# skipping huge MakerNote/thumbnail blobs during IFD traversal.
_EXIF_WANTED_TAGS = frozenset((
    0x0001, 0x0002, 0x0003, 0x0004,          # GPS lat/lon + refs
    0x010F, 0x0110, 0x0132,                  # Make, Model, DateTime
    0x829A, 0x829D,                          # ExposureTime, FNumber
    0x8769, 0x8825,                          # ExifIFD, GPSInfo pointers
    0x8827, 0x8833,                          # ISOSpeedRatings, ISOSpeed
    0x9003, 0x9004,                          # DateTimeOriginal/Digitized
    0x9201, 0x9202, 0x920A,                  # Shutter/Aperture/FocalLength
    0xA002, 0xA003, 0xA405,                  # PixelX/YDimension, Focal35mm
))
_EXIF_TAG_VALUE_CAP = 4096
_EXIF_HEAD_SCAN = 262144


# → REF MED-DOC-2
def _exif_read_ifd(data, base, bo, off, out, depth=0):
    # → REF MED-EXIF-1
    try:
        n = struct.unpack_from(bo + "H", data, off)[0]
        if n > 512 or off + 2 + n * 12 > len(data):
            return                      # B7: bomb cap
        for i in range(n):
            e = off + 2 + i * 12
            tag, typ, cnt = struct.unpack_from(bo + "HHI", data, e)
            if tag not in _EXIF_WANTED_TAGS:
                continue
            size = _EXIF_TYPE_SIZE.get(typ, 1) * cnt
            if size <= 0 or size > _EXIF_TAG_VALUE_CAP:
                continue
            if size <= 4:
                val = data[e + 8:e + 8 + size]
            else:
                vo = base + struct.unpack_from(bo + "I", data, e + 8)[0]
                if vo + size > len(data):
                    continue
                val = data[vo:vo + size]
            out[tag] = (typ, val)
        for tag in (0x8769, 0x8825):
            if tag in out and depth < 2:
                try:
                    sub = base + struct.unpack(bo + "I", out[tag][1])[0]
                    _exif_read_ifd(data, base, bo, sub, out, depth + 1)
                except Exception as e:
                    dbg("media/_exif_read_ifd: suppressed: %s" % e)
    except Exception as e:
        dbg("media/_exif_read_ifd: suppressed: %s" % e)


# → REF MED-DOC-3
def _exif_str(entry):
    if not entry or entry[0] != 2:
        return None
    try:
        return (entry[1].decode("utf-8", "replace")
                .rstrip("\x00").strip() or None)
    except Exception:
        return None


# → REF MED-DOC-4
def _exif_num(entry, bo):
    if not entry:
        return None
    typ, val = entry
    try:
        if typ == 3 and len(val) >= 2:
            return struct.unpack_from(bo + "H", val)[0]
        if typ == 4 and len(val) >= 4:
            return struct.unpack_from(bo + "I", val)[0]
    except Exception as e:
        dbg("media/_exif_num: suppressed: %s" % e)
    return None


# → REF MED-DOC-5
def _exif_frac(entry, bo):
    if not entry:
        return None
    typ, val = entry
    try:
        if typ in (5, 10) and len(val) >= 8:
            fmt = bo + ("ii" if typ == 10 else "II")
            n, d = struct.unpack_from(fmt, val)
            return float(n) / d if d else None
    except Exception as e:
        dbg("media/_exif_frac: suppressed: %s" % e)
    return None


# → REF MED-DOC-6
def _exif_dms(tags, tag, bo):
    entry = tags.get(tag)
    if not entry or entry[0] != 5 or len(entry[1]) < 24:
        return None
    try:
        n = struct.unpack_from(bo + "IIIIII", entry[1])
        g = n[0] / n[1] if n[1] else 0.0
        m = n[2] / n[3] if n[3] else 0.0
        s = n[4] / n[5] if n[5] else 0.0
        return g + m / 60.0 + s / 3600.0
    except Exception:
        return None


# F38: standard XMP namespaces – anything BEYOND counts as
# "user-defined" and lands in its own table row here.
_XMP_STD = {"exif", "tiff", "x", "xmp", "xmpMM", "xmpBJ", "xmpRights",
            "xmpDM", "xap", "xapMM", "xapBJ", "xapRights", "dc",
            "photoshop", "Iptc4xmpCore", "Iptc", "aux", "crs", "crss",
            "lr", "rdf", "xml", "xmlns", "xsi", "stEvt", "stRef",
            "stDim", "MicrosoftPhoto", "pdf", "xmpTPg", "xmpGImg"}


# P5: precompiled XMP regexes + packet size cap against unbounded scans.
_XMP_TAG_RE = re.compile(r"<[^>]+>")
_XMP_LOC_ATTR_RE = re.compile(r'<[^>]*Iptc4xmpCore:Location="([^"]+)"')
_XMP_LOC_ELEM_RE = re.compile(
    r"<Iptc4xmpCore:Location>(.*?)</Iptc4xmpCore:Location>", re.S)
_XMP_ELEM_RE = re.compile(r"<(\w+):(\w+)[^>]*>")
_XMP_ATTR_RE = re.compile(r'(\w+):(\w+)="([^"]+)"')
_XMP_MAX_BYTES = 512 * 1024


# → REF MED-DOC-7
def _xmp_clean(val):
    if "<" in val:
        val = _XMP_TAG_RE.sub(" ", val)
    if "&" in val:
        for a, b in (("&amp;", "&"), ("&lt;", "<"), ("&gt;", ">"),
                     ("&quot;", '"'), ("&apos;", "'")):
            val = val.replace(a, b)
    return " ".join(val.split())[:120]


# → REF MED-DOC-8
def _xmp_parse(data):
    # → REF MED-XMP-1
    out = {}
    try:
        pos = data.find(b"http://ns.adobe.com/xap/1.0/", 0, 262144)
        if pos < 0:
            return out
        start = data.find(b"<x:xmpmeta", pos, pos + 65536)
        if start < 0:
            return out
        end = data.find(b"</x:xmpmeta>", start, start + _XMP_MAX_BYTES)
        if end < 0 or end <= start:
            return out
        xmp = data[start:end + 12].decode("utf-8", "replace")
        # F38: "Location" – textual place from IPTC Core (digikam,
        # Lightroom); Adobe tools may write simple values as attributes.
        if "Iptc4xmpCore:Location" in xmp:
            m = _XMP_LOC_ATTR_RE.search(xmp) or _XMP_LOC_ELEM_RE.search(xmp)
            if m:
                loc = _xmp_clean(m.group(1))
                if loc:
                    out["Location"] = loc
        # F38: user-defined fields – element form: opening tags and
        # matching end tags, never one nested match (→ REF MED-XMP-1).
        custom = {}
        for m in _XMP_ELEM_RE.finditer(xmp):
            pfx, name = m.group(1), m.group(2)
            if pfx in _XMP_STD or name in _XMP_STD:
                continue
            close = xmp.find("</%s:%s>" % (pfx, name), m.end())
            if close < 0:
                continue
            val = _xmp_clean(xmp[m.end():close])
            if val:
                custom.setdefault("%s:%s" % (pfx, name), val)
                if len(custom) >= 10:
                    break
        # F38: user-defined fields – attribute form (simple values
        # without their own element, preferred by Adobe tools).
        if len(custom) < 10:
            for m in _XMP_ATTR_RE.finditer(xmp):
                pfx, name, val = m.group(1), m.group(2), m.group(3)
                if pfx in _XMP_STD or name in _XMP_STD:
                    continue
                val = _xmp_clean(val)
                if val:
                    custom.setdefault("%s:%s" % (pfx, name), val)
                    if len(custom) >= 10:
                        break
        for key, val in custom.items():
            out[key] = val
    except Exception as e:
        dbg("media/_xmp_parse: suppressed: %s" % e)
    return out


# → REF MED-DOC-9
def _exif_valid(data, base, bo, magic):
    try:
        if magic and struct.unpack_from(bo + "H", data,
                                        base + 2)[0] != 42:
            return False
        off = struct.unpack_from(bo + "I", data, base + 4)[0]
        if off < 8:
            return False
        cnt = struct.unpack_from(bo + "H", data, base + off)[0]
        return 0 < cnt <= 4096 and base + off + 2 + cnt * 12 <= len(data)
    except Exception:
        return False


# → REF MED-DOC-10
def _exif_iter_bases(data):
    # → REF MED-EXIF-3 / P5: lazy two-phase candidate generator –
    # Phase 0 checks byte 0 (TIFF/RAW), Phase 1 scans the first 256 KB
    # (JPEG/PNG/WebP/HEIC), Phase 2 falls back to the remainder ONLY if
    # earlier candidates yielded no EXIF tags (avoids 5x 64 MB scans).
    seen = set()
    nul = b"\x00"
    marker = b"Exif\x00\x00"
    n = len(data)

    def _check(base, bo, magic):
        if base in seen or not _exif_valid(data, base, bo, magic):
            return None
        seen.add(base)
        return (base, magic)

    # Phase 0: O(1) direct TIFF/RAW header at offset 0.
    if n >= 8:
        head4 = data[:4]
        if head4 == b"II*\x00":
            hit = _check(0, "<", True)
            if hit is not None:
                yield hit
        elif head4 == b"MM\x00*":
            hit = _check(0, ">", True)
            if hit is not None:
                yield hit
        elif head4 in (b"IIRO", b"IIRS"):
            hit = _check(0, "<", False)
            if hit is not None:
                yield hit

    def _scan_window(start, end):
        # 1. "Exif\0\0" marker with optional padding before TIFF header.
        pos = data.find(marker, start, end)
        while pos >= 0:
            base = pos + 6
            stop = min(base + 16, n)
            while base < stop and data[base:base + 1] in (nul, b" "):
                base += 1
            head = data[base:base + 2]
            hit = _check(base, "<" if head == b"II" else ">", True)
            if hit is not None:
                yield hit
            pos = data.find(marker, pos + 1, end)
        # 2. Direct TIFF heads (II*/MM*).
        for pat, bo in ((b"II*\x00", "<"), (b"MM\x00*", ">")):
            pos = data.find(pat, start, end)
            while pos >= 0:
                hit = _check(pos, bo, True)
                if hit is not None:
                    yield hit
                pos = data.find(pat, pos + 1, end)
        # 3. Olympus ORF: IIRO/IIRS without 42 magic.
        for pat in (b"IIRO", b"IIRS"):
            pos = data.find(pat, start, end)
            while pos >= 0:
                hit = _check(pos, "<", False)
                if hit is not None:
                    yield hit
                pos = data.find(pat, pos + 1, end)

    head_end = min(n, _EXIF_HEAD_SCAN)
    yield from _scan_window(0, head_end)
    if n > head_end:
        yield from _scan_window(max(0, head_end - 16), n)


def _exif_bases(data):
    return list(_exif_iter_bases(data))


# → REF MED-DOC-11
def _exif_parse(data):
    # → REF MED-EXIF-2 (F42: Kandidaten-Schleife, P5: lazy stop on first hit)
    tried = 0
    for base, magic in _exif_iter_bases(data):
        tried += 1
        out = _exif_parse_at(data, base, magic)
        if out:
            dbg("EXIF: hit on candidate %d (base %d)" % (tried, base))
            return out
    dbg("EXIF: %d candidate(s), no tags" % tried)
    return {}


# → REF MED-DOC-12
def _exif_bo(data, base, magic):
    head = data[base:base + 2]
    if head == b"MM":
        bo = ">"
    elif head == b"II":
        bo = "<"
    else:
        return None
    if magic and struct.unpack_from(bo + "H", data,
                                    base + 2)[0] != 42:
        return None
    return bo


# → REF MED-DOC-13
def _exif_camera(tags, out):
    make = _exif_str(tags.get(0x010F))
    model = _exif_str(tags.get(0x0110))
    if model:
        if make and model.lower().startswith(make.lower()):
            out["Camera"] = model
        elif make:
            out["Camera"] = "%s %s" % (make, model)
        else:
            out["Camera"] = model


def _exif_date(tags, out):
    # F36: date taken – original before digitized before file
    # date; makers may write the real date in only one spot.
    for tag in (0x9003, 0x9004, 0x0132):
        dt = _exif_str(tags.get(tag))
        if dt and len(dt) >= 16 and dt[4] == ":" and dt[7] == ":":
            out["Date taken"] = "%s.%s.%s %s" % (
                dt[8:10], dt[5:7], dt[0:4], dt[11:16])
            return


def _exif_exposure(tags, bo, out):
    # F36: exposure time – direct value, else APEX time value
    # (t = 2^-av; some compacts only write that one).
    t = _exif_frac(tags.get(0x829A), bo)
    if t is None:
        av = _exif_frac(tags.get(0x9201), bo)
        if av is not None:
            t = 2.0 ** -av
    if not t:
        return
    if t < 1.0:
        out["Exposure time"] = "1/%d s" % max(2, round(1.0 / t))
    elif t == int(t):
        out["Exposure time"] = "%d s" % int(t)
    else:
        out["Exposure time"] = "%.1f s" % t


def _exif_aperture(tags, bo, out):
    # F36: aperture – FNumber, else APEX opening (N = 2^(av/2)).
    fn = _exif_frac(tags.get(0x829D), bo)
    if fn is None:
        av = _exif_frac(tags.get(0x9202), bo)
        if av is not None:
            fn = 2.0 ** (av / 2.0)
    if fn:
        out["Aperture"] = "f/%.1f" % fn


def _exif_focal(tags, bo, out):
    # F36: "zoom" as focal length, plus 35 mm equivalent when it
    # differs (full-frame cameras carry no own tag).
    fl = _exif_frac(tags.get(0x920A), bo)
    fl35 = _exif_num(tags.get(0xA405), bo)
    if fl:
        txt = "%g mm" % fl
        if fl35 and abs(fl35 - fl) > 0.5:
            txt += " (%d mm equiv.)" % fl35
        out["Focal length"] = txt
    elif fl35:
        out["Focal length"] = "%d mm" % fl35


def _exif_iso_size(tags, bo, out):
    # F36: ISO – classic ISOSpeedRatings, else ISOSpeed.
    iso = _exif_num(tags.get(0x8827), bo)
    if iso is None:
        iso = _exif_num(tags.get(0x8833), bo)
    if iso:
        out["ISO"] = str(iso)
    # F42 (RAW): pixel dimensions – the only size source without
    # decoding (A002/A003 from the ExifIFD).
    pw = _exif_num(tags.get(0xA002), bo)
    ph = _exif_num(tags.get(0xA003), bo)
    if pw and ph:
        out["Dimensions"] = "%d × %d px" % (pw, ph)


def _exif_place(tags, bo, out):
    # F36: location – GPS deg/min/sec to decimal degrees; the
    # reference letters (N/S, E/W) come from the GPS tags.
    lat = _exif_dms(tags, 0x0002, bo)
    lon = _exif_dms(tags, 0x0004, bo)
    if lat is not None and lon is not None:
        lr = (_exif_str(tags.get(0x0001)) or "N")[:1]
        lor = (_exif_str(tags.get(0x0003)) or "E")[:1]
        out["Coordinates"] = "%.4f° %s, %.4f° %s" % (
            abs(lat), lr, abs(lon), lor)


# → REF MED-DOC-14
def _exif_parse_at(data, base, magic=True):
    out = {}
    try:
        bo = _exif_bo(data, base, magic)
        if bo is None:
            return out
        ifd0 = base + struct.unpack_from(bo + "I", data, base + 4)[0]
        tags = {}
        _exif_read_ifd(data, base, bo, ifd0, tags)
        _exif_camera(tags, out)
        _exif_date(tags, out)
        _exif_exposure(tags, bo, out)
        _exif_aperture(tags, bo, out)
        _exif_focal(tags, bo, out)
        _exif_iso_size(tags, bo, out)
        _exif_place(tags, bo, out)
    except Exception as exc:
        dbg("EXIF parse failed: %s" % exc)
    return out


# → REF MED-DOC-15
def _exif_rows(exif, xmp):
    rows = []
    for key in ("Date taken", "Coordinates"):
        if exif and key in exif:
            rows.append((_(key), exif[key]))
    if xmp and xmp.get("Location"):
        rows.append((_("Location"), xmp["Location"]))
    for key in ("Camera", "Exposure time", "Focal length",
                "Aperture", "ISO"):
        if exif and key in exif:
            rows.append((_(key), exif[key]))
    return rows


def _tags_table_widget():
    # F61/F50 design (user wishes 2026-11-03): shared two-column
    # tag table for the media "more" views; F66 II packs it into
    # the aux column - whose ScrolledWindow does the scrolling.
    store = Gtk.ListStore(str, str)
    view = Gtk.TreeView(model=store)
    # F69: class carries the configurable info table font size.
    view.get_style_context().add_class(META_SIZE_CSS_CLASS)
    view.get_selection().set_mode(Gtk.SelectionMode.NONE)
    # Subtle table lines: set_enable_grid_lines is not mapped in
    # every PyGObject build – the property is the portable path.
    try:
        view.set_property("enable-grid-lines",
                          Gtk.TreeViewGridLines.BOTH)
    except Exception as e:
        # Fallback for builds without the grid-lines property:
        # subtle alternating row banding instead of lines.
        dbg("media/_tags_table_widget: grid lines off: %s" % e)
        try:
            view.set_rules_hint(True)
        except Exception as e2:
            dbg("media/_tags_table_widget: rules off: %s" % e2)
    view.set_margin_top(10)
    view.set_margin_bottom(10)
    view.set_margin_start(10)
    view.set_margin_end(10)
    tag_rend = Gtk.CellRendererText()
    # User wishes: bold tag names (700 = PANGO_WEIGHT_BOLD – the
    # numeric value avoids an extra Pango import).
    tag_rend.set_property("weight", 700)
    tag_col = Gtk.TreeViewColumn("Tag", tag_rend, text=0)
    tag_col.set_resizable(True)
    tag_col.set_min_width(140)
    val_rend = Gtk.CellRendererText()
    val_rend.set_property("wrap-width", 460)
    # User wishes: italic values (2 = PANGO_STYLE_ITALIC).
    val_rend.set_property("style", 2)
    val_col = Gtk.TreeViewColumn("Value", val_rend, text=1)
    val_col.set_expand(True)
    val_col.set_resizable(True)
    view.append_column(tag_col)
    view.append_column(val_col)
    store.append([_("Info:"), _("collecting – one moment …")])
    return view, store


_EXIFTOOL_TIMEOUT_SEC = 10.0         # S8: hard wall-clock timeout
_EXIFTOOL_MAX_BYTES = 512 * 1024     # S8: stdout cap (512 KB)


def _exiftool_kill_reap(proc):
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except Exception:
        try:
            proc.kill()
        except Exception:
            pass
    try:
        proc.wait(timeout=2.0)
    except Exception:
        pass


def _exiftool_tag_rows(path, cancel_cb=None):
    # F61/F50/S8/P5: exiftool lines "Tag : value" split at the FIRST
    # colon, both sides stripped, 500-row cap, with `--`, 10 s
    # timeout, 512 KB stdout cap, and live cancellation on selection
    # switch / panel destroy so obsolete Perl workers are reaped fast.
    rows = []
    if not EXIFTOOL or not path or not os.path.isfile(path):
        return rows
    if cancel_cb is not None and cancel_cb():
        return rows
    capped = False
    timed_out = False
    cancelled = False
    proc = None
    try:
        proc = subprocess.Popen(
            [EXIFTOOL, "--", os.path.abspath(path)],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
            close_fds=True,
        )
        chunks = []
        total = 0
        deadline = time.monotonic() + _EXIFTOOL_TIMEOUT_SEC
        fd = proc.stdout.fileno()
        poller = select.poll()
        poller.register(fd, select.POLLIN)
        while True:
            if cancel_cb is not None and cancel_cb():
                cancelled = True
                break
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                timed_out = True
                break
            poll_ms = max(1, int(remaining * 1000))
            if cancel_cb is not None and poll_ms > 150:
                poll_ms = 150
            events = poller.poll(poll_ms)
            if not events:
                if cancel_cb is not None and cancel_cb():
                    cancelled = True
                    break
                if time.monotonic() >= deadline:
                    timed_out = True
                    break
                continue
            want = min(8192, _EXIFTOOL_MAX_BYTES - total + 1)
            data = os.read(fd, want)
            if not data:
                break
            if total + len(data) > _EXIFTOOL_MAX_BYTES:
                chunks.append(data[:_EXIFTOOL_MAX_BYTES - total])
                total = _EXIFTOOL_MAX_BYTES
                capped = True
                break
            chunks.append(data)
            total += len(data)
        if cancelled:
            return rows
        text = b"".join(chunks).decode("utf-8", "replace")
        if capped and text and not text.endswith(("\n", "\r")):
            nl = text.rfind("\n")
            text = text[:nl] if nl >= 0 else ""
    except Exception as exc:
        dbg("media/_exiftool_tag_rows: suppressed: %s" % exc)
        text = "exiftool failed: %s" % exc
    finally:
        if proc is not None:
            try:
                if proc.stdout is not None:
                    proc.stdout.close()
            except Exception:
                pass
            if timed_out or capped or cancelled:
                _exiftool_kill_reap(proc)
            else:
                try:
                    proc.wait(timeout=1.0)
                except Exception:
                    _exiftool_kill_reap(proc)
    for line in text.splitlines():
        name, sep, val = line.partition(":")
        if sep:
            rows.append((name.strip() + ":", val.strip()))
    if len(rows) > 500:
        extra = len(rows) - 500
        rows = rows[:500]
        rows.append(("…", _("(%d more tags – capped)") % extra))
    elif timed_out and not rows:
        rows.append(("exiftool:", "timed out"))
    elif capped or timed_out:
        rows.append(("…", "…"))
    return rows


# P5: static placeholder cover cache (audio/video tiles are invariant
# across files; caching skips repeated 640x640 Cairo/PangoCairo paints).
_PLACEHOLDER_CACHE = {}
_SHADOWED_PLACEHOLDER_CACHE = {}
_MEDIA_COVER_DECODE_MAX = 640

# 1.25.0: interactive image zoom, 1:1 loupe & lossless transform constants.
_IMG_ZOOM_MIN = 0.1
_IMG_ZOOM_MAX = 8.0
_IMG_ZOOM_STEPS = (
    0.1, 0.15, 0.25, 0.33, 0.5, 0.67, 0.75,
    1.0, 1.25, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0,
)
_IMG_ZOOM_WHEEL_STEP = 1.15
_IMG_ZOOM_MAX_DIM = 4096
_IMG_TOOLBAR_PAD = 34


def _img_zoom_clamp(zoom):
    return max(_IMG_ZOOM_MIN, min(_IMG_ZOOM_MAX, float(zoom)))


def _img_zoom_next_step(cur_z, direction):
    cur_z = float(cur_z)
    if direction > 0:
        for step in _IMG_ZOOM_STEPS:
            if step > cur_z * 1.02:
                return step
        return _IMG_ZOOM_MAX
    for step in reversed(_IMG_ZOOM_STEPS):
        if step < cur_z * 0.98:
            return step
    return _IMG_ZOOM_MIN


def _xform_compose_rotate(rot, flip_h, delta):
    """Compose viewer-space rotation (+90 CW or -90 CCW) onto canonical
    transform T(rot, flip_h) = Flip_H(flip_h) o Rot_CW(rot)."""
    if flip_h:
        rot = (rot - delta) % 360
    else:
        rot = (rot + delta) % 360
    return rot, flip_h


def _xform_compose_flip(rot, flip_h):
    """Compose viewer-space horizontal flip onto T(rot, flip_h)."""
    return rot, (not flip_h)


def _apply_pixbuf_xform(pb, rot, flip_h):
    """Apply canonical lossless transform T(rot, flip_h) to a GdkPixbuf."""
    if pb is None:
        return None
    rot = rot % 360
    if rot == 90:
        pb = pb.rotate_simple(GdkPixbuf.PixbufRotation.CLOCKWISE)
    elif rot == 180:
        pb = pb.rotate_simple(GdkPixbuf.PixbufRotation.UPSIDEDOWN)
    elif rot == 270:
        pb = pb.rotate_simple(GdkPixbuf.PixbufRotation.COUNTERCLOCKWISE)
    if flip_h and pb is not None:
        pb = pb.flip(True)
    return pb


def _rsvg_render_size(handle, tw, th):
    if not HAVE_CAIRO or handle is None or tw <= 0 or th <= 0:
        return None
    try:
        surface = cairo.ImageSurface(cairo.FORMAT_ARGB32, int(tw), int(th))
        ctx = cairo.Context(surface)
        handle.render_document(ctx, Rsvg.Rectangle(
            x=0.0, y=0.0, width=float(tw), height=float(th)))
        return Gdk.pixbuf_get_from_surface(surface, 0, 0, int(tw), int(th))
    except Exception:
        return None


# ========================== Renderer: media =================================


# → REF MED-DOC-16
class MediaRendererMixin:
    # F50/F61/F62/F66 "more" view state: ONE aux view per panel
    # (user wish) – class defaults, instance values on first use.
    _tags_title = None
    _tags_store = None
    _tags_gen = 0
    _image_gen = 0
    _media_gen = 0
    _pos_last_sec = -1
    _img_view = None

    # → REF MED-DOC-17
    def _pack_image_capped(self, scroll, controls=None):
        # → REF MED-SPLIT-1
        top = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        # F38 strip fix: never align=CENTER the ScrolledWindow (it
        # shrinks to ~0); halign/valign CENTER on the viewport child instead.
        try:
            vp = scroll.get_child()
            child = vp.get_child() if vp is not None else None
            if child is not None:
                child.set_halign(Gtk.Align.CENTER)
                child.set_valign(Gtk.Align.CENTER)
        except Exception as e:
            dbg("media/_pack_image_capped: suppressed: %s" % e)
        top.pack_start(scroll, True, True, 0)
        if controls is not None:
            top.pack_start(controls, False, False, 0)
        bottom = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        # F38: info area – _meta_grid packs the image table here.
        self._image_info_box = bottom
        top.set_size_request(-1,
                             max(80, int(self._preview_height() * 0.6)))
        top.connect("size-allocate", self._image_split_sync)
        # F38: expand=False keeps the height at the 60% request –
        # expand/fill in a vertical GtkBox only affect the HEIGHT.
        self._content.pack_start(top, False, True, 0)
        sep = Gtk.Separator.new(Gtk.Orientation.HORIZONTAL)
        sep.set_margin_top(8)
        sep.set_margin_bottom(8)
        self._content.pack_start(sep, False, True, 0)
        self._content.pack_start(bottom, True, True, 0)

    def _make_img_tool_btn(self, icon_names, fallback, tooltip, callback):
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

    def _attach_image_controls(self, scroll, item, path=None,
                               orig_dims=None, svg_handle=None):
        src = item["src"]
        sw = src.get_width() if src is not None else 1
        sh = src.get_height() if src is not None else 1
        ow, oh = orig_dims if orig_dims else (sw, sh)
        ow = max(1, int(ow))
        oh = max(1, int(oh))
        item["orig_w"] = ow
        item["orig_h"] = oh
        item["hpad"] = _IMG_TOOLBAR_PAD
        item["zoom"] = None
        item["on_scale"] = self._img_update_bar

        # Wrap Gtk.Image inside a transparent EventBox so mouse drag-panning
        # and double-click events work on the NO_WINDOW Gtk.Image without
        # disturbing the Viewport's panel background CSS.
        ebox = None
        try:
            vp = scroll.get_child()
            img = vp.get_child() if vp is not None else None
            if vp is not None and img is not None:
                vp.remove(img)
                ebox = Gtk.EventBox()
                ebox.set_visible_window(False)
                img.set_halign(Gtk.Align.CENTER)
                img.set_valign(Gtk.Align.CENTER)
                ebox.add(img)
                ebox.set_halign(Gtk.Align.CENTER)
                ebox.set_valign(Gtk.Align.CENTER)
                ebox.add_events(
                    Gdk.EventMask.BUTTON_PRESS_MASK
                    | Gdk.EventMask.BUTTON_RELEASE_MASK
                    | Gdk.EventMask.POINTER_MOTION_MASK
                )
                ebox.connect("button-press-event", self._on_img_btn_press)
                ebox.connect("button-release-event", self._on_img_btn_release)
                ebox.connect("motion-notify-event", self._on_img_motion)
                vp.add(ebox)
        except Exception as e:
            dbg("media/_attach_image_controls: ebox wrap suppressed: %s" % e)

        try:
            scroll.add_events(
                Gdk.EventMask.SCROLL_MASK | Gdk.EventMask.SMOOTH_SCROLL_MASK)
            scroll.connect("scroll-event", self._on_img_scroll)
        except Exception as e:
            dbg("media/_attach_image_controls: scroll hook suppressed: %s" % e)

        bar = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=2)
        bar.set_halign(Gtk.Align.CENTER)
        bar.set_margin_top(4)
        bar.set_margin_bottom(2)

        btn_out = self._make_img_tool_btn(
            ("zoom-out-symbolic", "zoom-out"), "zoom-out",
            _("Zoom out"), lambda *a: self._img_zoom_step(-1))
        lbl_zoom = Gtk.Label(label="100 %")
        lbl_zoom.get_style_context().add_class("dim-label")
        lbl_zoom.set_width_chars(5)
        lbl_zoom.set_xalign(0.5)
        lbl_zoom.set_tooltip_text(_("Current zoom level"))
        btn_in = self._make_img_tool_btn(
            ("zoom-in-symbolic", "zoom-in"), "zoom-in",
            _("Zoom in"), lambda *a: self._img_zoom_step(+1))
        btn_fit = self._make_img_tool_btn(
            ("zoom-fit-best-symbolic", "zoom-fit-best"), "zoom-fit-best",
            _("Fit to panel"), lambda *a: self._img_set_zoom(None))
        btn_100 = self._make_img_tool_btn(
            ("zoom-original-symbolic", "zoom-original"), "zoom-original",
            _("Original size (100%)"), lambda *a: self._img_set_zoom(1.0))

        vsep = Gtk.Separator.new(Gtk.Orientation.VERTICAL)
        vsep.set_margin_top(4)
        vsep.set_margin_bottom(4)
        vsep.set_margin_start(3)
        vsep.set_margin_end(3)

        btn_rot_l = self._make_img_tool_btn(
            ("object-rotate-left-symbolic", "object-rotate-left"),
            "object-rotate-left",
            _("Rotate 90° left"), lambda *a: self._img_rotate(-90))
        btn_rot_r = self._make_img_tool_btn(
            ("object-rotate-right-symbolic", "object-rotate-right"),
            "object-rotate-right",
            _("Rotate 90° right"), lambda *a: self._img_rotate(90))
        btn_flip_h = self._make_img_tool_btn(
            ("object-flip-horizontal-symbolic", "object-flip-horizontal"),
            "object-flip-horizontal",
            _("Flip horizontally"), lambda *a: self._img_flip_h())

        for w in (btn_out, lbl_zoom, btn_in, btn_fit, btn_100,
                  vsep, btn_rot_l, btn_rot_r, btn_flip_h):
            bar.pack_start(w, False, False, 0)

        hires_loaded = (
            svg_handle is None and sw >= min(ow, _IMG_ZOOM_MAX_DIM)
            and sh >= min(oh, _IMG_ZOOM_MAX_DIM))
        self._img_view = {
            "item": item,
            "path": path,
            "gen": getattr(self, "_image_gen", 0),
            "svg_handle": svg_handle,
            "hires_loaded": hires_loaded,
            "hires_loading": False,
            "rot": 0,
            "flip_h": False,
            "lbl_zoom": lbl_zoom,
            "btn_fit": btn_fit,
            "btn_100": btn_100,
            "btn_in": btn_in,
            "btn_out": btn_out,
            "ebox": ebox,
            "drag": None,
        }
        self._img_update_bar()
        return bar

    def _img_current_zoom(self, st):
        item = st["item"]
        ow = float(item.get("orig_w") or 1)
        dw = item.get("disp_w")
        if item.get("zoom") is not None:
            if dw:
                return max(0.01, float(dw) / ow)
            return float(item["zoom"])
        if dw:
            return max(0.01, float(dw) / ow)
        src = item.get("src")
        if src is not None:
            return max(0.01, float(src.get_width()) / ow)
        return 1.0

    def _img_set_cursor(self, st, name):
        ebox = st.get("ebox")
        if ebox is None:
            return
        try:
            win = ebox.get_window()
            if win is None:
                return
            if not name:
                win.set_cursor(None)
                return
            disp = win.get_display()
            cur = Gdk.Cursor.new_from_name(disp, name)
            win.set_cursor(cur)
        except Exception:
            pass

    def _img_is_pannable(self, st):
        item = st["item"]
        if item.get("zoom") is None:
            return False
        try:
            scroll = item["scroll"]
            hadj = scroll.get_hadjustment()
            vadj = scroll.get_vadjustment()
            if hadj is not None and hadj.get_upper() > hadj.get_page_size() + 1:
                return True
            if vadj is not None and vadj.get_upper() > vadj.get_page_size() + 1:
                return True
        except Exception:
            pass
        return False

    def _img_update_bar(self):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return
        item = st["item"]
        zoom = item.get("zoom")
        cur_z = self._img_current_zoom(st)
        pct = max(1, int(round(cur_z * 100.0)))
        try:
            st["lbl_zoom"].set_text("%d %%" % pct)
            st["btn_fit"].set_sensitive(zoom is not None)
            st["btn_100"].set_sensitive(
                not (zoom is not None and abs(zoom - 1.0) < 0.005))
            st["btn_out"].set_sensitive(cur_z > _IMG_ZOOM_MIN + 1e-3)
            st["btn_in"].set_sensitive(cur_z < _IMG_ZOOM_MAX - 1e-3)
        except Exception as e:
            dbg("media/_img_update_bar: suppressed: %s" % e)
        if not st.get("drag"):
            self._img_set_cursor(
                st, "grab" if self._img_is_pannable(st) else None)

    def _img_maybe_upgrade_hires(self, st, want_w, want_h):
        item = st["item"]
        src = item.get("src")
        if src is None:
            return
        sw, sh = src.get_width(), src.get_height()
        target_w = min(int(want_w), _IMG_ZOOM_MAX_DIM)
        target_h = min(int(want_h), _IMG_ZOOM_MAX_DIM)
        if target_w <= sw and target_h <= sh:
            return

        handle = st.get("svg_handle")
        if handle is not None and HAVE_CAIRO:
            # Re-render SVG sharply via Cairo at requested zoom size.
            if (st["rot"] % 180) == 90:
                base_w, base_h = target_h, target_w
            else:
                base_w, base_h = target_w, target_h
            pb = _rsvg_render_size(handle, base_w, base_h)
            if pb is not None:
                pb = _apply_pixbuf_xform(pb, st["rot"], st["flip_h"])
                if pb is not None:
                    item["src"] = pb
            return

        path = st.get("path")
        if not path or st.get("hires_loaded") or st.get("hires_loading"):
            return
        st["hires_loading"] = True
        gen = st["gen"]

        def _stale():
            return (getattr(self, "_destroyed", False)
                    or getattr(self, "_img_view", None) is not st
                    or gen != getattr(self, "_image_gen", 0)
                    or self._path != path)

        def work():
            if _stale():
                return
            data = None
            try:
                with open(path, "rb") as fh:
                    data = fh.read(_IMAGE_FILE_CAP)
            except Exception as exc:
                dbg("Image hi-res read failed (%s): %s" % (path, exc))
            if _stale():
                return
            try:
                GLib.idle_add(self._img_hires_done, path, gen, st, data)
            except Exception as exc:
                dbg("Image hi-res return failed (%s): %s" % (path, exc))

        try:
            threading.Thread(target=work, daemon=True).start()
        except Exception:
            st["hires_loading"] = False

    def _img_hires_done(self, path, gen, st, data):
        st["hires_loading"] = False
        if (getattr(self, "_destroyed", False)
                or getattr(self, "_img_view", None) is not st
                or gen != getattr(self, "_image_gen", 0)
                or self._path != path):
            return False
        pb = None
        if data is not None:
            try:
                pb = _pixbuf_from_bytes(
                    data, max_w=_IMG_ZOOM_MAX_DIM, max_h=_IMG_ZOOM_MAX_DIM)
            except Exception as exc:
                dbg("Image hi-res decode failed (%s): %s" % (path, exc))
        if pb is None:
            try:
                pb = GdkPixbuf.Pixbuf.new_from_file_at_scale(
                    path, _IMG_ZOOM_MAX_DIM, _IMG_ZOOM_MAX_DIM, True)
            except Exception:
                pb = None
        if pb is None:
            return False
        try:
            pb = pb.apply_embedded_orientation()
        except Exception as e:
            dbg("media/_img_hires_done: orientation suppressed: %s" % e)
        pb = _apply_pixbuf_xform(pb, st["rot"], st["flip_h"])
        if pb is None:
            return False
        st["hires_loaded"] = True
        item = st["item"]
        item["src"] = pb
        item["lastw"] = 0
        item["lasth"] = -1
        try:
            self._scale_item(item)
        except Exception as e:
            dbg("media/_img_hires_done: rescale suppressed: %s" % e)
        return False

    def _img_restore_scroll_anchor(self, st, rx, ry, ax, ay):
        if (getattr(self, "_destroyed", False)
                or getattr(self, "_img_view", None) is not st):
            return False
        item = st["item"]
        if item.get("zoom") is None:
            return False
        try:
            scroll = item["scroll"]
            hadj = scroll.get_hadjustment()
            vadj = scroll.get_vadjustment()
            nw = float(item.get("disp_w") or 1)
            nh = float(item.get("disp_h") or 1)
            if hadj is not None:
                max_h = max(0.0, hadj.get_upper() - hadj.get_page_size())
                hadj.set_value(max(0.0, min(max_h, rx * nw - ax)))
            if vadj is not None:
                max_v = max(0.0, vadj.get_upper() - vadj.get_page_size())
                vadj.set_value(max(0.0, min(max_v, ry * nh - ay)))
        except Exception as e:
            dbg("media/_img_restore_scroll_anchor: suppressed: %s" % e)
        self._img_update_bar()
        return False

    def _img_set_zoom(self, zoom, anchor=None):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return
        item = st["item"]
        scroll = item["scroll"]

        # Capture viewport-relative anchor before resizing so mouse-wheel
        # and button zooming keep the focus spot steady.
        anchor_state = None
        if zoom is not None:
            zoom = _img_zoom_clamp(zoom)
            try:
                hadj = scroll.get_hadjustment()
                vadj = scroll.get_vadjustment()
                ow_disp = float(item.get("disp_w") or 1)
                oh_disp = float(item.get("disp_h") or 1)
                ps_x = hadj.get_page_size() if hadj is not None else 0.0
                ps_y = vadj.get_page_size() if vadj is not None else 0.0
                hv = hadj.get_value() if hadj is not None else 0.0
                vv = vadj.get_value() if vadj is not None else 0.0
                ax = anchor[0] if anchor is not None else (ps_x * 0.5)
                ay = anchor[1] if anchor is not None else (ps_y * 0.5)
                # Account for centered image margin when smaller than viewport.
                off_x = max(0.0, (ps_x - ow_disp) * 0.5)
                off_y = max(0.0, (ps_y - oh_disp) * 0.5)
                rx = max(0.0, min(1.0, (hv + ax - off_x) / ow_disp))
                ry = max(0.0, min(1.0, (vv + ay - off_y) / oh_disp))
                anchor_state = (rx, ry, ax, ay)
            except Exception:
                anchor_state = None

            want_w = max(1, int(round((item.get("orig_w") or 1) * zoom)))
            want_h = max(1, int(round((item.get("orig_h") or 1) * zoom)))
            self._img_maybe_upgrade_hires(st, want_w, want_h)

        item["zoom"] = zoom
        item["lastw"] = 0
        item["lasth"] = -1
        try:
            self._scale_item(item)
        except Exception as e:
            dbg("media/_img_set_zoom: rescale suppressed: %s" % e)
        self._img_update_bar()
        if anchor_state is not None:
            try:
                GLib.idle_add(self._img_restore_scroll_anchor,
                              st, *anchor_state)
            except Exception:
                pass

    def _img_zoom_step(self, direction, anchor=None):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return
        cur_z = self._img_current_zoom(st)
        self._img_set_zoom(_img_zoom_next_step(cur_z, direction),
                           anchor=anchor)

    def _img_rotate(self, delta):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return
        item = st["item"]
        src = item.get("src")
        if src is None:
            return
        try:
            rot_enum = (GdkPixbuf.PixbufRotation.CLOCKWISE if delta > 0
                        else GdkPixbuf.PixbufRotation.COUNTERCLOCKWISE)
            pb = src.rotate_simple(rot_enum)
        except Exception as e:
            dbg("media/_img_rotate: failed: %s" % e)
            return
        if pb is None:
            return
        st["rot"], st["flip_h"] = _xform_compose_rotate(
            st["rot"], st["flip_h"], delta)
        item["src"] = pb
        item["orig_w"], item["orig_h"] = (
            item.get("orig_h", pb.get_width()),
            item.get("orig_w", pb.get_height()),
        )
        item["lastw"] = 0
        item["lasth"] = -1
        try:
            self._scale_item(item)
        except Exception as e:
            dbg("media/_img_rotate: rescale suppressed: %s" % e)
        self._img_update_bar()

    def _img_flip_h(self):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return
        item = st["item"]
        src = item.get("src")
        if src is None:
            return
        try:
            pb = src.flip(True)
        except Exception as e:
            dbg("media/_img_flip_h: failed: %s" % e)
            return
        if pb is None:
            return
        st["rot"], st["flip_h"] = _xform_compose_flip(
            st["rot"], st["flip_h"])
        item["src"] = pb
        item["lastw"] = 0
        item["lasth"] = -1
        try:
            self._scale_item(item)
        except Exception as e:
            dbg("media/_img_flip_h: rescale suppressed: %s" % e)
        self._img_update_bar()

    def _img_event_anchor(self, scroll, event):
        try:
            win = scroll.get_window()
            alloc = scroll.get_allocation()
            if win is not None and alloc.width > 0 and alloc.height > 0:
                _ok, wx, wy = win.get_origin()
                ax = float(event.x_root) - float(wx + alloc.x)
                ay = float(event.y_root) - float(wy + alloc.y)
                return (max(0.0, min(float(alloc.width), ax)),
                        max(0.0, min(float(alloc.height), ay)))
        except Exception:
            pass
        try:
            return (float(event.x), float(event.y))
        except Exception:
            return None

    def _on_img_scroll(self, widget, event):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return False
        factor = None
        direction = getattr(event, "direction", None)
        if direction == Gdk.ScrollDirection.UP:
            factor = _IMG_ZOOM_WHEEL_STEP
        elif direction == Gdk.ScrollDirection.DOWN:
            factor = 1.0 / _IMG_ZOOM_WHEEL_STEP
        elif direction == getattr(Gdk.ScrollDirection, "SMOOTH", None):
            try:
                ok, _dx, dy = event.get_scroll_deltas()
            except Exception:
                ok, dy = False, 0.0
            if not ok or abs(dy) < 1e-4:
                return False
            dy = max(-3.0, min(3.0, float(dy)))
            factor = _IMG_ZOOM_WHEEL_STEP ** (-dy)
        if factor is None:
            return False
        cur_z = self._img_current_zoom(st)
        new_z = _img_zoom_clamp(cur_z * factor)
        anchor = self._img_event_anchor(st["item"]["scroll"], event)
        self._img_set_zoom(new_z, anchor=anchor)
        return True

    def _on_img_btn_press(self, widget, event):
        st = getattr(self, "_img_view", None)
        if not st or getattr(self, "_destroyed", False):
            return False
        if getattr(event, "button", 0) != 1:
            return False
        dbl = getattr(Gdk.EventType, "DOUBLE_BUTTON_PRESS",
                      getattr(Gdk.EventType, "_2BUTTON_PRESS", None))
        if dbl is not None and getattr(event, "type", None) == dbl:
            # Double-click toggles cleanly between Fit and 100% loupe.
            item = st["item"]
            if item.get("zoom") is None:
                anchor = self._img_event_anchor(item["scroll"], event)
                self._img_set_zoom(1.0, anchor=anchor)
            else:
                self._img_set_zoom(None)
            st["drag"] = None
            return True
        if not self._img_is_pannable(st):
            return False
        try:
            scroll = st["item"]["scroll"]
            hadj = scroll.get_hadjustment()
            vadj = scroll.get_vadjustment()
            st["drag"] = (
                float(event.x_root),
                float(event.y_root),
                hadj.get_value() if hadj is not None else 0.0,
                vadj.get_value() if vadj is not None else 0.0,
            )
            self._img_set_cursor(st, "grabbing")
            return True
        except Exception:
            st["drag"] = None
            return False

    def _on_img_motion(self, widget, event):
        st = getattr(self, "_img_view", None)
        if not st or not st.get("drag") or getattr(self, "_destroyed", False):
            return False
        try:
            sx, sy, sh, sv = st["drag"]
            dx = float(event.x_root) - sx
            dy = float(event.y_root) - sy
            scroll = st["item"]["scroll"]
            hadj = scroll.get_hadjustment()
            vadj = scroll.get_vadjustment()
            if hadj is not None:
                max_h = max(0.0, hadj.get_upper() - hadj.get_page_size())
                hadj.set_value(max(0.0, min(max_h, sh - dx)))
            if vadj is not None:
                max_v = max(0.0, vadj.get_upper() - vadj.get_page_size())
                vadj.set_value(max(0.0, min(max_v, sv - dy)))
            return True
        except Exception:
            return False

    def _on_img_btn_release(self, widget, event):
        st = getattr(self, "_img_view", None)
        if not st or getattr(event, "button", 0) != 1:
            return False
        if st.get("drag"):
            st["drag"] = None
            self._img_set_cursor(
                st, "grab" if self._img_is_pannable(st) else None)
            return True
        return False

    # → REF MED-DOC-18
    def _image_split_sync(self, widget, allocation):
        # → REF MED-SPLIT-1
        try:
            ch = self._content.get_allocated_height()
            if ch > 100:
                want = max(80, int(ch * 0.6))
                cur = widget.get_size_request()[1] or 0
                if abs(cur - want) > 2:
                    widget.set_size_request(-1, want)
        except Exception as e:
            dbg("media/_image_split_sync: suppressed: %s" % e)

    # → REF MED-DOC-19
    def _rsvg_cairo_pb(self, handle):
        # → REF MED-SVG-DPI-1
        if not HAVE_CAIRO:
            return None
        try:
            dim = handle.get_intrinsic_size_in_pixels()
            if not dim:
                return None
            w, h = float(dim[0]), float(dim[1])
            if w <= 0 or h <= 0:
                return None
            # K3: the target is the panel width (small SVGs grow
            # sharp, vector instead of raster upscaling); height capped.
            f = float(self._preview_width()) / w
            if h * f > MAX_IMAGE_HEIGHT:
                f = float(MAX_IMAGE_HEIGHT) / h
            if f <= 0:
                return None
            tw = max(1, int(w * f))
            th = max(1, int(h * f))
            pb = _rsvg_render_size(handle, tw, th)
            if pb is None:
                return None
            return pb, (int(w), int(h))
        except Exception:
            return None

    # → REF MED-DOC-20
    def _render_svg(self, path):
        if not HAVE_RSVG:
            pack_hint(self._content, _("SVG preview not available – "
                       "install package gir1.2-rsvg."))
            self._render_generic()
            return
        handle = None
        pb = None
        dims = None
        err = None
        try:
            handle = Rsvg.Handle.new_from_file(path)
        except Exception as e:
            err = e
        if handle is not None:
            got = self._rsvg_cairo_pb(handle)
            if got is not None:
                pb, dims = got
            else:
                # K3 fallback: the old path, deprecated in newer
                # librsvg – works until then.
                try:
                    pb = handle.get_pixbuf()
                except Exception as e:
                    err = err or e
        if pb is None:
            pack_hint(self._content, _("Could not read SVG: %s") % err)
            self._render_generic()
            return
        if dims is None:
            dims = (pb.get_width(), pb.get_height())
        scroll = self._scaled_image(pb, MAX_IMAGE_HEIGHT, upscale=False,
                                    keep_height=True, frac_h=0.6)
        item = self._scale_items[-1] if self._scale_items else None
        controls = (self._attach_image_controls(
            scroll, item, path=path, orig_dims=dims, svg_handle=handle)
            if item is not None else None)
        self._pack_image_capped(scroll, controls=controls)
        try:
            info = Gtk.Label(label=_("%d × %d px") % dims)
            info.get_style_context().add_class("dim-label")
            info.set_halign(Gtk.Align.START)
            # F38: dimensions into the info area of the column split.
            box = getattr(self, "_image_info_box", None) or self._content
            box.pack_start(info, False, False, 0)
        except Exception as e:
            dbg("media/_render_svg: suppressed: %s" % e)

    # → REF MED-DOC-21
    def _render_image(self, path):
        self._tags_aux_follow(_("EXIF details"))
        pack_hint(self._content, _("Loading image – one moment …"))
        self._image_gen = getattr(self, "_image_gen", 0) + 1
        gen = self._image_gen
        try:
            target_w = max(1024, self._preview_width() * 2)
        except Exception:
            target_w = 1024

        def _stale():
            return (getattr(self, "_destroyed", False)
                    or gen != getattr(self, "_image_gen", 0)
                    or self._path != path)

        def work():
            if _stale():
                return
            data, err, exif, xmp = None, None, None, None
            try:
                with open(path, "rb") as fh:
                    data = fh.read(_IMAGE_FILE_CAP)
                dbg("Image read: %s (%d bytes)" % (path, len(data)))
            except Exception as exc:
                data, err = None, exc
                dbg("Image read failed (%s): %s" % (path, exc))
            if _stale():
                return
            # F36: evaluate EXIF right in the worker – pure byte
            # work, fitting the R1/B7 thread discipline. F38: XMP too.
            if data:
                exif = _exif_parse(data)
                if _stale():
                    return
                xmp = _xmp_parse(data)
            if _stale():
                return
            try:
                GLib.idle_add(self._image_probe_done,
                              path, target_w, data, err, exif, xmp, gen)
            except Exception as exc:
                dbg("Image return failed (%s): %s"
                    % (path, exc))

        try:
            threading.Thread(target=work, daemon=True).start()
        except Exception:
            # Lifeline: thread not startable → read synchronously,
            # _image_probe_done decodes directly.
            data, err, exif, xmp = None, None, None, None
            try:
                with open(path, "rb") as fh:
                    data = fh.read(_IMAGE_FILE_CAP)
                if data:
                    exif = _exif_parse(data)
                    xmp = _xmp_parse(data)
            except Exception as exc:
                data, err = None, exc
            self._image_probe_done(path, target_w, data, err, exif, xmp, gen)

    # → REF MED-DOC-22
    def _image_probe_done(self, path, target_w, data, err, exif=None,
                          xmp=None, gen=None):
        # F71/P5: a late worker delivery must not pack into a
        # destroyed panel or obsolete render generation.
        if getattr(self, "_destroyed", False):
            return False
        if (self._path != path
                or (gen is not None
                    and gen != getattr(self, "_image_gen", 0))):
            dbg("Image result dropped, selection changed: %s" % path)
            return False      # selection changed meanwhile
        self._clear_content()
        pb, orig = None, {}
        if data is not None:
            try:
                # The decode cap (0.9.2/P5) stays: set_size shrinks at
                # DECODE time – cap height to max(target_w, MAX_IMAGE_HEIGHT)
                # so tall images do not decode at 2x height only to be
                # immediately rescaled down after orientation fix.
                pb = _pixbuf_from_bytes(
                    data, max_w=target_w,
                    max_h=max(target_w, MAX_IMAGE_HEIGHT),
                    orig=orig)
            except Exception as exc:
                dbg("Image decode failed (%s): %s"
                    % (path, exc))
        if pb is None:
            try:
                pb = GdkPixbuf.Pixbuf.new_from_file_at_scale(
                    path, 4096, 4096, True)
            except Exception:
                pb = None
        if pb is None:
            # F42: Gdk-Pixbuf mostly cannot decode RAW (NEF, CR2 …);
            # EXIF/XMP are in the buffer – show a photo table (→ REF MED-EXIF-3).
            rows = []
            if exif and "Dimensions" in exif:
                rows.append((_("Dimensions"), exif["Dimensions"]))
            rows += _exif_rows(exif, xmp)
            if rows:
                dbg("RAW/undecodable: photo table (%d rows)"
                    % len(rows))
                self._render_generic()
                pack_meta_grid(rows, self._content)
                self._content.show_all()
                return False
            pack_hint(self._content, _("Could not load image: %s")
                      % (err or "unknown"))
            self._render_generic()
            # This fallback also packs AFTER the render pass's
            # show_all() – invisible without its own show_all.
            self._content.show_all()
            return False
        # Apply the EXIF orientation: photos that only carry the
        # rotation in the Orientation tag would otherwise lie sideways.
        try:
            pb = pb.apply_embedded_orientation()
        except Exception as e:
            dbg("media/_image_probe_done: suppressed: %s" % e)
        dbg("Image decoded: %s (%d × %d px)" %
            (path, pb.get_width(), pb.get_height()))
        if pb.get_width() > 4096 or pb.get_height() > MAX_IMAGE_HEIGHT:
            pb = self._scale_pixbuf(pb, 4096, MAX_IMAGE_HEIGHT)
        # Dimensions: the ORIGINAL sizes from the file header
        # (size-prepared, before capping), not the decode size.
        w = orig.get("w", pb.get_width())
        h = orig.get("h", pb.get_height())
        if (w > h) != (pb.get_width() > pb.get_height()):
            w, h = h, w
        scroll = self._scaled_image(pb, MAX_IMAGE_HEIGHT, upscale=False,
                                    keep_height=True, frac_h=0.6)
        item = self._scale_items[-1] if self._scale_items else None
        controls = (self._attach_image_controls(
            scroll, item, path=path, orig_dims=(w, h))
            if item is not None else None)
        self._pack_image_capped(scroll, controls=controls)
        try:
            # F36: the dimensions row moved into the photo info
            # table; further rows only if EXIF provides them.
            rows = [(_("Height"), "%d px" % h), (_("Width"), "%d px" % w)]
            # F42: EXIF/XMP rows together with the RAW fallback.
            rows += _exif_rows(exif, xmp)
            # F38: table into the 40% info area of the split.
            pack_meta_grid(rows, self._image_info_box)
            # F50 (user wish 2026-11-02): "more" button opens the
            # tags column with ALL EXIF details via exiftool; without
            # exiftool an install hint appears instead of the button.
            if EXIFTOOL:
                btn = self._more_button(self._on_exif_more)
                self._image_info_box.pack_start(btn, False, False, 0)
            else:
                hint = Gtk.Label(
                    label=_("more via exiftool – "
                            "install package libimage-exiftool-perl"))
                hint.get_style_context().add_class("dim-label")
                hint.set_halign(Gtk.Align.START)
                self._image_info_box.pack_start(hint, False, False, 0)
        except Exception as e:
            dbg("media/_image_probe_done: suppressed: %s" % e)
        # → REF MED-B7-1
        self._content.show_all()
        return False

    # → REF MED-DOC-23
    def _render_audio(self, path, uri):
        self._tags_aux_follow(_("Audio tags"))
        self._media_probe_async(path, uri, self._finish_audio)

    # → REF MED-DOC-24
    def _media_probe_async(self, path, uri, finish, video=False):
        pack_hint(self._content, _("Reading media information – one moment …"))
        self._media_gen = getattr(self, "_media_gen", 0) + 1
        gen = self._media_gen
        _media_gi_warmup()
        try:
            try:
                disc = GstPbutils.Discoverer.new(10 * Gst.SECOND)
            except (AttributeError, TypeError):
                # Newer PyGObject builds do not map gst_discoverer_new
                # as a constructor – use explicit .new() with fallback.
                disc = GstPbutils.Discoverer(10 * Gst.SECOND)
            # Attribute resolution IN the GTK thread; the worker only
            # calls the finished callable (discover_uri, sync fallback).
            probe = getattr(disc, "discover_uri", None)
            if probe is None:
                probe = disc.discover_uri_sync
        except Exception as e:
            dbg("Discoverer not creatable: %s" % e)
            # Without the Discoverer still build the UI (placeholder,
            # player) – do not get stuck on the hint.
            GLib.idle_add(self._media_probe_done, path, uri, finish,
                          {}, -1, None, gen)
            return

        def _stale():
            return (getattr(self, "_destroyed", False)
                    or gen != getattr(self, "_media_gen", 0)
                    or self._path != path)

        def work():
            if _stale():
                return
            tags, duration, image_bytes = {}, -1, None
            clock_none = getattr(Gst, "CLOCK_TIME_NONE", (1 << 64) - 1)
            max_dur_ns = _MAX_MEDIA_DUR_SEC * Gst.SECOND
            try:
                info = probe(uri)
                if _stale():
                    return
                raw_dur = info.get_duration()
                if (isinstance(raw_dur, int) and 0 <= raw_dur < clock_none
                        and raw_dur <= max_dur_ns):
                    duration = raw_dur // Gst.SECOND
                taglist = info.get_tags()
                if taglist:
                    for key, gst_tag in (("title", Gst.TAG_TITLE),
                                         ("artist", Gst.TAG_ARTIST),
                                         ("album", Gst.TAG_ALBUM),
                                         # F35: genre – plain string tag.
                                         ("genre", Gst.TAG_GENRE)):
                        ok, val = taglist.get_string(gst_tag)
                        if ok and val:
                            tags[key] = val
                    # F33: extended music tags in their own brackets –
                    # an error here must never cost the cover too.
                    try:
                        for key, gst_tag in (
                                ("album_artist",
                                 getattr(Gst, "TAG_ALBUM_ARTIST",
                                         "album-artist")),
                                ("codec",
                                 getattr(Gst, "TAG_AUDIO_CODEC",
                                         "audio-codec"))):
                            ok, val = taglist.get_string(gst_tag)
                            if ok and val:
                                tags[key] = val
                        # Codec fallback: the container (e.g. "Ogg")
                        # if the audio codec itself is missing.
                        if "codec" not in tags:
                            ok, val = taglist.get_string(
                                getattr(Gst, "TAG_CONTAINER_FORMAT",
                                        "container-format"))
                            if ok and val:
                                tags["codec"] = val
                        tags["track"], tags["track_total"] = (
                            self._tag_number_pair(
                                taglist, Gst.TAG_TRACK_NUMBER,
                                Gst.TAG_TRACK_COUNT))
                        tags["disc"], tags["disc_total"] = (
                            self._tag_number_pair(
                                taglist, Gst.TAG_ALBUM_VOLUME_NUMBER,
                                Gst.TAG_ALBUM_VOLUME_COUNT))
                        tags["year"] = self._tag_year(taglist)
                    except Exception as e:
                        dbg("Tag extraction (F33) failed: %s" % e)
                    # Collect image bytes (decoding happens in the
                    # GTK thread). Videos: still image; audio: cover.
                    order = ((Gst.TAG_PREVIEW_IMAGE, Gst.TAG_IMAGE) if video
                             else (Gst.TAG_IMAGE, Gst.TAG_PREVIEW_IMAGE))
                    for gst_tag in order:
                        ok, sample = taglist.get_sample(gst_tag)
                        if ok and sample:
                            buf = sample.get_buffer()
                            if buf is not None:
                                # 0.9.2: byte cap – embedded covers can
                                # be arbitrarily large otherwise.
                                image_bytes = buf.extract_dup(
                                    0, min(buf.get_size(), _MEDIA_IMAGE_CAP))
                                break
                # F76: bitrate of the first audio stream (bps);
                # MP3 files also get their CBR/VBR mode scanned.
                try:
                    streams = info.get_audio_streams()
                    if streams:
                        tags["bitrate"] = streams[0].get_bitrate()
                except Exception as e:
                    dbg("Audio bitrate unavailable: %s" % e)
                if _stale():
                    return
                if not video and path.lower().endswith(".mp3"):
                    tags["mp3_mode"], tags["mp3_bitrate"] = (
                        _mp3_bitrate_mode(path))
            except Exception as e:
                dbg("Discoverer error: %s" % e)
            if _stale():
                return
            try:
                GLib.idle_add(self._media_probe_done, path, uri, finish,
                              tags, duration, image_bytes, gen)
            except Exception as e:
                dbg("Discoverer idle return failed: %s" % e)

        try:
            threading.Thread(target=work, daemon=True).start()
        except Exception as e:
            dbg("Discoverer thread start failed: %s" % e)
            GLib.idle_add(self._media_probe_done, path, uri, finish,
                          {}, -1, None, gen)

    # → REF MED-DOC-25
    def _media_probe_done(self, path, uri, finish, tags, duration,
                          image_bytes, gen=None):
        # F71/P5: a late worker delivery must not pack into a
        # destroyed panel or obsolete media probe generation.
        if getattr(self, "_destroyed", False):
            return False
        # Selection changed meanwhile – drop the result.
        if (self._path != path
                or (gen is not None
                    and gen != getattr(self, "_media_gen", 0))):
            return False
        pixbuf = None
        if image_bytes:
            try:
                # 0.9.2/P5: decode embedded cover/preview at 2x display
                # size (640 px) instead of full 4096x4096 before shadow
                # painting and 320 px display scaling.
                pixbuf = _pixbuf_from_bytes(
                    image_bytes,
                    max_w=_MEDIA_COVER_DECODE_MAX,
                    max_h=_MEDIA_COVER_DECODE_MAX)
            except Exception as exc:
                dbg("Media image not displayable: %s" % exc)
        # Remove the reading hint and build the actual preview.
        self._clear_content()
        try:
            finish(path, uri, tags, duration, pixbuf)
        except Exception:
            # Same guard as in _render: never raise, always fall back.
            dbg("Media preview build error (%r):" % path)
            traceback.print_exc()
            try:
                self._clear_content()
                self._render_generic()
            except Exception as e:
                dbg("media/_media_probe_done: suppressed: %s" % e)
        # Widgets packed only here sit AFTER the render pass's
        # show_all() – they need their own show_all.
        self._content.show_all()
        return False

    # → REF MED-DOC-26
    def _media_cover_placeholder(self, glyph="♫",
                                 fallback_icon="audio-x-generic",
                                 grad=((0.145, 0.173, 0.216),
                                       (0.251, 0.204, 0.322)),
                                 perforations=False):
        cache_key = (glyph, fallback_icon, grad, perforations)
        cached = _PLACEHOLDER_CACHE.get(cache_key)
        if cached is not None:
            return cached
        size = 640
        try:
            if not HAVE_PANGOCAIRO:
                raise ValueError(_("PangoCairo not available"))
            surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, size, size)
            cr = cairo.Context(surf)
            # Rounded corners as a clip path; the area outside
            # stays transparent (0.25.1: a third subtler than F34).
            r = 56.0 * 2.0 / 3.0
            cr.new_sub_path()
            cr.arc(size - r, r, r, -0.5 * math.pi, 0.0)
            cr.arc(size - r, size - r, r, 0.0, 0.5 * math.pi)
            cr.arc(r, size - r, r, 0.5 * math.pi, math.pi)
            cr.arc(r, r, r, math.pi, 1.5 * math.pi)
            cr.close_path()
            cr.clip()
            # Diagonal gradient (color pair per media type)
            pat = cairo.LinearGradient(0.0, 0.0, size, size)
            pat.add_color_stop_rgba(0.0, grad[0][0], grad[0][1], grad[0][2],
                                   1.0)
            pat.add_color_stop_rgba(1.0, grad[1][0], grad[1][1], grad[1][2],
                                   1.0)
            cr.set_source(pat)
            cr.paint()
            # Film perforation (video tile only): semi-transparent
            # hole rows at the top and bottom edges.
            if perforations:
                cr.set_source_rgba(1.0, 1.0, 1.0, 0.16)
                for i in range(8):
                    x = 23.0 + i * 80.0
                    cr.rectangle(x, 20.0, 34.0, 26.0)
                    cr.rectangle(x, size - 46.0, 34.0, 26.0)
                cr.fill()
            # Symbol in semi-transparent white, centered (Pango
            # finds a font with the glyph itself – serif first).
            layout = PangoCairo.create_layout(cr)
            layout.set_text(glyph, -1)
            font = Pango.FontDescription()
            font.set_family("Serif")
            font.set_absolute_size(320 * Pango.SCALE)
            layout.set_font_description(font)
            lw, lh = layout.get_pixel_size()
            cr.move_to((size - lw) / 2.0, (size - lh) / 2.0)
            cr.set_source_rgba(1.0, 1.0, 1.0, 0.82)
            PangoCairo.update_layout(cr, layout)
            PangoCairo.show_layout(cr, layout)
            pb = Gdk.pixbuf_get_from_surface(surf, 0, 0, size, size)
            if pb is not None:
                _PLACEHOLDER_CACHE[cache_key] = pb
            return pb
        except Exception as exc:
            dbg("Placeholder cover not drawable (%s) – icon fallback"
                % exc)
        # Fallback: file icon on a dark, opaque background
        pb = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                  size, size)
        pb.fill(0x151a22ff)
        try:
            icon = Gtk.IconTheme.get_default().load_icon(
                fallback_icon, 256, Gtk.IconLookupFlags.FORCE_SIZE)
            icon.composite(pb,
                           (size - icon.get_width()) // 2,
                           (size - icon.get_height()) // 2,
                           icon.get_width(), icon.get_height(),
                           0, 0, 1, 1, GdkPixbuf.InterpType.BILINEAR, 255)
        except Exception as e:
            dbg("media/_media_cover_placeholder: suppressed: %s" % e)
        if pb is not None:
            _PLACEHOLDER_CACHE[cache_key] = pb
        return pb

    # → REF MED-DOC-27
    def _tag_number_pair(self, taglist, num_tag, count_tag):
        # → REF MED-AUDTAG-1
        num = total = None
        try:
            ok, val = taglist.get_uint(num_tag)
            if ok and val and int(val) > 0:
                num = int(val)
        except Exception:
            num = None
        try:
            ok, val = taglist.get_uint(count_tag)
            if ok and val and int(val) > 0:
                total = int(val)
        except Exception:
            total = None
        if num is None:
            # String fallback: "3/12" carries the total count along.
            tail = ""
            try:
                ok, val = taglist.get_string(num_tag)
                if ok and val:
                    head, _sep, tail = val.strip().partition("/")
                    num = int(head)
            except Exception:
                num = None
            if num is not None and num > 0 and total is None and tail:
                try:
                    total = int(tail)
                except ValueError as e:
                    dbg("media/_tag_number_pair: suppressed: %s" % e)
        return num, total

    # → REF MED-DOC-28
    def _tag_year(self, taglist):
        # → REF MED-AUDTAG-2
        for name in ("original-date", "datetime", "date"):
            try:
                ok, dt = taglist.get_date_time(name)
                if ok and dt:
                    year = dt.get_year()
                    if year and year > 0:
                        return year
            except Exception as e:
                dbg("media/_tag_year: suppressed: %s" % e)
            try:
                ok, gd = taglist.get_date(name)
                if ok and gd:
                    year = gd.get_year()
                    if year and year > 0:
                        return year
            except Exception as e:
                dbg("media/_tag_year: suppressed: %s" % e)
            try:
                ok, val = taglist.get_string(name)
                if ok and val:
                    head = str(val).strip()[:4]
                    if head.isdigit():
                        return int(head)
            except Exception as e:
                dbg("media/_tag_year: suppressed: %s" % e)
        return None

    # → REF MED-DOC-29
    def _cover_shadowed(self, pb):
        # → REF MED-COVER-1
        if not HAVE_PANGOCAIRO:
            return pb
        try:
            w, h = pb.get_width(), pb.get_height()
            if w < 8 or h < 8:
                return pb
            # Same rounding as the placeholder tile: 56/960 of the
            # smaller edge (0.25.1: a third subtler than F34's 56/640).
            r = max(2.0, min(w, h) * 56.0 / 960.0)
            pad = max(6, int(min(w, h) * 0.02))
            # F35: shadow offset right and down – 3 px more area
            # there – and more transparent than in F34.
            dx = max(2, pad // 2)
            dy = max(2, pad // 2)
            ow, oh = w + 2 * pad + 3, h + 2 * pad + 3
            surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, ow, oh)
            cr = cairo.Context(surf)
            # Shadow: six stacked tiles growing outward.
            for i in range(6, 0, -1):
                cr.set_source_rgba(0.0, 0.0, 0.0, 0.04)
                cover_round_path(cr, pad + dx - i, pad + dy - i,
                                       w + 2 * i, h + 2 * i, r + i)
                cr.fill()
            # Tile: corner clipping, then the cover inside.
            cr.save()
            cover_round_path(cr, pad, pad, w, h, r)
            cr.clip()
            Gdk.cairo_set_source_pixbuf(cr, pb, pad, pad)
            cr.paint()
            cr.restore()
            out = Gdk.pixbuf_get_from_surface(surf, 0, 0, ow, oh)
            return out if out is not None else pb
        except Exception as e:
            dbg("Cover frame (F34) failed: %s" % e)
            return pb

    # → REF MED-DOC-30
    def _finish_audio(self, path, uri, tags, duration, cover):
        # F18/P5: without an embedded cover (or if it was not
        # decodable) show the cached shadowed placeholder tile.
        if cover is None:
            cover = _SHADOWED_PLACEHOLDER_CACHE.get("audio")
            if cover is None:
                cover = self._cover_shadowed(self._media_cover_placeholder())
                if cover is not None:
                    _SHADOWED_PLACEHOLDER_CACHE["audio"] = cover
        else:
            # F34: corners like the placeholder tile plus a small
            # shadow – file cover and placeholder look the same.
            cover = self._cover_shadowed(cover)
        scroll = self._scaled_image(cover, 320, upscale=False,
                                    keep_height=True)
        # F33: spacing between cover and play bar.
        scroll.set_margin_bottom(10)
        self._content.pack_start(scroll, False, False, 0)

        # --- Play bar (F33: between cover and information) ---
        self._audio_err_shown = False
        has_player = self._playbin_set_uri(uri)
        self._player_bar(duration, playable=has_player)
        # F79: Dauerplay – auto-start when the toggle is on, and
        # watch the file so deleting it advances to the next one.
        self._audio_path = path if has_player else None
        if has_player and self._dauerplay:
            self._dauerplay_start()
        if has_player:
            self._dauerplay_watch(path)

        def _num_row(label, num, total):
            # F33: "x of y" – the total count first, else just the number.
            if num:
                rows.append((label, (_("%d of %d") % (num, total))
                             if total else str(num)))

        rows = []
        if "title" in tags:
            rows.append((_("Title"), tags["title"]))
        if "artist" in tags:
            rows.append((_("Artist"), tags["artist"]))
        if duration >= 0:
            rows.append((_("Length"), format_seconds(duration)))
        _num_row(_("Track number"), tags.get("track"),
                 tags.get("track_total"))
        # F35: year as its own row BELOW the album – label
        # "First released" (based on the F33 year detection).
        if "album" in tags:
            rows.append((_("Album"), tags["album"]))
        if tags.get("year"):
            rows.append((_("First released"), str(tags["year"])))
        if "album_artist" in tags:
            rows.append((_("Album artist"), tags["album_artist"]))
        _num_row(_("Disc number"), tags.get("disc"),
                 tags.get("disc_total"))
        if "codec" in tags:
            rows.append((_("Codec"), tags["codec"]))
        # F76: bitrate row below the codec – the mode only shows
        # where the frame scan proved it (MP3).
        bps = tags.get("bitrate") or 0
        if tags.get("mp3_mode") == "CBR" and tags.get("mp3_bitrate"):
            bps = tags["mp3_bitrate"] * 1000
        if bps <= 0 and duration > 0:
            try:
                bps = os.path.getsize(path) * 8 // duration
            except OSError:
                bps = 0
        if bps > 0:
            val = "%d kbit/s" % max(1, int(round(bps / 1000.0)))
            if tags.get("mp3_mode"):
                val = "%s (%s)" % (val, tags["mp3_mode"])
            rows.append((_("Bitrate"), val))
        # F35: genre – only show the row if the tag exists.
        if "genre" in tags:
            rows.append((_("Genre"), tags["genre"]))

        # 0.9.1: info table via the central helper (previously
        # inline). F35: colons are set centrally in _meta_grid.
        pack_meta_grid(rows, self._content)

        # F61 (user wish): "more" button below the info table –
        # same pattern as the photo EXIF view (F50; F66 II column).
        if EXIFTOOL:
            btn = self._more_button(self._on_id3_more)
            self._content.pack_start(btn, False, False, 0)
        else:
            hint = Gtk.Label(
                label=_("more via exiftool – "
                        "install package libimage-exiftool-perl"))
            hint.get_style_context().add_class("dim-label")
            hint.set_halign(Gtk.Align.START)
            self._content.pack_start(hint, False, False, 0)

    # → REF MED-DOC-31
    def _playbin_set_uri(self, uri):
        # B3: guard against missing GStreamer playbin plugin, always
        # return playbin to NULL before switching URI, and retain bus
        # handler IDs for clean teardown on panel destroy.
        if self._playbin is None:
            try:
                pb = Gst.ElementFactory.make("playbin", "previewer-playbin")
            except Exception as e:
                dbg("media/_playbin_set_uri: make failed: %s" % e)
                pb = None
            if pb is None:
                dbg("media/_playbin_set_uri: GStreamer playbin unavailable")
                return False
            self._playbin = pb
            self._playbin_bus = None
            self._playbin_bus_hids = []
            try:
                bus = pb.get_bus()
                if bus is not None:
                    bus.add_signal_watch()
                    self._playbin_bus = bus
                    for sig, cb in (("message::eos", self._on_player_eos),
                                    ("message::error", self._on_player_error)):
                        self._playbin_bus_hids.append(bus.connect(sig, cb))
            except Exception as e:
                dbg("media/_playbin_set_uri: bus setup suppressed: %s" % e)
        try:
            self._playbin.set_state(Gst.State.NULL)
            self._playbin.set_property("uri", uri)
            return True
        except Exception as e:
            dbg("media/_playbin_set_uri: set_property failed: %s" % e)
            return False

    def _set_play_icon(self, playing):
        # B3: mutate ONE persistent Gtk.Image instead of replacing the
        # child widget (avoids B36 hidden-image bug inside shown buttons).
        icon = ("media-playback-pause-symbolic" if playing
                else "media-playback-start-symbolic")
        tip = _("Pause") if playing else _("Play")
        img = getattr(self, "_btn_play_img", None)
        btn = getattr(self, "_btn_play", None)
        if img is not None:
            try:
                img.set_from_icon_name(icon, Gtk.IconSize.BUTTON)
            except Exception as e:
                dbg("media/_set_play_icon: suppressed: %s" % e)
        elif btn is not None:
            try:
                new_img = Gtk.Image.new_from_icon_name(icon, Gtk.IconSize.BUTTON)
                new_img.show()
                btn.set_image(new_img)
            except Exception as e:
                dbg("media/_set_play_icon: fallback suppressed: %s" % e)
        if btn is not None:
            try:
                btn.set_tooltip_text(tip)
            except Exception as e:
                dbg("media/_set_play_icon: tooltip suppressed: %s" % e)

    # → REF MED-DOC-32
    def _player_bar(self, duration, playable=True):
        player_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        # F79: Dauerplay toggle LEFT of the play button – while it
        # is on, every selected audio file starts by itself and a
        # deleted file hands over to the next one in the folder.
        # The state lives on self (the bar is rebuilt per render).
        self._dauerplay = getattr(self, "_dauerplay", False)
        # 1.6.1: Gtk.ToggleButton has NO new_from_icon_name
        # constructor in PyGObject ("Button constructor cannot be
        # used to create instances of a subclass") – plain
        # constructor + set_image instead.
        self._btn_dplay = Gtk.ToggleButton()
        self._btn_dplay.set_image(Gtk.Image.new_from_icon_name(
            "media-playlist-repeat-symbolic", Gtk.IconSize.BUTTON))
        self._btn_dplay.set_active(self._dauerplay)
        self._btn_dplay.connect("toggled", self._on_dauerplay_toggled)
        self._btn_dplay.set_tooltip_text(_("Auto-play files on selection"))
        self._btn_dplay.set_sensitive(playable)
        player_box.pack_start(self._btn_dplay, False, False, 0)
        # B3: keep ONE persistent Gtk.Image on _btn_play so toggling
        # Play/Pause never leaves a newly-inserted child hidden.
        self._btn_play = Gtk.Button()
        self._btn_play_img = Gtk.Image.new_from_icon_name(
            "media-playback-start-symbolic", Gtk.IconSize.BUTTON)
        self._btn_play.set_image(self._btn_play_img)
        self._btn_play.connect("clicked", self._on_play_pause)
        # F72: the icon-only control needs a name for assistive
        # technology – the tooltip follows the play state.
        self._btn_play.set_tooltip_text(_("Play"))
        self._btn_play.set_sensitive(playable)
        player_box.pack_start(self._btn_play, False, False, 0)

        safe_dur = (
            int(duration)
            if (isinstance(duration, (int, float))
                and not isinstance(duration, bool)
                and math.isfinite(duration)
                and 0 < duration <= _MAX_MEDIA_DUR_SEC)
            else 1
        )
        self._seek_scale = Gtk.Scale.new_with_range(
            Gtk.Orientation.HORIZONTAL, 0, max(safe_dur, 1), 1)
        self._seek_scale.set_value(0)
        self._seek_scale.set_draw_value(False)
        self._seek_scale.set_hexpand(True)
        # F72: nameless for screen readers without this.
        self._seek_scale.set_tooltip_text(_("Seek position"))
        self._seek_scale.set_sensitive(playable)
        self._seek_scale.connect("change-value", self._on_seek)
        # While the user drags the slider, the timer must not push
        # it back (it would jump away under the hand).
        self._seek_dragging = False
        self._seek_scale.connect("button-press-event", self._on_seek_press)
        self._seek_scale.connect("button-release-event",
                                 self._on_seek_release)
        player_box.pack_start(self._seek_scale, True, True, 0)

        self._pos_label = Gtk.Label(label="0:00")
        self._pos_last_sec = 0
        player_box.pack_start(self._pos_label, False, False, 0)
        # F33: some spacing between play bar and information.
        player_box.set_margin_bottom(6)
        self._content.pack_start(player_box, False, False, 0)

        if playable:
            self._ensure_progress_timer()

    # → REF MED-DOC-33
    def _on_player_eos(self, bus, msg):
        if getattr(self, "_destroyed", False) or self._playbin is None:
            return
        try:
            # F79/1.7.0: while Dauerplay is on, the end of a song
            # hands over to the next audio file (same advance path
            # as the delete-handover) instead of pausing at start.
            if (getattr(self, "_dauerplay", False)
                    and getattr(self, "_audio_path", None)
                    and self._audio_path == getattr(self, "_path", None)):
                GLib.idle_add(self._dauerplay_advance, self._audio_path)
                return
            if self._progress_timer:
                try:
                    GLib.source_remove(self._progress_timer)
                except Exception:
                    pass
                self._progress_timer = 0
            self._playbin.seek_simple(
                Gst.Format.TIME,
                Gst.SeekFlags.FLUSH | Gst.SeekFlags.KEY_UNIT, 0)
            self._playbin.set_state(Gst.State.PAUSED)
            self._set_play_icon(False)
            self._pos_last_sec = 0
            if getattr(self, "_pos_label", None) is not None:
                self._pos_label.set_text("0:00")
            if getattr(self, "_seek_scale", None) is not None:
                self._seek_scale.set_value(0)
        except Exception as e:
            dbg("media/_on_player_eos: suppressed: %s" % e)

    # → REF MED-DOC-34
    def _on_player_error(self, bus, msg):
        if getattr(self, "_destroyed", False) or self._playbin is None:
            return
        try:
            err, detail = msg.parse_error()
            dbg("Playback error: %s (%s)" % (err, detail))
        except Exception:
            err = "unknown playback error"
        try:
            if self._progress_timer:
                try:
                    GLib.source_remove(self._progress_timer)
                except Exception:
                    pass
                self._progress_timer = 0
            self._playbin.set_state(Gst.State.NULL)
            self._set_play_icon(False)
            if not getattr(self, "_audio_err_shown", False):
                self._audio_err_shown = True
                pack_hint(self._content, _(
                    "Playback error – view the file via the "
                    "open button in another application."))
                self._content.show_all()
        except Exception as e:
            dbg("media/_on_player_error: suppressed: %s" % e)

    # → REF MED-DOC-35
    def _ensure_progress_timer(self):
        if getattr(self, "_destroyed", False):
            return
        if not self._progress_timer:
            self._progress_timer = GLib.timeout_add(400, self._tick_player)

    def _scale_pixbuf(self, pb, max_w, max_h):
        w, h = pb.get_width(), pb.get_height()
        if w <= max_w and h <= max_h:
            return pb
        scale = min(max_w / w, max_h / h)
        return pb.scale_simple(max(1, int(w * scale)),
                               max(1, int(h * scale)),
                               GdkPixbuf.InterpType.BILINEAR)

    # → REF MED-DOC-36
    def _render_video(self, path, uri):
        self._tags_aux_follow(_("Video tags"))
        self._media_probe_async(path, uri, self._finish_video, video=True)

    # → REF MED-DOC-37
    def _finish_video(self, path, uri, tags, duration, image):
        # F79: no audio preview active – the Dauerplay toggle must
        # not auto-start a PREVIOUS file's playbin here.
        self._audio_path = None
        # F22: without an embedded preview image show the generic
        # tile – play triangle and film perforation instead of notes.
        if image is None:
            image = self._media_cover_placeholder(
                glyph="▶", fallback_icon="video-x-generic",
                grad=((0.086, 0.141, 0.180), (0.122, 0.322, 0.369)),
                perforations=True)
        scroll = self._scaled_image(image, 320, upscale=False,
                                    keep_height=True)
        self._content.pack_start(scroll, False, False, 0)

        rows = [(_("File"), os.path.basename(path))]
        if "title" in tags:
            rows.append((_("Title"), tags["title"]))
        if duration >= 0:
            rows.append((_("Length"), format_seconds(duration)))
        # 0.9.1: info table via the central helper (previously
        # inline, now uniform like EML/e-book/audio).
        pack_meta_grid(rows, self._content)

        # F62 (user wish): "more" button below the info table –
        # same pattern as photo and audio (F50/F61).
        if EXIFTOOL:
            btn = self._more_button(self._on_video_more)
            self._content.pack_start(btn, False, False, 0)
        else:
            hint = Gtk.Label(
                label=_("more via exiftool – "
                        "install package libimage-exiftool-perl"))
            hint.get_style_context().add_class("dim-label")
            hint.set_halign(Gtk.Align.START)
            self._content.pack_start(hint, False, False, 0)

    # --- Audio player logic ---------------------------------------------------

    def _on_play_pause(self, *a):
        if getattr(self, "_destroyed", False) or self._playbin is None:
            return
        try:
            ok, state, pending = self._playbin.get_state(0)
            if (state == Gst.State.PLAYING
                    or pending == Gst.State.PLAYING):
                self._playbin.set_state(Gst.State.PAUSED)
                self._set_play_icon(False)
            else:
                ret = self._playbin.set_state(Gst.State.PLAYING)
                if ret == Gst.StateChangeReturn.FAILURE:
                    dbg("media/_on_play_pause: set_state(PLAYING) failed")
                    self._set_play_icon(False)
                    return
                self._set_play_icon(True)
                # B3: the timer only runs while playback exists – after
                # pause/stop it is cleared; recreate it here if gone.
                self._ensure_progress_timer()
        except Exception as e:
            dbg("media/_on_play_pause: suppressed: %s" % e)

    def _on_seek(self, scale, scroll_type, value):
        if getattr(self, "_destroyed", False) or self._playbin is None:
            return False
        try:
            clock_none = getattr(Gst, "CLOCK_TIME_NONE", (1 << 64) - 1)
            max_dur_ns = _MAX_MEDIA_DUR_SEC * Gst.SECOND
            ok_st, state, pending = self._playbin.get_state(0)
            if state == Gst.State.NULL and pending == Gst.State.VOID_PENDING:
                return False
            ok, dur = self._playbin.query_duration(Gst.Format.TIME)
            if ok and 0 < dur < clock_none and dur <= max_dur_ns:
                val_f = float(value)
                if not math.isfinite(val_f):
                    return False
                upper = float(scale.get_adjustment().get_upper())
                if not math.isfinite(upper) or upper <= 0.0:
                    upper = 1.0
                frac = max(0.0, min(1.0, val_f / upper))
                target_ns = max(0, min(int(dur), int(frac * dur)))
                self._playbin.seek_simple(
                    Gst.Format.TIME,
                    Gst.SeekFlags.FLUSH | Gst.SeekFlags.KEY_UNIT,
                    target_ns)
        except Exception as e:
            dbg("media/_on_seek: suppressed: %s" % e)
        return False

    # → REF MED-DOC-38
    def _tick_player(self):
        if getattr(self, "_destroyed", False) or self._playbin is None:
            self._progress_timer = 0
            return False
        try:
            ok, state, pending = self._playbin.get_state(0)
            if (state != Gst.State.PLAYING
                    and pending != Gst.State.PLAYING):
                # Playback is not running (or starting) – timer off;
                # _on_play_pause re-creates it on the next start.
                self._progress_timer = 0
                return False
            clock_none = getattr(Gst, "CLOCK_TIME_NONE", (1 << 64) - 1)
            max_dur_ns = _MAX_MEDIA_DUR_SEC * Gst.SECOND
            ok, pos = self._playbin.query_position(Gst.Format.TIME)
            ok2, dur = self._playbin.query_duration(Gst.Format.TIME)
            if ok and 0 <= pos < clock_none and pos <= max_dur_ns:
                sec = pos // Gst.SECOND
                lbl = getattr(self, "_pos_label", None)
                if lbl is not None and sec != getattr(self, "_pos_last_sec", -1):
                    self._pos_last_sec = sec
                    lbl.set_text(format_seconds(sec))
                if ok2 and 0 < dur < clock_none and dur <= max_dur_ns:
                    # → REF MED-SEEK-1
                    self._ensure_seek_range(dur)
                    self._update_seek_pos(pos)
        except Exception as e:
            dbg("media/_tick_player: suppressed: %s" % e)
        return True  # keep running

    # → REF MED-DOC-39
    def _ensure_seek_range(self, dur_ns):
        scale = getattr(self, "_seek_scale", None)
        if scale is None:
            return
        upper = max(1, min(_MAX_MEDIA_DUR_SEC, int(dur_ns // Gst.SECOND)))
        adj = scale.get_adjustment()
        cur_upper = adj.get_upper()
        if not math.isfinite(cur_upper) or abs(cur_upper - upper) > 1:
            dbg("Slider range adjusted: 0–%d s (was 0–%s s)"
                % (upper, int(cur_upper) if math.isfinite(cur_upper) else "?"))
            adj.configure(0.0, 0.0, float(upper), 1.0, 10.0, 0.0)

    # → REF MED-DOC-40
    def _update_seek_pos(self, pos_ns):
        if getattr(self, "_seek_dragging", False):
            return          # user is dragging – do not push
        scale = getattr(self, "_seek_scale", None)
        if scale is None:
            return
        sec = pos_ns / Gst.SECOND
        adj = scale.get_adjustment()
        # Threshold small enough for short tracks, large enough so
        # the slider does not jitter on every tick.
        if abs(adj.get_value() - sec) > 0.75:
            scale.set_value(sec)

    def _on_seek_press(self, widget, event):
        self._seek_dragging = True
        return False        # let GTK keep processing the event

    def _on_seek_release(self, widget, event):
        self._seek_dragging = False
        return False        # let GTK keep processing the event

    def _stop_playback(self):
        # B3: tear down the timer (it otherwise runs forever, even
        # after window destruction) and cleanly NULL the player.
        # F79: the deletion monitor of the old file goes with it –
        # the new render re-arms it in _finish_audio.
        self._dauerplay_watch(None)
        self._audio_path = None
        self._audio_err_shown = False
        self._pos_last_sec = -1
        if self._progress_timer:
            try:
                GLib.source_remove(self._progress_timer)
            except Exception as e:
                dbg("media/_stop_playback: timer suppressed: %s" % e)
            self._progress_timer = 0
        if self._playbin is not None:
            try:
                self._playbin.set_state(Gst.State.NULL)
            except Exception as e:
                dbg("media/_stop_playback: suppressed: %s" % e)

    def _destroy_playbin(self):
        # B3: full teardown on panel destroy – disconnect bus signal
        # handlers, remove signal watch, NULL and release playbin so
        # GStreamer holds no bound-method reference to the dead panel.
        self._stop_playback()
        bus = getattr(self, "_playbin_bus", None)
        if bus is None and self._playbin is not None:
            try:
                bus = self._playbin.get_bus()
            except Exception:
                bus = None
        if bus is not None:
            for hid in getattr(self, "_playbin_bus_hids", ()):
                try:
                    if bus.handler_is_connected(hid):
                        bus.disconnect(hid)
                except Exception as e:
                    dbg("media/_destroy_playbin: disconnect suppressed: %s" % e)
            try:
                bus.remove_signal_watch()
            except Exception as e:
                dbg("media/_destroy_playbin: watch suppressed: %s" % e)
        self._playbin_bus = None
        self._playbin_bus_hids = []
        self._playbin = None
        self._btn_play = None
        self._btn_play_img = None
        self._btn_dplay = None
        self._seek_scale = None
        self._pos_label = None

    # → REF MED-DAUERPLAY-1
    def _dauerplay_start(self):
        # F79: auto-start the just-rendered audio file – the toggle
        # wins, no manual Play click needed. _on_play_pause toggles
        # by state, and after _stop_playback the state is NULL.
        if getattr(self, "_destroyed", False) or self._playbin is None:
            return
        try:
            ok, state, pending = self._playbin.get_state(0)
            if (state != Gst.State.PLAYING
                    and pending != Gst.State.PLAYING):
                self._on_play_pause()
        except Exception as e:
            dbg("media/_dauerplay_start: suppressed: %s" % e)

    # → REF MED-DAUERPLAY-1
    def _dauerplay_watch(self, path):
        # F79/B1: one Gio file monitor on the PLAYING audio file –
        # deleting it (from Nemo or outside) advances to the next
        # audio file in the folder while Dauerplay is on. Never arm
        # a monitor once teardown has started.
        try:
            if getattr(self, "_dauerplay_mon", None) is not None:
                self._dauerplay_mon.cancel()
                self._dauerplay_mon = None
            if (not path or getattr(self, "_destroyed", False)
                    or not getattr(self, "_dauerplay", False)):
                return
            mon = Gio.File.new_for_path(path).monitor_file(
                Gio.FileMonitorFlags.NONE, None)
            mon.connect("changed", self._on_dauerplay_file_changed)
            self._dauerplay_mon = mon
        except Exception as e:
            dbg("media/_dauerplay_watch: suppressed: %s" % e)

    # → REF MED-DAUERPLAY-1
    def _on_dauerplay_file_changed(self, mon, gfile, other, event):
        # F79: only a real deletion of the previewed file counts;
        # the idle hop lets the panel clear its preview first
        # (set_selection of the advance cancels this very monitor –
        # allowed, F74 lore).
        if getattr(self, "_destroyed", False):
            return
        if event != Gio.FileMonitorEvent.DELETED:
            return
        if not getattr(self, "_dauerplay", False):
            return
        path = getattr(self, "_path", None)
        try:
            gpath = gfile.get_path() if gfile else None
        except Exception:
            gpath = None
        if not path or not gpath or gpath != path:
            return
        GLib.idle_add(self._dauerplay_advance, path)

    # → REF MED-DAUERPLAY-1
    def _dauerplay_advance(self, deleted):
        # F79/B3: the next audio file ALPHABETICALLY after the deleted
        # or finished one (wrap-around to the first when it was the
        # last) – rendered through the normal set_selection path, so
        # preview, x-bit/print buttons and auto-play stay in sync.
        if (getattr(self, "_destroyed", False)
                or not getattr(self, "_dauerplay", False)):
            return False
        cur = getattr(self, "_path", None)
        if cur and cur != deleted and os.path.exists(cur):
            return False
        try:
            folder = os.path.dirname(deleted) or "."
            exts = (".mp3", ".flac", ".ogg", ".opus",
                    ".m4a", ".wav", ".wma")
            old_name = os.path.basename(deleted)
            # P1: single bounded scandir pass in O(1) memory – avoids
            # allocating/sorting 100k+ entries on huge folders and only
            # checks is_file() on candidate audio extensions.
            after_min = None
            first_min = None
            scanned = 0
            deadline = time.monotonic() + 0.25
            try:
                with os.scandir(folder) as it:
                    for entry in it:
                        if scanned >= 10000:
                            break
                        if (scanned & 15) == 15 and time.monotonic() >= deadline:
                            break
                        scanned += 1
                        fname = entry.name
                        if not fname.lower().endswith(exts):
                            continue
                        try:
                            if not entry.is_file():
                                continue
                        except OSError:
                            continue
                        if fname > old_name:
                            if after_min is None or fname < after_min:
                                after_min = fname
                        if first_min is None or fname < first_min:
                            first_min = fname
            except Exception as e:
                dbg("media/_dauerplay_advance: scandir failed: %s" % e)
                return False
            nxt = after_min if after_min is not None else first_min
            if not nxt:
                dbg("media/_dauerplay_advance: no audio file left")
                return False
            dbg("media/_dauerplay_advance: %s -> %s" % (old_name, nxt))
            self.set_selection([nxt], folder)
            # 1.8.0: move Nemo's own row marker too, so the user
            # always sees where the playlist stands.
            self._nemo_select_row(nxt, folder)
        except Exception as e:
            dbg("media/_dauerplay_advance: suppressed: %s" % e)
        return False        # idle: run once

    # → REF MED-DAUERPLAY-1
    def _nemo_select_row(self, name, folder):
        # 1.8.0/P5: move Nemo's OWN selection row to the advanced-to
        # file – check this panel's own Nemo window first and stop as
        # soon as the matching row has been selected.
        try:
            want = Gio.File.new_for_path(
                os.path.join(folder, name)).get_uri()
            own_win = getattr(self, "_window", None)
            toplevels = []
            if isinstance(own_win, Gtk.Window) and own_win.get_visible():
                toplevels.append(own_win)
            for toplevel in Gtk.Window.list_toplevels():
                if toplevel is own_win:
                    continue
                if not isinstance(toplevel, Gtk.Window):
                    continue
                if not toplevel.get_visible():
                    continue
                if "Nemo" not in type(toplevel).__name__:
                    continue
                toplevels.append(toplevel)
            # 1.28.0: in F3 Dual-Pane, try the currently active NemoView
            # first so Dauerplay advances the row in the active pane even
            # when both panes show the same folder.
            own_st = getattr(own_win, "_previewer_state", None)
            _get_active = getattr(own_st, "get_active_view", None)
            active_nv = (_get_active() if callable(_get_active)
                         else getattr(own_st, "view", None))
            if (active_nv is not None
                    and not getattr(own_st, "destroyed", False)):
                try:
                    nv_alive = (not active_nv.in_destruction()
                                and active_nv.get_mapped()
                                and active_nv.get_realized())
                except Exception:
                    nv_alive = False
                if nv_alive:
                    active_views = []
                    self._nemo_collect_views(active_nv, active_views)
                    for view, kind in active_views:
                        if self._nemo_move_row_selection(view, kind, want):
                            return
            for toplevel in toplevels:
                views = []
                self._nemo_collect_views(toplevel, views)
                for view, kind in views:
                    if self._nemo_move_row_selection(view, kind, want):
                        return
        except Exception as e:
            dbg("media/_nemo_select_row: suppressed: %s" % e)

    # → REF MED-DAUERPLAY-1
    def _nemo_collect_views(self, widget, out):
        # 1.8.0 helper: recursive walk (list/compact = GtkTreeView,
        # icon = GtkIconView); non-containers just end the branch.
        try:
            if isinstance(widget, Gtk.TreeView):
                out.append((widget, "tree"))
            elif isinstance(widget, Gtk.IconView):
                out.append((widget, "icon"))
            if isinstance(widget, Gtk.Container):
                for child in widget.get_children():
                    self._nemo_collect_views(child, out)
        except Exception as e:
            dbg("media/_nemo_collect_views: suppressed: %s" % e)

    # → REF MED-DAUERPLAY-1
    def _nemo_move_row_selection(self, view, kind, want):
        # 1.8.0 helper: unselect all, select the matching row
        # (NemoListModel column 0 holds the Nemo.File) and scroll
        # it into view, centered. Returns True on match.
        try:
            model = view.get_model()
            if model is None:
                return False
            # 1.8.2: PyGObject quirk - Gtk built-in models return
            # (ok, iter) from get_iter_first/iter_next, C models
            # like NemoListModel return the iter directly (deploy
            # feedback: "cannot unpack non-iterable TreeIter").
            first = model.get_iter_first()
            if isinstance(first, tuple):
                ok, it = first
            else:
                ok, it = first is not None, first
            while ok and it is not None:
                if self._nemo_row_uri(model, it) == want:
                    path = model.get_path(it)
                    if kind == "tree":
                        sel = view.get_selection()
                        sel.unselect_all()
                        sel.select_iter(it)
                        view.scroll_to_cell(path, None, True, 0.5, 0.0)
                    else:
                        view.unselect_all()
                        view.select_path(path)
                        view.scroll_to_path(path, True, 0.5, 0.5)
                    return True
                nxt = model.iter_next(it)
                if isinstance(nxt, tuple):
                    ok, it = nxt
                else:
                    ok, it = nxt is not None, nxt
        except Exception as e:
            dbg("media/_nemo_move_row_selection: suppressed: %s" % e)
        return False

    # → REF MED-DAUERPLAY-1
    def _nemo_row_uri(self, model, it):
        # 1.8.0 helper: the row's file URI (column 0 = Nemo.File);
        # rows without a file object (headers etc.) yield None.
        # 1.8.2: fallback to the URI string column (1) - column
        # layouts differ between Nemo versions.
        try:
            val = model.get_value(it, 0)
            if val is not None:
                return val.get_uri()
        except Exception:
            pass
        try:
            val = model.get_value(it, 1)
            if isinstance(val, str):
                return val
        except Exception:
            pass
        return None

    # → REF MED-DAUERPLAY-1
    def _on_dauerplay_toggled(self, btn):
        # F79: the toggle survives re-renders (state on self, the
        # button is rebuilt per audio preview). Switching it on
        # while an audio file is open starts it right away; for
        # non-audio previews nothing starts (no stale playbin).
        if getattr(self, "_destroyed", False):
            return
        self._dauerplay = btn.get_active()
        dbg("media/dauerplay: %s" % self._dauerplay)
        if not self._dauerplay:
            self._dauerplay_watch(None)
            return
        cur = getattr(self, "_path", None)
        if getattr(self, "_audio_path", None) \
                and self._audio_path == cur:
            self._dauerplay_start()
            self._dauerplay_watch(cur)

    # → REF MED-DOC-41
    def _on_exif_more(self, *a):
        # F50 photo view – delegates to the shared tag table;
        # the clicked button is the trigger (F66 II tint).
        self._on_tags_more(_("EXIF details"), a[0] if a else None)

    # → REF MED-DOC-42
    def _on_id3_more(self, *a):
        # F61 audio view – delegates to the shared tag table.
        self._on_tags_more(_("Audio tags"), a[0] if a else None)

    # → REF MED-DOC-43
    def _on_video_more(self, *a):
        # F62 video view – delegates to the shared tag table.
        self._on_tags_more(_("Video tags"), a[0] if a else None)

    # → REF MED-DOC-46
    def _tags_aux_follow(self, title):
        # The render entry points record their kind title; the
        # render hook rebuilds the open tags column (PAN-AUX-3).
        self._tags_title = title

    # → REF MED-DOC-44
    def _on_tags_more(self, title, trigger=None):
        # F66 II: ONE view per panel (user wish) – the SAME key
        # collapses the open column again (→ REF PAN-AUX-1).
        full = "%s – %s" % (title, os.path.basename(self._path))
        view, store = _tags_table_widget()
        self._open_aux("tags", full, view,
                       refresh=self._tags_aux_refresh,
                       trigger=trigger)
        if self._aux_key != "tags":
            return
        self._tags_title = title
        self._tags_store = store
        self._tags_aux_fill(self._path)

    # → REF MED-DOC-45
    def _tags_aux_refresh(self):
        # PAN-AUX-3 render hook: rebuilds the table for the new
        # media file; non-media selections close the column.
        if not self._tags_title or not self._path:
            return None
        view, store = _tags_table_widget()
        self._tags_store = store
        self._tags_aux_fill(self._path)
        full = "%s – %s" % (self._tags_title,
                            os.path.basename(self._path))
        return full, view

    # → REF MED-DOC-48
    def _tags_aux_fill(self, path):
        # R9/P5: the exiftool worker is pure text work – poll loop
        # cancels and reaps the subprocess immediately if a newer
        # request or panel teardown supersedes this generation.
        self._tags_gen += 1
        gen = self._tags_gen

        def _cancelled():
            return (getattr(self, "_destroyed", False)
                    or gen != self._tags_gen)

        def worker():
            rows = _exiftool_tag_rows(path, cancel_cb=_cancelled)
            if _cancelled():
                return

            def apply():
                # Panel gone or a newer "more" request took over – drop.
                if _cancelled():
                    return False
                store = self._tags_store
                if store is None:
                    return False
                store.clear()
                if rows:
                    for name, val in rows:
                        store.append([name, val])
                else:
                    store.append([_("Info:"), _("no tags found")])
                return False
            try:
                GLib.idle_add(apply)
            except Exception as e:
                dbg("media/_tags_aux_fill: idle failed: %s" % e)

        try:
            threading.Thread(target=worker, daemon=True).start()
        except Exception as e:
            dbg("media/_tags_aux_fill: thread start failed: %s" % e)

    # → REF MED-DOC-49
    def _more_button(self, handler):
        # F82: one builder for the three media "more" buttons –
        # the label mirrors the column state (open reads "less").
        open_ = self._aux_key == "tags"
        btn = Gtk.Button(label=_("less") if open_ else _("more"))
        btn.set_halign(Gtk.Align.START)
        btn.set_margin_top(10)
        btn.set_margin_start(10)
        btn.set_tooltip_text(
            _("Hide the second column") if open_
            else _("Show all details in a second column"))
        btn.connect("clicked", handler)
        if open_:
            # A button rebuilt while the view is open becomes the
            # registered trigger – the close flip must reach THIS
            # button, not a stale one from the last open.
            self._aux_trigger = btn
        return btn


PREVIEWER_VERSION = "1.28.4"
dbg("previewer_render_media %s loaded (F31: image/SVG/audio/video "
    "renderer; F79: Dauerplay toggle; R9/B7 discipline and caps stay)"
    % PREVIEWER_VERSION)