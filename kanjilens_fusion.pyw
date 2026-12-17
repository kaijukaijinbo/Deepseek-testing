"""KanjiLens Fusion — desktop-first Qt UI with responsive workers.

This is a standalone rewrite based on the supplied reference files, with its own
service layer. Heavy dictionary/OCR/HTTP tasks run in QThreadPool workers, UI
pages are constructed once, tab refreshes are deferred, and search is debounced.
"""
from __future__ import annotations

import logging
import re
import ctypes
import os
import hashlib
import tempfile
import platform
import sys
import time
import threading
import traceback
from datetime import datetime
from pathlib import Path
from urllib.parse import quote

# Help Qt choose sane high-DPI behavior before QApplication is created.
os.environ.setdefault("QT_ENABLE_HIGHDPI_SCALING", "1")
os.environ.setdefault("QT_AUTO_SCREEN_SCALE_FACTOR", "1")

from PIL import Image
from PySide6.QtCore import (
    QObject, QTimer, Qt, QSize, QRect, QRectF, QPointF, QEvent, Signal, Slot, QUrl, QUrlQuery,
    QSignalBlocker,
)
from PySide6.QtGui import (
    QAction, QColor, QDesktopServices, QFont, QFontMetrics, QIcon, QPainter, QPainterPath, QPen, QPixmap, QImage, QKeySequence, QShortcut,
)
from PySide6.QtNetwork import QLocalServer, QLocalSocket
from PySide6.QtCore import QLockFile
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QGridLayout,
    QLabel, QPushButton, QToolButton, QStackedWidget, QLineEdit, QListWidget,
    QListWidgetItem, QTextBrowser, QFrame, QSplitter, QComboBox, QTableWidget,
    QTableWidgetItem, QHeaderView, QAbstractItemView, QMessageBox, QInputDialog, QCheckBox,
    QFileDialog, QPlainTextEdit, QSystemTrayIcon, QMenu,
    QSizePolicy, QDialog, QSlider, QScrollArea, QToolTip, QTabWidget,
    QStyledItemDelegate, QStyle, QAbstractButton, QSpinBox,
)

import kanjilens_core as kb
import kanjilens_diagnostics as diagnostics
from kanjilens_drawpad import DrawPadWindow
from kanjilens_runtime import TaskHub
from potplayer_server import PotPlayerService

APP_NAME = "KanjiLens Fusion"
APP_VERSION = "1.5.4"
BASE_DIR = Path(__file__).resolve().parent
LOG_PATH = Path(kb.LOG_PATH)

# Calm navy / teal styling instead of the prior black / red / gold palette.
C = {
    "bg": "#091321", "sidebar": "#0d1a2a", "panel": "#111f31",
    "panel2": "#17283d", "panel3": "#1b3046", "line": "#263b53",
    "fg": "#eaf2fb", "muted": "#9cafc5", "quiet": "#7188a2",
    "accent": "#55d6be", "accent_dark": "#143e42", "gold": "#e8bf73",
    "blue": "#8cc9ef", "red": "#f08b8b", "green": "#75dba4",
}


class HotkeyBridge(QObject):
    activated = Signal(str, float)
    native_snip_ready = Signal(object, int, float)
    native_snip_failed = Signal(str, int)
    native_snip_cancelled = Signal(int)
    legacy_capture_requested = Signal(float)
    capture_rejected = Signal()


class CaptureExtensionProcess(QObject):
    """Own the screen-capture selector in a separate Windows process.

    The extension handles global hotkeys, DXGI/MSS acquisition, and its native
    Win32 selector without sharing the main application's Python interpreter,
    GIL, Qt event loop, or logger. A private authenticated Windows named pipe
    carries commands and the selected PIL image back to the OCR UI.
    """
    ready = Signal(object)
    disconnected = Signal(str)

    def __init__(self, bridge, combos=None, parent=None):
        super().__init__(parent)
        self.bridge = bridge
        self.combos = dict(combos or HOTKEY_DEFAULTS)
        self._listener = None
        self._connection = None
        self._process = None
        self._address = ""
        self._authkey = b""
        self._send_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._connected = threading.Event()
        self._ready_reported = threading.Event()
        self._stop_event = threading.Event()
        self._snip_active = False
        self._active_generation = 0
        self._started = False
        self._intentional_stop = False
        self._last_requested_at = 0.0
        self.error = ""
        self.pid = 0

    @property
    def snip_active(self):
        with self._state_lock:
            return bool(self._snip_active)

    @property
    def is_ready(self):
        return bool(self._connected.is_set() and self._ready_reported.is_set()
                    and self._process is not None and self._process.poll() is None)

    def start(self):
        if self._started:
            return bool(self._process is not None and self._process.poll() is None)
        self._started = True
        if os.name != "nt":
            self.error = "The capture extension requires Windows named pipes and Win32 capture APIs."
            self.ready.emit({"ok": False, "failed_actions": list(self.combos), "error": self.error})
            return False
        try:
            import json
            import subprocess
            import uuid
            from multiprocessing.connection import Listener

            self._address = rf"\\.\pipe\KanjiLensFusionCapture_{os.getpid()}_{uuid.uuid4().hex}"
            self._authkey = os.urandom(32)
            self._listener = Listener(self._address, family="AF_PIPE", authkey=self._authkey)
            extension_file = BASE_DIR / "kanjilens_capture_extension.pyw"
            if not extension_file.is_file():
                raise FileNotFoundError(f"Capture extension file is missing: {extension_file}")
            interpreter = Path(sys.executable)
            pythonw = interpreter.with_name("pythonw.exe")
            if pythonw.is_file():
                interpreter = pythonw
            command = [
                str(interpreter), str(extension_file),
                "--pipe", self._address,
                "--key", self._authkey.hex(),
                "--parent-pid", str(os.getpid()),
                "--combos", json.dumps(self.combos, ensure_ascii=False),
            ]
            creationflags = int(getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000))
            self._process = subprocess.Popen(
                command,
                cwd=str(BASE_DIR),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                close_fds=True,
                creationflags=creationflags,
            )
            self.pid = int(self._process.pid)
            threading.Thread(
                target=self._accept_and_read,
                name="KanjiLensCaptureIPC",
                daemon=True,
            ).start()
            threading.Thread(
                target=self._startup_watchdog,
                name="KanjiLensCaptureStartupWatchdog",
                daemon=True,
            ).start()
            kb._klog.info(
                "Capture extension process launched · pid=%d interpreter=%s ipc=authenticated-windows-named-pipe",
                self.pid, interpreter.name,
            )
            return True
        except Exception as exc:
            self.error = f"Could not start the capture extension: {type(exc).__name__}: {exc}"
            kb._klog.error("Capture extension startup failed · %s", self.error, exc_info=True)
            self._report_ready({"ok": False, "failed_actions": list(self.combos), "error": self.error})
            self._close_listener()
            return False

    def _startup_watchdog(self):
        deadline = time.monotonic() + 15.0
        while not self._stop_event.is_set() and not self._ready_reported.is_set():
            self._ready_reported.wait(0.1)
            if self._ready_reported.is_set():
                return
            process = self._process
            if process is not None and process.poll() is not None:
                self.error = f"Capture extension exited during startup · exit_code={process.returncode}"
                self._report_ready({"ok": False, "failed_actions": list(self.combos), "error": self.error})
                self._close_listener()
                return
            if time.monotonic() >= deadline:
                self.error = "Capture extension did not connect to KanjiLens within 15 seconds."
                self._report_ready({"ok": False, "failed_actions": list(self.combos), "error": self.error})
                process = self._process
                if process is not None and process.poll() is None:
                    try:
                        process.terminate()
                    except Exception:
                        pass
                self._close_listener()
                return

    def _accept_and_read(self):
        connection = None
        try:
            connection = self._listener.accept()
            self._connection = connection
            self._connected.set()
            kb._klog.info("Capture extension connected · pid=%d", self.pid)
            while not self._stop_event.is_set():
                message = connection.recv()
                self._handle_message(message)
        except EOFError:
            if not self._intentional_stop:
                self.error = "Capture extension closed its IPC connection."
        except (OSError, BrokenPipeError, ConnectionError) as exc:
            if not self._intentional_stop:
                self.error = f"Capture extension IPC disconnected: {exc}"
        except Exception as exc:
            if not self._intentional_stop:
                self.error = f"Capture extension IPC failed: {type(exc).__name__}: {exc}"
                kb._klog.error("Capture extension IPC reader failed", exc_info=True)
        finally:
            if connection is not None:
                try:
                    connection.close()
                except Exception:
                    pass
            self._connection = None
            self._connected.clear()
            if not self._ready_reported.is_set() and not self._intentional_stop:
                self._report_ready({"ok": False, "failed_actions": list(self.combos),
                                    "error": self.error or "Capture extension disconnected before becoming ready."})
            if not self._intentional_stop:
                with self._state_lock:
                    was_active = self._snip_active
                    generation = self._active_generation
                    self._snip_active = False
                    self._active_generation = 0
                if was_active:
                    self.bridge.native_snip_failed.emit(
                        "The separate capture extension stopped during selection. "
                        "The main application is still running; try the capture shortcut again.",
                        int(generation or 0),
                    )
                kb._klog.error("Capture extension disconnected · %s", self.error or "connection closed")
                self.disconnected.emit(self.error or "Capture extension disconnected.")

    def _report_ready(self, status):
        if self._ready_reported.is_set():
            return
        self._ready_reported.set()
        self.ready.emit(dict(status or {}))

    def _handle_message(self, message):
        if not isinstance(message, dict):
            kb._klog.warning("Ignored malformed capture extension message · type=%s", type(message).__name__)
            return
        kind = str(message.get("type") or "")
        if kind == "ready":
            status = {
                "ok": bool(message.get("ok")),
                "pid": self.pid,
                "registered_actions": list(message.get("registered_actions") or []),
                "failed_actions": list(message.get("failed_actions") or []),
                "error": str(message.get("error") or ""),
            }
            kb._klog.info(
                "Capture extension initialization result · ok=%s registered=%s failed=%s error=%s",
                status["ok"], status["registered_actions"], status["failed_actions"], status["error"] or "none",
            )
            self._report_ready(status)
        elif kind == "capture_started":
            with self._state_lock:
                self._snip_active = True
                self._active_generation = int(message.get("generation", 0))
                self._last_requested_at = float(message.get("requested_at") or time.perf_counter())
        elif kind == "capture_finished":
            with self._state_lock:
                if int(message.get("generation", 0)) in (0, self._active_generation):
                    self._snip_active = False
                    self._active_generation = 0
        elif kind == "activated":
            self.bridge.activated.emit(str(message.get("action") or ""),
                                       float(message.get("received_at") or time.perf_counter()))
        elif kind == "legacy_capture_requested":
            self.bridge.legacy_capture_requested.emit(float(message.get("requested_at") or time.perf_counter()))
        elif kind == "snip_ready":
            generation = int(message.get("generation", 0))
            requested_at = float(message.get("requested_at") or time.perf_counter())
            result = message.get("result")
            try:
                if not isinstance(result, dict) or result.get("image") is None:
                    raise RuntimeError("Capture extension returned no selected image.")
                received_at = float(result.get("native_snip_received_at") or time.perf_counter())
                result = prepare_ocr_review_images(result, requested_at=received_at)
                self.bridge.native_snip_ready.emit(result, generation, requested_at)
                kb._klog.info(
                    "Capture extension image received by main process · generation=%d size=%sx%s ipc_to_ui_ms=%.1f",
                    generation, result["image"].width, result["image"].height,
                    (time.perf_counter() - received_at) * 1000.0,
                )
            except Exception as exc:
                kb._klog.error("Could not receive selected image from capture extension · %s", exc, exc_info=True)
                self.bridge.native_snip_failed.emit(str(exc), generation)
            finally:
                # Acknowledge receipt on this independent IPC thread, not the Qt
                # thread. A frozen main UI therefore cannot hold the selector
                # process's capture lock or prevent the next snip.
                self.finish_native_snip(generation)
        elif kind == "snip_failed":
            with self._state_lock:
                self._snip_active = False
                self._active_generation = 0
            self.bridge.native_snip_failed.emit(str(message.get("message") or "Capture failed."),
                                                int(message.get("generation", 0)))
        elif kind == "snip_cancelled":
            with self._state_lock:
                self._snip_active = False
                self._active_generation = 0
            self.bridge.native_snip_cancelled.emit(int(message.get("generation", 0)))
        elif kind == "stopped":
            kb._klog.info("Capture extension reported clean shutdown")
        else:
            kb._klog.debug("Ignored unknown capture extension message · type=%s", kind)

    def _send(self, message):
        connection = self._connection
        if connection is None or not self._connected.is_set() or self._stop_event.is_set():
            return False
        try:
            with self._send_lock:
                connection.send(message)
            return True
        except Exception as exc:
            kb._klog.warning("Could not send command to capture extension · %s", exc)
            return False

    def request_native_snip(self, trigger_received_at=None, modifier_mask=None):
        requested_at = float(trigger_received_at or time.perf_counter())
        # Reserve before sending: the extension may capture and report a very
        # small ROI quickly enough for the IPC reader to receive completion
        # before connection.send() returns to this caller.
        with self._state_lock:
            if self._snip_active:
                return True
            self._snip_active = True
            self._active_generation = 0
            self._last_requested_at = requested_at
        if not self._send({"type": "capture", "requested_at": requested_at}):
            with self._state_lock:
                if self._active_generation == 0:
                    self._snip_active = False
            return False
        return True

    def finish_native_snip(self, generation):
        with self._state_lock:
            self._snip_active = False
            if int(generation) in (0, self._active_generation):
                self._active_generation = 0
        self._send({"type": "finish", "generation": int(generation)})

    def _close_listener(self):
        listener, self._listener = self._listener, None
        if listener is not None:
            try:
                listener.close()
            except Exception:
                pass

    def stop(self):
        if self._intentional_stop:
            return
        self._intentional_stop = True
        # Send shutdown before closing the command gate.
        self._send({"type": "shutdown"})
        self._stop_event.set()
        process = self._process
        if process is not None and process.poll() is None:
            try:
                process.wait(timeout=1.5)
            except Exception:
                try:
                    process.terminate()
                    process.wait(timeout=1.0)
                except Exception:
                    try:
                        process.kill()
                    except Exception:
                        pass
        connection, self._connection = self._connection, None
        if connection is not None:
            try:
                connection.close()
            except Exception:
                pass
        self._close_listener()
        with self._state_lock:
            self._snip_active = False
            self._active_generation = 0
        kb._klog.info("Capture extension shutdown requested · pid=%s", self.pid or "not-started")


# Default bindings for a fresh install, a settings reset, or an existing
# install whose capture binding was never explicitly configured. Ctrl+Shift+1
# is the requested instant OCR snip shortcut; Ctrl+Shift+X opens the dictionary
# search with the cursor ready to type (it used to repeat the last OCR region).
HOTKEY_DEFAULTS = {"capture": "ctrl+shift+1", "search": "ctrl+shift+x"}
HOTKEY_ACTION_NAMES = {"capture": "Capture", "search": "Dictionary search"}

# Special (non-single-character) keys this app knows how to register as a
# Windows global hotkey: normalized token -> (virtual-key code, pynput Key
# enum name, Title-Case label for display).
_HOTKEY_SPECIAL_KEYS = {
    "print_screen": (0x2C, "print_screen", "Print Screen"),
    "pause": (0x13, "pause", "Pause"),
    "scroll_lock": (0x91, "scroll_lock", "Scroll Lock"),
    "insert": (0x2D, "insert", "Insert"),
    "delete": (0x2E, "delete", "Delete"),
    "home": (0x24, "home", "Home"),
    "end": (0x23, "end", "End"),
    "page_up": (0x21, "page_up", "Page Up"),
    "page_down": (0x22, "page_down", "Page Down"),
    "esc": (0x1B, "esc", "Esc"),
    "tab": (0x09, "tab", "Tab"),
    "space": (0x20, "space", "Space"),
    "f1": (0x70, "f1", "F1"), "f2": (0x71, "f2", "F2"), "f3": (0x72, "f3", "F3"),
    "f4": (0x73, "f4", "F4"), "f5": (0x74, "f5", "F5"), "f6": (0x75, "f6", "F6"),
    "f7": (0x76, "f7", "F7"), "f8": (0x77, "f8", "F8"), "f9": (0x78, "f9", "F9"),
    "f10": (0x79, "f10", "F10"), "f11": (0x7A, "f11", "F11"), "f12": (0x7B, "f12", "F12"),
}
_HOTKEY_MODIFIER_NATIVE = {"ctrl": 0x0002, "shift": 0x0004, "alt": 0x0001, "win": 0x0008}
_HOTKEY_MODIFIER_LABEL = {"ctrl": "Ctrl", "shift": "Shift", "alt": "Alt", "win": "Win"}


def normalize_hotkey_combo(combo):
    """Canonical form this app stores and parses: lowercase, spaces become
    underscores, '+'-joined, modifiers (if any) before the one real key."""
    parts = [p.strip().lower().replace(" ", "_") for p in str(combo or "").split("+")]
    return "+".join(p for p in parts if p)


def parse_hotkey_combo(combo):
    """Parse a normalized combo string into (native_modifiers, virtual_key,
    pynput_combo_string). Raises ValueError, with a reason meant to be shown
    to the user as-is, for anything this app can't register."""
    combo = normalize_hotkey_combo(combo)
    modifiers = 0
    pynput_mods = []
    key_token = None
    for part in combo.split("+") if combo else []:
        if part in _HOTKEY_MODIFIER_NATIVE:
            modifiers |= _HOTKEY_MODIFIER_NATIVE[part]
            pynput_mods.append(f"<{'cmd' if part == 'win' else part}>")
        elif key_token is None:
            key_token = part
        else:
            raise ValueError(f"Only one non-modifier key is allowed in a hotkey (got {combo!r}).")
    if not key_token:
        raise ValueError("A hotkey needs one non-modifier key, not just modifiers.")
    if key_token in _HOTKEY_SPECIAL_KEYS:
        virtual_key, pynput_name, _label = _HOTKEY_SPECIAL_KEYS[key_token]
        pynput_key = f"<{pynput_name}>"
    elif len(key_token) == 1 and key_token.isalnum():
        virtual_key = ord(key_token.upper())
        pynput_key = key_token
    else:
        raise ValueError(f"{key_token!r} isn't a key this app can bind (in {combo!r}).")
    return modifiers, virtual_key, "+".join(pynput_mods + [pynput_key])


def describe_hotkey_combo(combo):
    """Human-readable label for display, e.g. 'ctrl+print_screen' -> 'Ctrl + Print Screen'."""
    parts = normalize_hotkey_combo(combo).split("+") if combo else []
    labels = []
    for p in parts:
        if p in _HOTKEY_MODIFIER_LABEL:
            labels.append(_HOTKEY_MODIFIER_LABEL[p])
        elif p in _HOTKEY_SPECIAL_KEYS:
            labels.append(_HOTKEY_SPECIAL_KEYS[p][2])
        else:
            labels.append(p.upper())
    return " + ".join(labels) if labels else "(not set)"


def native_selector_region_rects(width, height, selection, border=2):
    """Return the four visible overlay bands surrounding a clear selection."""
    width, height = max(0, int(width)), max(0, int(height))
    if not selection:
        return ((0, 0, width, height),) if width and height else ()
    x1, y1, x2, y2 = (int(value) for value in selection)
    left, right = sorted((max(0, min(width, x1)), max(0, min(width, x2))))
    top, bottom = sorted((max(0, min(height, y1)), max(0, min(height, y2))))
    border = max(1, int(border))
    if right - left <= border * 2 or bottom - top <= border * 2:
        return ((0, 0, width, height),) if width and height else ()
    rects = (
        (0, 0, width, min(height, top + border)),
        (0, max(0, bottom - border), width, height),
        (0, min(height, top + border), min(width, left + border), max(0, bottom - border)),
        (max(0, right - border), min(height, top + border), width, max(0, bottom - border)),
    )
    return tuple(rect for rect in rects if rect[2] > rect[0] and rect[3] > rect[1])


def native_set_frame_opaque(frame):
    """Set the alpha byte of a writable, C-contiguous HxWx4 BGRA frame to 255 in place."""
    import numpy as np
    if sys.byteorder == "little" and frame.flags["C_CONTIGUOUS"] and frame.flags["WRITEABLE"]:
        packed = frame.view(np.uint32)
        np.bitwise_or(packed, np.uint32(0xFF000000), out=packed)
    else:
        frame[:, :, 3] = 255
    return frame


def native_selector_build_dimmed_frame(frame_bgra, factor=0.5):
    """Create the frozen, dimmed selector backdrop (opaque BGRA) from a frame.

    The default ~50% dim is one integer pass over the packed 32-bit pixels:
    one output allocation and no float32 temporaries, which keeps the capture
    worker fast and avoids large allocations under memory pressure. Other
    factors use a 256-entry lookup table.
    """
    import numpy as np
    frame = np.asarray(frame_bgra, dtype=np.uint8)
    if frame.ndim != 3 or frame.shape[2] != 4:
        raise ValueError(f"Expected an HxWx4 BGRA frame, got {frame.shape!r}")
    if not frame.flags["C_CONTIGUOUS"]:
        frame = np.ascontiguousarray(frame)
    factor = max(0.15, min(0.85, float(factor)))
    if abs(factor - 0.5) <= 0.03 and sys.byteorder == "little":
        packed = frame.view(np.uint32).reshape(frame.shape[:2])
        out = np.right_shift(packed, 1)
        np.bitwise_and(out, np.uint32(0x007F7F7F), out=out)
        np.bitwise_or(out, np.uint32(0xFF000000), out=out)
        return out.view(np.uint8).reshape(frame.shape)
    lut = np.minimum(np.arange(256, dtype=np.float32) * factor, 255.0).astype(np.uint8)
    dimmed = np.empty_like(frame)
    dimmed[:, :, :3] = lut[frame[:, :, :3]]
    dimmed[:, :, 3] = 255
    return dimmed


def native_selector_frame_with_clear_selection(frame_bgra, dimmed_bgra, desktop_rect, selection_global):
    """Return a dimmed frame with the selected desktop intersection restored."""
    import numpy as np
    frame = np.asarray(frame_bgra, dtype=np.uint8)
    dimmed = np.asarray(dimmed_bgra, dtype=np.uint8)
    if frame.shape != dimmed.shape or frame.ndim != 3 or frame.shape[2] != 4:
        raise ValueError("Frozen and dimmed BGRA buffers must have matching HxWx4 shapes")
    if not selection_global:
        return dimmed
    x, y, width, height = (int(v) for v in desktop_rect)
    left, top, right, bottom = (int(v) for v in selection_global)
    left, right = sorted((left, right))
    top, bottom = sorted((top, bottom))
    ix1, iy1 = max(left, x), max(top, y)
    ix2, iy2 = min(right, x + width), min(bottom, y + height)
    if ix2 <= ix1 or iy2 <= iy1:
        return dimmed
    frame_h, frame_w = frame.shape[:2]
    px1 = max(0, min(frame_w, int(np.floor((ix1 - x) * frame_w / max(1, width)))))
    py1 = max(0, min(frame_h, int(np.floor((iy1 - y) * frame_h / max(1, height)))))
    px2 = max(0, min(frame_w, int(np.ceil((ix2 - x) * frame_w / max(1, width)))))
    py2 = max(0, min(frame_h, int(np.ceil((iy2 - y) * frame_h / max(1, height)))))
    if px2 > px1 and py2 > py1:
        # Copy just the selected area; the rest is the dimmed frozen frame.
        out = dimmed.copy(order="C")
        out[py1:py2, px1:px2, :3] = frame[py1:py2, px1:px2, :3]
        out[py1:py2, px1:px2, 3] = 255
        return out
    return dimmed


def native_mss_split_virtual_desktop_frame(desktop_bgra, virtual_rect, monitor_specs, captured_at=None):
    """Split one detached MSS virtual-desktop BGRA frame into monitor frames.

    All coordinates are physical desktop coordinates. This intentionally uses
    the MSS monitor rectangles (not DXGI device names or Qt friendly names),
    so a monitor at negative X and a selection crossing the seam are handled
    without device-index guessing.
    """
    import numpy as np
    desktop = np.asarray(desktop_bgra, dtype=np.uint8)
    if desktop.ndim != 3 or desktop.shape[2] != 4:
        raise ValueError(f"Expected a BGRA virtual-desktop frame, got {desktop.shape}")
    virtual_left = int(virtual_rect["left"])
    virtual_top = int(virtual_rect["top"])
    desktop_height, desktop_width = desktop.shape[:2]
    if desktop_width != int(virtual_rect["width"]) or desktop_height != int(virtual_rect["height"]):
        raise ValueError("MSS virtual screenshot dimensions do not match its reported virtual rectangle")
    captured_at = float(captured_at if captured_at is not None else time.perf_counter())
    frames = []
    for spec in monitor_specs:
        x, y = int(spec["x"]), int(spec["y"])
        width, height = int(spec["width"]), int(spec["height"])
        sx, sy = x - virtual_left, y - virtual_top
        ex, ey = sx + width, sy + height
        if width < 1 or height < 1 or sx < 0 or sy < 0 or ex > desktop_width or ey > desktop_height:
            raise ValueError(
                f"Monitor {spec.get('device_name', 'unknown')} is outside the virtual frame: "
                f"monitor={(x, y, width, height)} virtual={(virtual_left, virtual_top, desktop_width, desktop_height)}"
            )
        # No copy when the crop is already contiguous (a single monitor, or a
        # full-width band): the frame simply views the grabbed buffer, which the
        # caller hands over. Only a non-contiguous or read-only crop is copied.
        frame = np.ascontiguousarray(desktop[sy:ey, sx:ex])
        if not frame.flags["WRITEABLE"]:
            frame = frame.copy()
        if frame.shape[:2] != (height, width):
            raise ValueError(f"MSS returned an incomplete monitor crop for {spec.get('device_name')}")
        native_set_frame_opaque(frame)
        frames.append({
            **spec,
            "frame": frame,
            "pixel_width": int(frame.shape[1]),
            "pixel_height": int(frame.shape[0]),
            "frame_timestamp": captured_at,
            "frame_age_ms": 0.0,
        })
    if len(frames) != len(monitor_specs):
        raise RuntimeError("MSS did not provide a frame for every attached monitor")
    return frames



def native_selector_merge_monitor_frames(monitor_specs, dxgi_frames, mss_frames):
    """Merge per-monitor DXGI and MSS images, keeping valid DXGI frames."""
    merged = {}
    for item in list(dxgi_frames or []) + list(mss_frames or []):
        rect = (int(item["x"]), int(item["y"]), int(item["width"]), int(item["height"]))
        is_dxgi = str(item.get("capture_backend", "")).startswith("DXcam")
        if rect not in merged or is_dxgi:
            merged[rect] = item
    ordered = []
    missing = []
    for spec in monitor_specs:
        rect = (int(spec["x"]), int(spec["y"]), int(spec["width"]), int(spec["height"]))
        frame = merged.get(rect)
        if frame is None:
            missing.append(rect)
        else:
            ordered.append(frame)
    if missing:
        raise RuntimeError(f"Could not obtain every attached display frame · missing={missing}")
    return ordered


def native_capture_frame_is_blank(frame, max_channel=3, minimum_signal_fraction=0.0005):
    """Detect the all-black surfaces returned by GDI/DXGI for some exclusive games.

    This intentionally catches only near-zero, almost completely uniform frames;
    dark game scenes remain valid captures.
    """
    import numpy as np
    arr = np.asarray(frame)
    if arr.ndim != 3 or arr.shape[2] < 3 or arr.size == 0:
        return True
    # Sample every 8th row and every 4th pixel (1/32 of the pixels, but every
    # cache line of the sampled rows): enough to tell a black surface from a
    # real image without streaming the whole multi-megabyte frame through RAM.
    sample = arr[::8, ::4, :3]
    maximum = int(sample.max())
    if maximum <= int(max_channel):
        return True
    signal_pixels = int(np.count_nonzero(np.max(sample, axis=2) > int(max_channel)))
    pixel_count = max(1, int(sample.shape[0]) * int(sample.shape[1]))
    return signal_pixels < max(4, int(pixel_count * float(minimum_signal_fraction)))


def native_rect_key(item):
    """(x, y, width, height) integer key of a monitor spec or frame dict."""
    return (int(item["x"]), int(item["y"]), int(item["width"]), int(item["height"]))


def native_dxcam_capture_monitor_frames(monitor_specs, dxcam_module=None, preferred_rect=None, progress_callback=None, quarantined_rects=None):
    """Capture each attached monitor once through DXGI Desktop Duplication.

    Returns every successfully captured output rather than failing the whole
    virtual desktop when one secondary display has no new frame. This matters
    for games: keep a valid exclusive-fullscreen game frame from DXGI, then let
    MSS fill only missing/static desktop monitors.
    """
    import re
    import time
    import numpy as np
    if dxcam_module is None:
        import dxcam as dxcam_module

    expected = {
        (int(item["x"]), int(item["y"]), int(item["width"]), int(item["height"])): dict(item)
        for item in monitor_specs
    }
    if not expected:
        raise RuntimeError("No monitor geometries were supplied to DXGI capture")

    factory = getattr(dxcam_module, "__factory", None)
    factory_outputs = getattr(factory, "outputs", None) if factory is not None else None
    outputs = []
    if factory_outputs is not None:
        for device_index, device_outputs in enumerate(factory_outputs):
            for output_index, output in enumerate(device_outputs):
                output_desc = getattr(output, "desc", None)
                attached = getattr(
                    output, "attached_to_desktop",
                    getattr(output_desc, "AttachedToDesktop", True),
                )
                if bool(attached):
                    outputs.append((device_index, output_index))
    else:
        info = str(dxcam_module.output_info() or "")
        for line in info.splitlines():
            match = re.search(r"Device\[(\d+)\]\s+Output\[(\d+)\]", line)
            if match:
                outputs.append((int(match.group(1)), int(match.group(2))))
        if not outputs:
            raise RuntimeError("DXcam did not expose any active DXGI outputs")

    preferred_rect = tuple(int(v) for v in preferred_rect) if preferred_rect is not None else None
    quarantined_rects = {tuple(int(v) for v in rect) for rect in (quarantined_rects or ())}
    if quarantined_rects:
        active_outputs = []
        for device_index, output_index in outputs:
            try:
                desc = factory_outputs[device_index][output_index].desc
                rect = desc.DesktopCoordinates
                rect_key = (int(rect.left), int(rect.top), int(rect.right - rect.left), int(rect.bottom - rect.top))
                if rect_key not in quarantined_rects:
                    active_outputs.append((device_index, output_index))
            except Exception:
                active_outputs.append((device_index, output_index))
        outputs = active_outputs
    if preferred_rect is not None:
        def output_priority(pair):
            device_index, output_index = pair
            try:
                desc = factory_outputs[device_index][output_index].desc
                rect = desc.DesktopCoordinates
                rect_key = (int(rect.left), int(rect.top), int(rect.right - rect.left), int(rect.bottom - rect.top))
                return 0 if rect_key == preferred_rect else 1
            except Exception:
                return 1
        outputs.sort(key=output_priority)

    captured = {}
    output_timings = []
    output_errors = []

    def publish_progress():
        if not callable(progress_callback):
            return
        frames_now = [captured[key] for key in expected if key in captured]
        missing_now = [rect for rect in expected if rect not in captured]
        try:
            progress_callback((frames_now, list(output_timings), list(output_errors), missing_now))
        except Exception:
            pass

    for device_index, output_index in outputs:
        camera = None
        key = None
        output_started = time.perf_counter()
        try:
            camera = dxcam_module.create(
                device_idx=int(device_index),
                output_idx=int(output_index),
                output_color="BGRA",
                max_buffer_len=1,
                backend="dxgi",
                processor_backend="numpy",
            )
            output = getattr(camera, "_output", None)
            desc = getattr(output, "desc", None)
            desktop_rect = getattr(desc, "DesktopCoordinates", None)
            if desktop_rect is None:
                raise RuntimeError(
                    f"DXcam output {device_index}:{output_index} did not expose DesktopCoordinates"
                )
            left = int(desktop_rect.left)
            top = int(desktop_rect.top)
            right = int(desktop_rect.right)
            bottom = int(desktop_rect.bottom)
            width, height = right - left, bottom - top
            if width < 1 or height < 1:
                raise RuntimeError(f"DXcam output {device_index}:{output_index} has invalid geometry")
            key = (left, top, width, height)
            if key not in expected:
                continue

            captured_at = 0.0
            frame = None
            # AcquireNextFrame(0) is non-blocking. A few short retries let a
            # running game publish the next frame without parking the hotkey
            # thread; static monitors are filled later by the MSS fallback.
            for attempt in range(4):
                frame = camera.grab(copy=True, new_frame_only=True)
                if frame is not None:
                    captured_at = time.perf_counter()
                    break
                if attempt < 3:
                    time.sleep(0.025)
            if frame is None:
                raise TimeoutError(
                    f"DXGI output {device_index}:{output_index} produced no new frame after 4 one-shot attempts"
                )
            frame = np.array(frame, dtype=np.uint8, copy=True, order="C")
            if frame.ndim != 3 or frame.shape[2] != 4 or frame.shape[0] < 1 or frame.shape[1] < 1:
                raise RuntimeError(
                    f"DXcam output {device_index}:{output_index} returned invalid BGRA shape {frame.shape!r}"
                )
            if native_capture_frame_is_blank(frame):
                raise RuntimeError(
                    f"DXGI returned an almost entirely black frame for {key}; fullscreen capture may be restricted"
                )
            frame[:, :, 3] = 255
            template = expected[key]
            output_desc_name = str(getattr(desc, "DeviceName", "") or f"DXGI-{device_index}-{output_index}")
            output_timings.append((device_index, output_index, (captured_at - output_started) * 1000.0))
            captured[key] = {
                **template,
                "dxgi_device_name": output_desc_name,
                "device_name": template.get("device_name") or output_desc_name,
                "frame": frame,
                "pixel_width": int(frame.shape[1]),
                "pixel_height": int(frame.shape[0]),
                "frame_timestamp": captured_at,
                "frame_age_ms": 0.0,
                "capture_backend": "DXcam 0.3.0 · one-shot DXGI Desktop Duplication",
            }
            # Publish the copied, caller-owned image before camera.release().
            # Some drivers can stall during release; the timeout wrapper can
            # still preserve this good game frame and fill other screens with MSS.
            publish_progress()
        except Exception as exc:
            output_errors.append(
                f"DXGI output {device_index}:{output_index} geometry={key}: {type(exc).__name__}: {exc}"
            )
            publish_progress()
        finally:
            if camera is not None:
                try:
                    camera.release()
                except Exception as exc:
                    output_errors.append(
                        f"DXGI output {device_index}:{output_index} release: {type(exc).__name__}: {exc}"
                    )

    frames = [captured[key] for key in expected if key in captured]
    missing = [rect for rect in expected if rect not in captured]
    publish_progress()
    return frames, output_timings, output_errors, missing


def native_dxcam_capture_monitor_frames_with_timeout(
    monitor_specs, timeout_seconds=1.5, dxcam_module=None, preferred_rect=None, quarantined_rects=None
):
    """Run one-shot DXGI capture with a hard caller-side timeout and partial frames."""
    outcome = {}
    progress_lock = threading.Lock()
    finished = threading.Event()

    def progress_callback(snapshot):
        with progress_lock:
            outcome["partial_result"] = snapshot

    def run_capture():
        try:
            outcome["result"] = native_dxcam_capture_monitor_frames(
                monitor_specs,
                dxcam_module=dxcam_module,
                preferred_rect=preferred_rect,
                progress_callback=progress_callback,
                quarantined_rects=quarantined_rects,
            )
        except BaseException as exc:
            outcome["error"] = exc
        finally:
            finished.set()

    worker = threading.Thread(
        target=run_capture,
        name="KanjiLensDXGIOneShot",
        daemon=True,
    )
    started = time.perf_counter()
    worker.start()
    if not finished.wait(max(0.1, float(timeout_seconds))):
        elapsed = (time.perf_counter() - started) * 1000.0
        with progress_lock:
            partial_result = outcome.get("partial_result")
        timeout_exc = TimeoutError(
            f"DXGI one-shot capture exceeded {float(timeout_seconds):.2f}s "
            f"(elapsed={elapsed:.1f}ms); the driver may be blocked in a D3D staging/release operation"
        )
        timeout_exc.partial_result = partial_result
        raise timeout_exc
    if "error" in outcome:
        error = outcome["error"]
        raise RuntimeError(f"DXGI one-shot capture failed: {type(error).__name__}: {error}") from error
    return outcome["result"]


def native_selector_compose_virtual_desktop_roi(frames, selection_global, minimum=8):
    """Compose a single RGB PIL image from the portions of every monitor frame.

    Selection coordinates are global Windows desktop coordinates. Monitor
    source pixels are mapped independently, so a drag crossing display bounds
    produces one continuous result, including displays positioned at negative X.
    Uncovered gaps in an unusual virtual-desktop layout remain black.
    """
    import numpy as np
    if not selection_global:
        raise ValueError("No virtual-desktop selection was supplied")
    left, top, right, bottom = (int(v) for v in selection_global)
    left, right = sorted((left, right))
    top, bottom = sorted((top, bottom))
    out_w, out_h = right - left, bottom - top
    if out_w < int(minimum) or out_h < int(minimum):
        raise ValueError(f"Selection is too small: {out_w}x{out_h} desktop pixels")
    canvas = np.zeros((out_h, out_w, 3), dtype=np.uint8)
    covered = np.zeros((out_h, out_w), dtype=np.bool_)
    parts = []
    for item in frames:
        spec_x, spec_y = int(item["x"]), int(item["y"])
        spec_w, spec_h = int(item["width"]), int(item["height"])
        ix1, iy1 = max(left, spec_x), max(top, spec_y)
        ix2, iy2 = min(right, spec_x + spec_w), min(bottom, spec_y + spec_h)
        if ix2 <= ix1 or iy2 <= iy1:
            continue
        frame = np.asarray(item["frame"], dtype=np.uint8)
        if frame.ndim != 3 or frame.shape[2] != 4:
            raise ValueError(f"Invalid BGRA frame for {item.get('device_name', 'monitor')}")
        src_h, src_w = frame.shape[:2]
        sx1 = max(0, min(src_w, int(np.floor((ix1 - spec_x) * src_w / max(1, spec_w)))))
        sy1 = max(0, min(src_h, int(np.floor((iy1 - spec_y) * src_h / max(1, spec_h)))))
        sx2 = max(0, min(src_w, int(np.ceil((ix2 - spec_x) * src_w / max(1, spec_w)))))
        sy2 = max(0, min(src_h, int(np.ceil((iy2 - spec_y) * src_h / max(1, spec_h)))))
        roi_bgra = frame[sy1:sy2, sx1:sx2]
        if roi_bgra.size == 0:
            continue
        rgb = np.ascontiguousarray(roi_bgra[:, :, :3][:, :, ::-1])
        target_x1, target_y1 = ix1 - left, iy1 - top
        target_x2, target_y2 = ix2 - left, iy2 - top
        target_w, target_h = target_x2 - target_x1, target_y2 - target_y1
        if rgb.shape[1] != target_w or rgb.shape[0] != target_h:
            from PIL import Image as PILImage
            rgb = np.asarray(PILImage.fromarray(rgb, mode="RGB").resize(
                (target_w, target_h), PILImage.Resampling.LANCZOS
            ), dtype=np.uint8)
        canvas[target_y1:target_y2, target_x1:target_x2] = rgb
        covered[target_y1:target_y2, target_x1:target_x2] = True
        parts.append({
            "device_name": str(item.get("device_name", "")),
            "desktop_rect": (spec_x, spec_y, spec_w, spec_h),
            "pixel_rect": (sx1, sy1, sx2, sy2),
            "pixel_size": (src_w, src_h),
            "desktop_intersection": (ix1, iy1, ix2, iy2),
        })
    if not parts:
        raise RuntimeError("The selected rectangle did not intersect any captured monitor")
    from PIL import Image as PILImage
    return PILImage.fromarray(canvas, mode="RGB").copy(), parts, (left, top, right, bottom)



class NativeGlobalHotkeys:
    """Global hotkeys plus a non-activating, app-owned Win32 region selector.

    The selector and overlay windows are precreated on the native hotkey thread.
    On a hotkey, a worker first takes a one-shot DXGI Desktop Duplication frame
    from each attached output (MSS/GDI is the fallback). Only after a valid,
    application-owned frozen image exists are the topmost no-activate selector
    windows displayed. This keeps the game in the foreground and avoids drawing
    a blank/black layer over exclusive-fullscreen content. DXGI capture itself
    is isolated behind a bounded timeout; a blocked driver worker is quarantined
    and cannot block Qt or the hotkey message loop.
    """
    WM_HOTKEY = 0x0312
    WM_QUIT = 0x0012
    WM_APP_CAPTURE = 0x8001
    WM_APP_CACHE_READY = 0x8002
    WM_APP_FRAMES_READY = 0x8003
    WM_APP_PENDING_SHOW = 0x8004
    # The "capturing…" overlay is only shown when a screenshot is still not
    # ready after this delay. Normally the frozen frame is ready first and the
    # screen never flashes a dark placeholder.
    PENDING_SHOW_DELAY = 0.25
    PENDING_ALPHA = 84
    SLOW_CAPTURE_WARN_MS = 800.0
    MOD_NOREPEAT = 0x4000
    VK_ESCAPE = 0x1B
    # Standard Win32 cursor resource IDs (IDC_ARROW / IDC_CROSS).
    IDC_ARROW = 32512
    VK_CROSS = 32515
    WM_PAINT = 0x000F
    WM_ERASEBKGND = 0x0014
    WM_SETCURSOR = 0x0020
    WM_MOUSEACTIVATE = 0x0021
    WM_KEYDOWN = 0x0100
    WM_SYSKEYDOWN = 0x0104
    WM_MOUSEMOVE = 0x0200
    WM_LBUTTONDOWN = 0x0201
    WM_LBUTTONUP = 0x0202
    WM_RBUTTONDOWN = 0x0204
    WM_CAPTURECHANGED = 0x0215
    WM_CLOSE = 0x0010
    WS_POPUP = 0x80000000
    WS_EX_TOPMOST = 0x00000008
    WS_EX_TOOLWINDOW = 0x00000080
    WS_EX_LAYERED = 0x00080000
    WS_EX_NOACTIVATE = 0x08000000
    MA_NOACTIVATE = 3
    LWA_ALPHA = 0x00000002
    RGN_OR = 2
    SELECTION_BORDER = 2
    WDA_EXCLUDEFROMCAPTURE = 0x00000011
    WCA_EXCLUDED_FROM_DDA = 24
    HOTKEY_ESCAPE_ID = 0x4B4C
    SW_HIDE = 0
    SW_SHOW = 5
    SW_SHOWNOACTIVATE = 4
    HWND_TOPMOST_VALUE = -1
    SWP_SHOWWINDOW = 0x0040
    SWP_NOOWNERZORDER = 0x0200
    SWP_NOACTIVATE = 0x0010
    PS_SOLID = 0
    HOLLOW_BRUSH = 5
    COLOR_PANEL = (17, 31, 49)
    COLOR_ACCENT = (85, 214, 190)
    COLOR_TEXT = (234, 242, 251)
    COLOR_RED = (240, 139, 139)

    def __init__(self, bridge, combos=None):
        self.bridge = bridge
        self._thread = None
        self._thread_id = 0
        self._ready = threading.Event()
        self._registered = False
        self.registered_ids = set()
        self.failed_actions = set()
        self._stopping = threading.Event()
        self._listener_stopping = threading.Event()
        self.error = ""
        self._capture_gate = None  # retained for compatibility; never called on the hotkey thread
        self._snip_state_lock = threading.Lock()
        self._snip_active = False
        self._snip_generation = 0
        self._pending_captures = {}
        self._listener_ident = 0
        self._frame_result_lock = threading.Lock()
        self._frame_results = {}
        self._frame_workers = set()
        self._dxgi_quarantine_lock = threading.Lock()
        self._dxgi_quarantined_rects = set()
        self._dxgi_capture_timeout_seconds = 1.5
        self._pending_selection_commit = None
        self._selector_visible = False
        self._has_capture_affinity_api = False
        self._has_dda_exclusion_api = False
        self._escape_hotkey_registered = False
        self._action_modifiers = {}
        self._mss_capture = None
        self._mss_virtual = None
        self._mss_monitor_specs = []
        self._mss_capture_ready = False
        self._user32 = None
        self._gdi32 = None
        self._kernel32 = None
        self._selector_cursor_handle = None
        self._normal_cursor_handle = None
        self._window_class_name = f"KanjiLensFusionNativeCapture_{os.getpid()}_{id(self):x}"
        self._window_class_registered = False
        self._wndproc_callback = None
        self._overlay_contexts = []
        self._overlay_by_hwnd = {}
        self._overlay_signature = None
        self._active_selection = None
        self._selection_global = None
        self._active_generation = 0
        self._active_requested_at = 0.0
        self._overlay_first_paint_at = None
        combos = dict(combos or HOTKEY_DEFAULTS)
        self.HOTKEYS = {}
        self.pynput_combos = {}
        self._bad_combos = {}
        for hotkey_id, (action, combo) in enumerate(combos.items(), start=1):
            try:
                modifiers, virtual_key, pynput_combo = parse_hotkey_combo(combo)
            except ValueError as exc:
                self._bad_combos[action] = str(exc)
                continue
            self._action_modifiers[action] = modifiers
            self.HOTKEYS[hotkey_id] = (action, modifiers | self.MOD_NOREPEAT, virtual_key)
            self.pynput_combos[action] = pynput_combo

    @property
    def snip_active(self):
        with self._snip_state_lock:
            return bool(self._snip_active)

    def set_capture_gate(self, callback):
        self._capture_gate = callback

    def start(self, timeout=2.0):
        if os.name != "nt":
            self.error = "Native Windows hotkeys are only available on Windows."
            return False
        self._thread = threading.Thread(target=self._run, name="KanjiLensNativeHotkeys", daemon=True)
        self._thread.start()
        if not self._ready.wait(max(0.2, float(timeout))):
            self.error = "Timed out while registering native Windows hotkeys."
            self._listener_stopping.set()
            self._post_listener_quit()
            if self._thread and self._thread.is_alive():
                self._thread.join(timeout=1.0)
            return False
        return bool(self._registered)

    def start_capture_cache(self):
        """Initialize the on-demand MSS backend on the native hotkey thread.

        Kept under its historical method name so existing setup call sites
        stay compatible; no camera or continuous capture thread is made.
        """
        if os.name != "nt":
            return False
        if self._mss_capture_ready:
            return True
        posted = self._post_native_message(self.WM_APP_CACHE_READY, 0, 0)
        if posted:
            kb._klog.info("MSS fallback virtual-desktop capture initialization queued")
        return posted

    def _ensure_mss_backend(self):
        """Create/reuse one MSS session owned exclusively by the native thread."""
        if self._mss_capture is None:
            import mss
            self._mss_capture = mss.mss()
        monitors = [dict(item) for item in self._mss_capture.monitors]
        if len(monitors) < 2:
            raise RuntimeError("MSS did not report any attached desktop monitors")
        virtual = monitors[0]
        vx, vy = int(virtual["left"]), int(virtual["top"])
        vw, vh = int(virtual["width"]), int(virtual["height"])
        if vw < 1 or vh < 1:
            raise RuntimeError(f"MSS returned invalid virtual desktop geometry: {virtual}")
        specs = []
        for index, item in enumerate(monitors[1:], start=1):
            x, y = int(item["left"]), int(item["top"])
            width, height = int(item["width"]), int(item["height"])
            if width < 1 or height < 1:
                continue
            specs.append({
                "device_index": 0,
                "output_index": index - 1,
                "device_name": f"MSS-Monitor-{index}",
                "name": f"MSS-Monitor-{index}",
                "x": x, "y": y, "width": width, "height": height,
                "pixel_width": width, "pixel_height": height,
                "rotation": 0, "mss_index": index,
            })
        if not specs:
            raise RuntimeError("MSS reported no usable physical monitor rectangles")
        self._mss_virtual = {"left": vx, "top": vy, "width": vw, "height": vh}
        self._mss_monitor_specs = specs
        self._mss_capture_ready = True
        return specs

    def _close_mss_session(self):
        """Release the short-lived MSS/GDI capture session on its owner thread."""
        capture, self._mss_capture = self._mss_capture, None
        self._mss_capture_ready = False
        if capture is not None:
            try:
                capture.close()
            except Exception:
                kb._klog.debug("Native-thread MSS session close failed", exc_info=True)

    def _capture_virtual_desktop_frames(self):
        """Grab one fresh full virtual-desktop frame and split it per monitor.

        The MSS session is deliberately short-lived: create -> enumerate current
        monitors -> grab the virtual desktop once -> detach per-monitor buffers
        -> close. No capture device or background thread remains parked between
        shortcuts, so a blocked DXGI staging map cannot leave a stale frame cache.
        """
        import numpy as np
        try:
            specs = self._ensure_mss_backend()
            virtual = dict(self._mss_virtual)
            started = time.perf_counter()
            shot = self._mss_capture.grab(virtual)
            grabbed = time.perf_counter()
            shot_width, shot_height = int(shot.width), int(shot.height)
            if (shot_width, shot_height) != (int(virtual["width"]), int(virtual["height"])):
                raise RuntimeError(
                    f"MSS virtual grab size {shot_width}x{shot_height} does not match desktop "
                    f"{virtual['width']}x{virtual['height']}"
                )
            raw = getattr(shot, "raw", None)
            if raw is None:
                raw = shot.bgra
            desktop = np.frombuffer(raw, dtype=np.uint8).reshape(shot_height, shot_width, 4)
            captured_at = time.perf_counter()
            frames = native_mss_split_virtual_desktop_frame(desktop, virtual, specs, captured_at)
            kb._klog.info(
                "MSS fallback virtual-desktop snapshot captured · monitors=%d desktop=%sx%s "
                "grab_ms=%.1f split_ms=%.1f total_ms=%.1f coordinates=(%d,%d)",
                len(frames), shot_width, shot_height, (grabbed - started) * 1000.0,
                (time.perf_counter() - grabbed) * 1000.0,
                (time.perf_counter() - started) * 1000.0,
                int(virtual["left"]), int(virtual["top"]),
            )
            return frames
        finally:
            self._close_mss_session()

    def _post_native_message(self, message, wparam=0, lparam=0):
        if not self._thread_id or not self._thread or not self._thread.is_alive():
            return False
        try:
            from ctypes import wintypes
            user32 = ctypes.WinDLL("user32", use_last_error=True)
            user32.PostThreadMessageW.argtypes = [wintypes.DWORD, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
            user32.PostThreadMessageW.restype = wintypes.BOOL
            return bool(user32.PostThreadMessageW(self._thread_id, int(message), int(wparam), int(lparam)))
        except Exception:
            return False

    def _ensure_overlay_api(self):
        if self._window_class_registered:
            return
        from ctypes import wintypes
        self._user32 = ctypes.WinDLL("user32", use_last_error=True)
        self._gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
        self._kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

        class WNDCLASSW(ctypes.Structure):
            _fields_ = [
                ("style", wintypes.UINT),
                ("lpfnWndProc", ctypes.c_void_p),
                ("cbClsExtra", ctypes.c_int),
                ("cbWndExtra", ctypes.c_int),
                ("hInstance", ctypes.c_void_p),
                ("hIcon", ctypes.c_void_p),
                ("hCursor", ctypes.c_void_p),
                ("hbrBackground", ctypes.c_void_p),
                ("lpszMenuName", wintypes.LPCWSTR),
                ("lpszClassName", wintypes.LPCWSTR),
            ]

        class PAINTSTRUCT(ctypes.Structure):
            _fields_ = [
                ("hdc", ctypes.c_void_p), ("fErase", wintypes.BOOL),
                ("rcPaint", wintypes.RECT), ("fRestore", wintypes.BOOL),
                ("fIncUpdate", wintypes.BOOL), ("rgbReserved", wintypes.BYTE * 32),
            ]

        class WINDOWCOMPOSITIONATTRIBDATA(ctypes.Structure):
            _fields_ = [
                ("Attribute", ctypes.c_int),
                ("Data", ctypes.c_void_p),
                ("SizeOfData", ctypes.c_size_t),
            ]

        class BITMAPINFOHEADER(ctypes.Structure):
            _fields_ = [
                ("biSize", wintypes.DWORD), ("biWidth", ctypes.c_long),
                ("biHeight", ctypes.c_long), ("biPlanes", wintypes.WORD),
                ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
                ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", ctypes.c_long),
                ("biYPelsPerMeter", ctypes.c_long), ("biClrUsed", wintypes.DWORD),
                ("biClrImportant", wintypes.DWORD),
            ]

        class RGBQUAD(ctypes.Structure):
            _fields_ = [("rgbBlue", wintypes.BYTE), ("rgbGreen", wintypes.BYTE),
                        ("rgbRed", wintypes.BYTE), ("rgbReserved", wintypes.BYTE)]

        class BITMAPINFO(ctypes.Structure):
            _fields_ = [("bmiHeader", BITMAPINFOHEADER), ("bmiColors", RGBQUAD * 1)]

        self._PAINTSTRUCT = PAINTSTRUCT
        self._BITMAPINFO = BITMAPINFO
        self._BITMAPINFOHEADER = BITMAPINFOHEADER
        self._WINDOWCOMPOSITIONATTRIBDATA = WINDOWCOMPOSITIONATTRIBDATA
        self._WNDCLASSW = WNDCLASSW
        self._WNDPROC = ctypes.WINFUNCTYPE(
            ctypes.c_ssize_t, wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM
        )

        u32, g32, k32 = self._user32, self._gdi32, self._kernel32
        u32.DefWindowProcW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        u32.DefWindowProcW.restype = ctypes.c_ssize_t
        u32.RegisterClassW.argtypes = [ctypes.POINTER(WNDCLASSW)]
        u32.RegisterClassW.restype = wintypes.ATOM
        u32.CreateWindowExW.argtypes = [
            wintypes.DWORD, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            wintypes.HWND, wintypes.HMENU, ctypes.c_void_p, ctypes.c_void_p,
        ]
        u32.CreateWindowExW.restype = wintypes.HWND
        u32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
        u32.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                     ctypes.c_int, ctypes.c_int, wintypes.UINT]
        u32.SetLayeredWindowAttributes.argtypes = [wintypes.HWND, wintypes.COLORREF, wintypes.BYTE, wintypes.DWORD]
        u32.SetLayeredWindowAttributes.restype = wintypes.BOOL
        try:
            u32.SetWindowDisplayAffinity.argtypes = [wintypes.HWND, wintypes.DWORD]
            u32.SetWindowDisplayAffinity.restype = wintypes.BOOL
            self._has_capture_affinity_api = True
        except AttributeError:
            self._has_capture_affinity_api = False
            kb._klog.warning("Windows capture-affinity API is unavailable; capture will complete before selector display")
        try:
            u32.SetWindowCompositionAttribute.argtypes = [
                wintypes.HWND, ctypes.POINTER(WINDOWCOMPOSITIONATTRIBDATA)
            ]
            u32.SetWindowCompositionAttribute.restype = wintypes.BOOL
            self._has_dda_exclusion_api = True
        except AttributeError:
            self._has_dda_exclusion_api = False
            kb._klog.warning("DDA-specific selector exclusion is unavailable; screenshot-first hidden-window path remains enabled")
        u32.RegisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int, wintypes.UINT, wintypes.UINT]
        u32.RegisterHotKey.restype = wintypes.BOOL
        u32.UnregisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int]
        u32.UnregisterHotKey.restype = wintypes.BOOL
        u32.GetForegroundWindow.argtypes = []
        u32.GetForegroundWindow.restype = wintypes.HWND
        u32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
        u32.GetWindowThreadProcessId.restype = wintypes.DWORD
        u32.GetWindowRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
        u32.GetWindowRect.restype = wintypes.BOOL
        u32.SetWindowRgn.argtypes = [wintypes.HWND, ctypes.c_void_p, wintypes.BOOL]
        u32.SetWindowRgn.restype = ctypes.c_int
        u32.InvalidateRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT), wintypes.BOOL]
        u32.UpdateWindow.argtypes = [wintypes.HWND]
        u32.SetCapture.argtypes = [wintypes.HWND]
        u32.SetCapture.restype = wintypes.HWND
        u32.ReleaseCapture.restype = wintypes.BOOL
        u32.SetFocus.argtypes = [wintypes.HWND]
        u32.SetForegroundWindow.argtypes = [wintypes.HWND]
        u32.SetCursor.argtypes = [ctypes.c_void_p]
        u32.SetCursor.restype = ctypes.c_void_p
        u32.BeginPaint.argtypes = [wintypes.HWND, ctypes.POINTER(PAINTSTRUCT)]
        u32.BeginPaint.restype = wintypes.HDC
        u32.EndPaint.argtypes = [wintypes.HWND, ctypes.POINTER(PAINTSTRUCT)]
        u32.LoadCursorW.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        u32.LoadCursorW.restype = ctypes.c_void_p
        # Cache valid system cursor handles. Do not call SetCursor(NULL): a
        # null cursor handle makes the pointer disappear. If the crosshair
        # resource cannot be loaded, use the standard arrow instead.
        self._normal_cursor_handle = u32.LoadCursorW(None, ctypes.c_void_p(self.IDC_ARROW))
        cross_cursor = u32.LoadCursorW(None, ctypes.c_void_p(self.VK_CROSS))
        self._selector_cursor_handle = cross_cursor or self._normal_cursor_handle
        if not self._selector_cursor_handle:
            raise OSError(ctypes.get_last_error(), "Windows could not load a usable selector cursor")
        if not cross_cursor:
            kb._klog.warning("System crosshair cursor unavailable; native selector will use the standard arrow")
        if not self._normal_cursor_handle:
            self._normal_cursor_handle = self._selector_cursor_handle
        u32.DestroyWindow.argtypes = [wintypes.HWND]
        u32.UnregisterClassW.argtypes = [wintypes.LPCWSTR, ctypes.c_void_p]
        u32.UnregisterClassW.restype = wintypes.BOOL
        u32.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
        g32.CreatePen.argtypes = [ctypes.c_int, ctypes.c_int, wintypes.COLORREF]
        g32.CreatePen.restype = ctypes.c_void_p
        g32.SelectObject.argtypes = [wintypes.HDC, ctypes.c_void_p]
        g32.SelectObject.restype = ctypes.c_void_p
        g32.GetStockObject.argtypes = [ctypes.c_int]
        g32.GetStockObject.restype = ctypes.c_void_p
        g32.Rectangle.argtypes = [wintypes.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int]
        g32.CreateSolidBrush.argtypes = [wintypes.COLORREF]
        g32.CreateSolidBrush.restype = ctypes.c_void_p
        u32.FillRect.argtypes = [wintypes.HDC, ctypes.POINTER(wintypes.RECT), ctypes.c_void_p]
        u32.FillRect.restype = ctypes.c_int
        g32.SetBkMode.argtypes = [wintypes.HDC, ctypes.c_int]
        g32.SetTextColor.argtypes = [wintypes.HDC, wintypes.COLORREF]
        g32.TextOutW.argtypes = [wintypes.HDC, ctypes.c_int, ctypes.c_int, wintypes.LPCWSTR, ctypes.c_int]
        g32.DeleteObject.argtypes = [ctypes.c_void_p]
        g32.StretchDIBits.argtypes = [
            wintypes.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
            ctypes.POINTER(BITMAPINFO), wintypes.UINT, wintypes.DWORD,
        ]
        g32.StretchDIBits.restype = ctypes.c_int
        g32.CreateRectRgn.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int]
        g32.CreateRectRgn.restype = ctypes.c_void_p
        g32.CombineRgn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int]
        g32.CombineRgn.restype = ctypes.c_int
        k32.GetModuleHandleW.argtypes = [wintypes.LPCWSTR]
        k32.GetModuleHandleW.restype = ctypes.c_void_p

        self._wndproc_callback = self._WNDPROC(self._window_proc)
        wc = WNDCLASSW()
        wc.style = 0x0002 | 0x0001  # CS_HREDRAW | CS_VREDRAW
        wc.lpfnWndProc = ctypes.cast(self._wndproc_callback, ctypes.c_void_p).value
        wc.hInstance = k32.GetModuleHandleW(None)
        wc.hCursor = self._selector_cursor_handle
        wc.lpszClassName = self._window_class_name
        ctypes.set_last_error(0)
        atom = u32.RegisterClassW(ctypes.byref(wc))
        error = ctypes.get_last_error()
        if not atom:
            raise OSError(error, "Could not register the KanjiLens native capture window class")
        self._window_class_registered = True

    @staticmethod
    def _signed_word(value):
        value = int(value) & 0xFFFF
        return value - 0x10000 if value & 0x8000 else value

    @classmethod
    def _lparam_point(cls, lparam):
        return cls._signed_word(lparam), cls._signed_word(int(lparam) >> 16)

    @staticmethod
    def _colorref(rgb):
        red, green, blue = rgb
        return int(red) | (int(green) << 8) | (int(blue) << 16)

    def _set_selector_cursor(self):
        """Reassert the cached crosshair while selecting on the frozen overlay."""
        user32 = self._user32
        cursor = self._selector_cursor_handle or self._normal_cursor_handle
        if user32 is None or not cursor:
            return False
        try:
            user32.SetCursor(cursor)
            return True
        except Exception:
            kb._klog.debug("Could not reassert native selector cursor", exc_info=True)
            return False

    def _restore_normal_cursor(self):
        """Restore a valid visible cursor when the selector is dismissed."""
        user32 = self._user32
        cursor = self._normal_cursor_handle or self._selector_cursor_handle
        if user32 is None or not cursor:
            return False
        try:
            user32.SetCursor(cursor)
            return True
        except Exception:
            kb._klog.debug("Could not restore the normal cursor after selection", exc_info=True)
            return False

    def _ensure_overlay_windows(self):
        self._ensure_overlay_api()
        specs = self._ensure_mss_backend()
        signature = tuple(
            (spec["device_name"], spec["x"], spec["y"], spec["width"], spec["height"])
            for spec in specs
        )
        if self._overlay_signature == signature and self._overlay_contexts:
            return
        self._destroy_overlay_windows()
        from ctypes import wintypes
        hinstance = self._kernel32.GetModuleHandleW(None)
        for spec in specs:
            hwnd = self._user32.CreateWindowExW(
                self.WS_EX_TOPMOST | self.WS_EX_TOOLWINDOW | self.WS_EX_LAYERED | self.WS_EX_NOACTIVATE,
                self._window_class_name,
                "KanjiLens Fusion OCR Capture",
                self.WS_POPUP,
                int(spec["x"]), int(spec["y"]), int(spec["width"]), int(spec["height"]),
                None, None, hinstance, None,
            )
            if not hwnd:
                raise OSError(ctypes.get_last_error(), f"Could not create selector for {spec['device_name']}")
            # Windows stay fully transparent until a painted frame exists.
            if not self._user32.SetLayeredWindowAttributes(hwnd, 0, 0, self.LWA_ALPHA):
                error = ctypes.get_last_error()
                self._user32.DestroyWindow(hwnd)
                self._destroy_overlay_windows()
                raise OSError(error, "Could not configure the native selector window")
            # Capture is completed while these windows are hidden. Apply both
            # display-affinity and DDA-specific exclusion as extra protection,
            # but do not depend on either API to make the fullscreen capture safe.
            ctypes.set_last_error(0)
            if self._has_capture_affinity_api:
                affinity_ok = bool(self._user32.SetWindowDisplayAffinity(
                    hwnd, self.WDA_EXCLUDEFROMCAPTURE
                ))
                affinity_error = 0 if affinity_ok else ctypes.get_last_error()
            else:
                affinity_ok = False
                affinity_error = 120
            dda_flag = wintypes.BOOL(True)
            composition_data = self._WINDOWCOMPOSITIONATTRIBDATA()
            composition_data.Attribute = self.WCA_EXCLUDED_FROM_DDA
            composition_data.Data = ctypes.cast(ctypes.byref(dda_flag), ctypes.c_void_p)
            composition_data.SizeOfData = ctypes.sizeof(dda_flag)
            if self._has_dda_exclusion_api:
                ctypes.set_last_error(0)
                dda_excluded = bool(self._user32.SetWindowCompositionAttribute(
                    hwnd, ctypes.byref(composition_data)
                ))
                dda_error = 0 if dda_excluded else ctypes.get_last_error()
            else:
                dda_excluded = False
                dda_error = 120
            capture_excluded = bool(affinity_ok and dda_excluded)
            context = {
                "hwnd": hwnd,
                "spec": spec,
                "frame": None,
                "dimmed_frame": None,
                "pixel_width": int(spec.get("pixel_width", spec["width"])),
                "pixel_height": int(spec.get("pixel_height", spec["height"])),
                "selection": None,
                "selection_note": "",
                "first_paint_logged": False,
                "shown_at": 0.0,
                "frame_age_ms": -1.0,
                "capture_excluded": capture_excluded,
                "capture_affinity_error": affinity_error,
                "dda_excluded": dda_excluded,
                "dda_exclusion_error": dda_error,
                "snapshot_ready": False,
            }
            self._overlay_contexts.append(context)
            self._overlay_by_hwnd[int(hwnd)] = context
        self._overlay_signature = signature
        kb._klog.info("Native Win32 frozen-frame selector windows precreated · monitors=%d geometry=%s",
                      len(self._overlay_contexts), signature)

    def _register_escape_cancel_hotkey(self):
        """Capture Escape only while the native selector is visible."""
        if self._escape_hotkey_registered or self._user32 is None:
            return self._escape_hotkey_registered
        try:
            ctypes.set_last_error(0)
            ok = bool(self._user32.RegisterHotKey(
                None, self.HOTKEY_ESCAPE_ID, self.MOD_NOREPEAT, self.VK_ESCAPE
            ))
            if not ok:
                self._log_async(
                    "warning",
                    "Could not register temporary Escape cancellation hotkey · winerror=%d",
                    ctypes.get_last_error(),
                )
                return False
            self._escape_hotkey_registered = True
            return True
        except Exception:
            self._log_async("warning", "Could not register temporary Escape cancellation hotkey")
            return False

    def _unregister_escape_cancel_hotkey(self):
        if not self._escape_hotkey_registered or self._user32 is None:
            return
        try:
            self._user32.UnregisterHotKey(None, self.HOTKEY_ESCAPE_ID)
        except Exception:
            self._log_async("debug", "Could not unregister temporary Escape cancellation hotkey")
        finally:
            self._escape_hotkey_registered = False

    def _destroy_overlay_windows(self):
        contexts, self._overlay_contexts = self._overlay_contexts, []
        self._overlay_by_hwnd = {}
        self._overlay_signature = None
        for context in contexts:
            hwnd = context.get("hwnd")
            if hwnd:
                try:
                    self._user32.ShowWindow(hwnd, self.SW_HIDE)
                    self._user32.DestroyWindow(hwnd)
                except Exception:
                    pass

    def _unregister_overlay_class(self):
        # Keep the ctypes WNDPROC callback alive until Windows no longer holds
        # its address in the registered class. This matters when the user edits
        # hotkeys and the native listener is replaced during the same process.
        if not self._window_class_registered or self._user32 is None:
            return
        try:
            instance = self._kernel32.GetModuleHandleW(None)
            if not self._user32.UnregisterClassW(self._window_class_name, instance):
                error = ctypes.get_last_error()
                kb._klog.warning("Could not unregister native selector window class · winerror=%s", error)
        except Exception:
            kb._klog.warning("Could not unregister native selector window class", exc_info=True)
        finally:
            self._window_class_registered = False
            self._wndproc_callback = None

    def _cache_ready_on_hotkey_thread(self):
        try:
            self._ensure_overlay_windows()
            kb._klog.info(
                "Native Win32 selector prewarmed · monitors=%d capture_excluded=%s affinity_errors=%s",
                len(self._overlay_contexts),
                all(bool(item.get("capture_excluded")) for item in self._overlay_contexts),
                [int(item.get("capture_affinity_error", 0)) for item in self._overlay_contexts],
            )
        except Exception as exc:
            kb._klog.warning("Could not precreate native MSS selector; first capture will use compatibility path: %s",
                             exc, exc_info=True)
        finally:
            self._close_mss_session()

    def _log_async(self, level, message, *args):
        """Write telemetry away from the Win32 selector thread's input queue."""
        try:
            method = getattr(kb._klog, str(level), kb._klog.info)
            worker = threading.Thread(
                target=method, args=(message, *args),
                name="KanjiLensCaptureLog", daemon=True,
            )
            worker.start()
        except Exception:
            pass

    def _reveal_overlays(self, contexts, final_alpha):
        """Show the selector windows without ever exposing an unpainted surface.

        Order matters: fully transparent -> show -> synchronous paint -> final
        opacity. Raising opacity before the first paint is what used to flash a
        black screen on slower or busier machines."""
        for context in contexts:
            spec = context["spec"]
            hwnd = context["hwnd"]
            if not self._user32.SetLayeredWindowAttributes(hwnd, 0, 0, self.LWA_ALPHA):
                raise OSError(ctypes.get_last_error(), "Could not make the selector window transparent before showing it")
            if not self._user32.SetWindowPos(
                hwnd, ctypes.c_void_p(self.HWND_TOPMOST_VALUE),
                int(spec["x"]), int(spec["y"]), int(spec["width"]), int(spec["height"]),
                self.SWP_NOOWNERZORDER | self.SWP_NOACTIVATE | self.SWP_SHOWWINDOW,
            ):
                raise OSError(ctypes.get_last_error(), "Could not position the selector window")
            context["shown_at"] = time.perf_counter()
            context["first_paint_logged"] = False
            context["first_paint_at"] = 0.0
        for context in contexts:
            self._user32.InvalidateRect(context["hwnd"], None, False)
            self._user32.UpdateWindow(context["hwnd"])
        for context in contexts:
            if not self._user32.SetLayeredWindowAttributes(context["hwnd"], 0, int(final_alpha), self.LWA_ALPHA):
                raise OSError(ctypes.get_last_error(), "Could not set the selector window opacity")

    def _show_early_selector(self, generation):
        """Show a light "capturing" overlay (only if capture exclusion is verified)."""
        contexts = tuple(self._overlay_contexts)
        if not contexts or not all(bool(item.get("capture_excluded")) for item in contexts):
            return False
        try:
            self._reveal_overlays(contexts, self.PENDING_ALPHA)
            self._register_escape_cancel_hotkey()
            self._set_selector_cursor()
            self._selector_visible = True
            return True
        except Exception as exc:
            self._selector_visible = False
            for context in contexts:
                try:
                    self._user32.ShowWindow(context["hwnd"], self.SW_HIDE)
                    self._user32.SetLayeredWindowAttributes(context["hwnd"], 0, 0, self.LWA_ALPHA)
                    context["shown_at"] = 0.0
                except Exception:
                    pass
            self._unregister_escape_cancel_hotkey()
            self._log_async("warning", "Pending selector show failed; continuing capture-first · generation=%d · %s", generation, exc)
            return False

    def _schedule_pending_show(self, generation):
        """Arm the delayed pending overlay; the Win32 thread decides whether it is still needed."""
        def fire():
            self._post_native_message(self.WM_APP_PENDING_SHOW, int(generation), 0)
        try:
            timer = threading.Timer(float(self.PENDING_SHOW_DELAY), fire)
            timer.daemon = True
            timer.start()
        except Exception:
            self._log_async("debug", "Could not arm the pending selector timer")

    def _show_pending_selector(self, generation):
        if (int(generation) != int(self._active_generation) or not self._snip_active
                or self._selector_visible
                or any(item.get("snapshot_ready") for item in self._overlay_contexts)):
            return
        if self._show_early_selector(generation):
            self._log_async("info", "Screenshot still in progress after %.0f ms; pending selector shown · generation=%d",
                            self.PENDING_SHOW_DELAY * 1000.0, generation)

    def keep_warm(self):
        """Touch the screenshot code path (tiny grab + dim) so its code and data stay resident.

        Runs on a short-lived thread, skips while a capture is active and never raises.
        Per-tick timing is intentionally not logged (KANJILENS_OLLAMA_QUALITY_PIPELINE_V1:
        routine success was spamming the log; failures still are)."""
        if os.name != "nt" or self._stopping.is_set() or self._snip_active:
            return False
        def run():
            capture = None
            try:
                import mss
                import numpy as np
                capture = mss.mss()
                monitor = dict(capture.monitors[1]) if len(capture.monitors) > 1 else None
                if monitor is None:
                    return
                region = {"left": int(monitor["left"]), "top": int(monitor["top"]), "width": 64, "height": 64}
                shot = capture.grab(region)
                tiny = np.frombuffer(shot.raw, dtype=np.uint8).reshape(int(shot.height), int(shot.width), 4)
                native_selector_build_dimmed_frame(tiny, 0.5)
                native_capture_frame_is_blank(tiny)
            except Exception:
                kb._klog.debug("Capture keep-warm failed", exc_info=True)
            finally:
                if capture is not None:
                    try:
                        capture.close()
                    except Exception:
                        pass
        threading.Thread(target=run, name="KanjiLensCaptureKeepWarm", daemon=True).start()
        return True

    def request_native_snip(self, trigger_received_at=None, modifier_mask=None):
        """Reserve a capture with no synchronous logging on the hotkey thread."""
        if os.name != "nt" or self._stopping.is_set() or self._listener_stopping.is_set():
            return False
        requested_at = float(trigger_received_at or time.perf_counter())
        reserve_started = time.perf_counter()
        with self._snip_state_lock:
            if self._snip_active:
                self._log_async("debug", "Ignoring duplicate native capture request while a selection is active")
                return True
            self._snip_active = True
            self._snip_generation += 1
            generation = self._snip_generation
            self._pending_captures[generation] = requested_at
        try:
            self.bridge.capture_started.emit(generation, requested_at)
        except Exception:
            pass
        inline = bool(self._listener_ident and threading.get_ident() == self._listener_ident)
        reserve_ms = (time.perf_counter() - reserve_started) * 1000.0
        if inline:
            self._dispatch_capture_request(generation)
            self._log_async(
                "debug",
                "Native capture request dispatched · generation=%d route=inline-listener reserve_ms=%.3f hotkey_entry_ms=%.3f",
                generation, reserve_ms, max(0.0, (reserve_started-requested_at)*1000.0),
            )
            return True
        if not self._post_native_message(self.WM_APP_CAPTURE, generation, 0):
            self.finish_native_snip(generation)
            self._log_async("warning", "Could not post native selector request to its Win32 message thread")
            return False
        self._log_async(
            "debug",
            "Native capture request posted · generation=%d route=posted-to-listener reserve_ms=%.3f hotkey_entry_ms=%.3f",
            generation, reserve_ms, max(0.0, (reserve_started-requested_at)*1000.0),
        )
        return True

    def _dxgi_capture_specs(self, specs, preferred_rect, generation):
        """One bounded DXGI Desktop Duplication attempt for `specs`.

        Only used as a fallback for displays where the normal GDI screenshot came
        back black (exclusive-fullscreen games). Returns
        (frames, timings, output_errors, error_text) and never raises."""
        with self._dxgi_quarantine_lock:
            quarantined = set(self._dxgi_quarantined_rects)
        if all(native_rect_key(spec) in quarantined for spec in specs):
            return [], [], [], "DXGI outputs were quarantined earlier in this session after driver timeouts"
        try:
            frames, timings, output_errors, _missing = native_dxcam_capture_monitor_frames_with_timeout(
                specs, timeout_seconds=self._dxgi_capture_timeout_seconds,
                preferred_rect=preferred_rect, quarantined_rects=quarantined,
            )
            for detail in output_errors:
                kb._klog.warning("DXGI per-output capture detail · %s", detail)
            kb._klog.info("DXGI fallback completed · captured=%d requested=%d grab_ms=%.1f outputs=%s",
                          len(frames), len(specs), sum(item[2] for item in timings), timings)
            return frames, timings, output_errors, ""
        except TimeoutError as timeout_exc:
            partial_result = getattr(timeout_exc, "partial_result", None)
            frames, timings, output_errors = [], [], []
            if partial_result:
                frames, timings, output_errors, _missing = partial_result
            have = {native_rect_key(item) for item in frames}
            timed_out = {native_rect_key(spec) for spec in specs if native_rect_key(spec) not in have}
            with self._dxgi_quarantine_lock:
                self._dxgi_quarantined_rects.update(timed_out)
            kb._klog.error(
                "DXGI fallback timed out and was quarantined for this session · kept=%d quarantined=%s · %s",
                len(frames), sorted(timed_out), timeout_exc,
            )
            return frames, timings, output_errors, f"{type(timeout_exc).__name__}: {timeout_exc}"
        except Exception as exc:
            kb._klog.warning("DXGI fallback unavailable · generation=%d · %s", generation, exc, exc_info=True)
            return [], [], [], f"{type(exc).__name__}: {exc}"

    def _capture_frames_worker(self, generation, requested_at, preferred_rect=None):
        """Capture a frozen virtual desktop: one GDI/MSS grab first, DXGI only as a fallback.

        The GDI grab takes ~100-150 ms on this kind of machine and works for
        every desktop, browser, video player and borderless-window game. DXGI
        Desktop Duplication is tried only for a display whose GDI frame came back
        black (exclusive-fullscreen games), so a driver that stalls DXGI can no
        longer add a second to ordinary captures. Big buffers are copied as
        little as possible (the grabbed buffer becomes the frame) and every step
        is timed in the log.
        """
        worker_started = time.perf_counter()
        payload = {
            "frames": None, "error": None, "terminal_error": False,
            "grab_ms": 0.0, "split_ms": 0.0, "backend": "",
            "worker_started_at": worker_started, "captured_at": 0.0,
        }
        capture = None
        dxgi_error = ""
        step_ms = {}
        try:
            monitor_specs = [
                {
                    "device_name": str(context["spec"].get("device_name", "")),
                    "name": str(context["spec"].get("name", context["spec"].get("device_name", ""))),
                    "x": int(context["spec"]["x"]),
                    "y": int(context["spec"]["y"]),
                    "width": int(context["spec"]["width"]),
                    "height": int(context["spec"]["height"]),
                    "device_index": int(context["spec"].get("device_index", 0)),
                    "output_index": int(context["spec"].get("output_index", 0)),
                }
                for context in self._overlay_contexts
            ]
            preferred_key = tuple(int(v) for v in preferred_rect) if preferred_rect is not None else None
            import mss
            import numpy as np

            step = time.perf_counter()
            capture = mss.mss()
            monitors = [dict(item) for item in capture.monitors]
            if len(monitors) < 2:
                raise RuntimeError("MSS did not report a virtual desktop and attached monitors")
            virtual = monitors[0]
            vx, vy = int(virtual["left"]), int(virtual["top"])
            vw, vh = int(virtual["width"]), int(virtual["height"])
            if vw < 1 or vh < 1:
                raise RuntimeError(f"MSS returned invalid virtual desktop geometry: {virtual}")
            step_ms["mss_open_ms"] = (time.perf_counter() - step) * 1000.0

            step = time.perf_counter()
            shot = capture.grab(virtual)
            shot_width, shot_height = int(shot.width), int(shot.height)
            if (shot_width, shot_height) != (vw, vh):
                raise RuntimeError(f"MSS virtual grab size {shot_width}x{shot_height} does not match {vw}x{vh}")
            step_ms["grab_ms"] = (time.perf_counter() - step) * 1000.0

            step = time.perf_counter()
            raw = getattr(shot, "raw", None)
            if raw is None:
                raw = shot.bgra
            # A view of the grabbed buffer: no bytes() copy and no .copy().
            desktop = np.frombuffer(raw, dtype=np.uint8).reshape(shot_height, shot_width, 4)
            mss_frames = native_mss_split_virtual_desktop_frame(
                desktop, {"left": vx, "top": vy, "width": vw, "height": vh}, monitor_specs, time.perf_counter(),
            )
            step_ms["split_ms"] = (time.perf_counter() - step) * 1000.0

            step = time.perf_counter()
            blank_keys = {native_rect_key(item) for item in mss_frames if native_capture_frame_is_blank(item["frame"])}
            step_ms["blank_check_ms"] = (time.perf_counter() - step) * 1000.0

            dxgi_frames, dxgi_timings, dxgi_output_errors = [], [], []
            if blank_keys:
                blank_specs = [spec for spec in monitor_specs if native_rect_key(spec) in blank_keys]
                active_is_blank = preferred_key is not None and preferred_key in blank_keys
                all_blank = len(blank_specs) == len(monitor_specs)
                if active_is_blank or all_blank:
                    # The display the user is looking at came back black: typical for
                    # an exclusive-fullscreen game. Try DXGI Desktop Duplication once.
                    kb._klog.warning(
                        "GDI screenshot looks black for %d display(s) including the active one; trying DXGI · %s",
                        len(blank_specs), [spec["device_name"] for spec in blank_specs],
                    )
                    step = time.perf_counter()
                    dxgi_frames, dxgi_timings, dxgi_output_errors, dxgi_error = self._dxgi_capture_specs(
                        blank_specs, preferred_key, generation
                    )
                    step_ms["dxgi_fallback_ms"] = (time.perf_counter() - step) * 1000.0
                recovered = {native_rect_key(item) for item in dxgi_frames}
                still_blank = [spec for spec in blank_specs if native_rect_key(spec) not in recovered]
                if still_blank:
                    still_keys = {native_rect_key(spec) for spec in still_blank}
                    names = ", ".join(spec["device_name"] for spec in still_blank)
                    # A black secondary display (screen saver, dark wallpaper, idle
                    # monitor) is normal and must not fail the capture, nor cost a DXGI
                    # attempt. It is an error only when the display the user is looking
                    # at, or every display, cannot be read.
                    if (preferred_key is not None and preferred_key in still_keys) or len(still_blank) == len(monitor_specs):
                        raise RuntimeError(f"Screenshot of the active display is almost entirely black: {names}")
                    kb._klog.info("Keeping the black frame for idle/secondary display(s): %s", names)

            ordered_frames = native_selector_merge_monitor_frames(monitor_specs, dxgi_frames, mss_frames)

            step = time.perf_counter()
            for item in ordered_frames:
                try:
                    item["dimmed_frame"] = native_selector_build_dimmed_frame(item["frame"], 0.5)
                except Exception:
                    kb._klog.debug("Worker-side dimming failed; the Win32 thread will redo it", exc_info=True)
            step_ms["dim_ms"] = (time.perf_counter() - step) * 1000.0

            captured_at = time.perf_counter()
            dxgi_used = any(str(item.get("capture_backend", "")).startswith("DXcam") for item in ordered_frames)
            mss_used = any(not str(item.get("capture_backend", "")).startswith("DXcam") for item in ordered_frames)
            if dxgi_used and mss_used:
                backend = "MSS GDI snapshot + DXGI fallback for fullscreen display"
            elif dxgi_used:
                backend = "DXcam 0.3.0 · one-shot DXGI Desktop Duplication"
            else:
                backend = "MSS GDI snapshot"
            for item in ordered_frames:
                item["frame_age_ms"] = max(0.0, (captured_at - float(item.get("frame_timestamp", captured_at))) * 1000.0)
            payload.update({
                "frames": ordered_frames,
                "captured_at": captured_at,
                "grab_ms": step_ms.get("grab_ms", 0.0) + sum(item[2] for item in dxgi_timings),
                "split_ms": step_ms.get("split_ms", 0.0),
                "desktop_size": (shot_width, shot_height),
                "virtual_rect": (vx, vy, vw, vh),
                "backend": backend,
                "dxgi_output_timings": dxgi_timings,
                "dxgi_output_errors": dxgi_output_errors,
                "mss_output_count": sum(1 for item in ordered_frames if not str(item.get("capture_backend", "")).startswith("DXcam")),
            })
            hotkey_to_ready_ms = (captured_at - float(requested_at)) * 1000.0
            kb._klog.info(
                "Frozen desktop frames ready · backend=%s monitors=%d desktop=%sx%s hotkey_to_worker_ms=%.1f "
                "worker_ms=%.1f hotkey_to_ready_ms=%.1f steps=%s dxgi_error=%s",
                backend, len(ordered_frames), shot_width, shot_height,
                (worker_started - float(requested_at)) * 1000.0,
                (captured_at - worker_started) * 1000.0, hotkey_to_ready_ms,
                {key: round(value, 1) for key, value in step_ms.items()}, dxgi_error or "none",
            )
            if hotkey_to_ready_ms > self.SLOW_CAPTURE_WARN_MS:
                memory = {}
                try:
                    memory = kb.memory_snapshot()
                except Exception:
                    pass
                kb._klog.warning(
                    "Slow screenshot (%.0f ms from hotkey) · worker_start_delay_ms=%.0f steps=%s memory=%s",
                    hotkey_to_ready_ms, (worker_started - float(requested_at)) * 1000.0,
                    {key: round(value, 1) for key, value in step_ms.items()}, memory,
                )
        except Exception as exc:
            payload["error"] = (
                f"Screenshot failed ({type(exc).__name__}: {exc})"
                + (f"; DXGI fallback: {dxgi_error}" if dxgi_error else "")
            )
            payload["terminal_error"] = True
            kb._klog.error(
                "Screenshot capture could not provide every display · generation=%d · %s",
                generation, payload["error"], exc_info=True,
            )
        finally:
            if capture is not None:
                try:
                    capture.close()
                except Exception:
                    kb._klog.debug("Worker MSS session close failed", exc_info=True)
        with self._frame_result_lock:
            self._frame_results[int(generation)] = payload
            self._frame_workers.discard(threading.current_thread())
        if not self._post_native_message(self.WM_APP_FRAMES_READY, int(generation), 0):
            with self._frame_result_lock:
                self._frame_results.pop(int(generation), None)
            kb._klog.debug("Dropped completed desktop snapshot because native listener is no longer available")

    def _start_snapshot_worker(self, generation, requested_at, preferred_rect=None):
        worker = threading.Thread(
            target=self._capture_frames_worker,
            args=(int(generation), float(requested_at), preferred_rect),
            name=f"KanjiLensDesktopSnapshot-{int(generation)}",
            daemon=True,
        )
        with self._frame_result_lock:
            self._frame_workers.add(worker)
        worker.start()

    def _complete_snapshot_worker(self, generation):
        with self._frame_result_lock:
            payload = self._frame_results.pop(int(generation), None)
        if payload is None:
            return
        if (self._stopping.is_set() or self._listener_stopping.is_set()
                or int(generation) != int(self._active_generation) or not self._snip_active):
            kb._klog.debug("Discarded late desktop snapshot for inactive generation=%d", generation)
            return
        if payload.get("error") or not payload.get("frames"):
            error = str(payload.get("error") or "MSS returned no monitor frames")
            self._hide_overlay_windows()
            self._pending_selection_commit = None
            self.finish_native_snip(generation)
            self._active_generation = 0
            self._active_requested_at = 0.0
            if payload.get("terminal_error"):
                message = (
                    "KanjiLens could not read the current game frame through DXGI or GDI. "
                    "For League of Legends, open Settings → Video → Window Mode and choose "
                    "Borderless, then try the OCR shortcut again. No game hook or anti-cheat bypass is used. "
                    f"Details: {error}"
                )
                kb._klog.error("Game/display capture unavailable; no black screenshot will be opened · %s", error)
                self.bridge.native_snip_failed.emit(message, generation)
            else:
                kb._klog.error("Native desktop snapshot unavailable; refusing to open a possibly black compatibility capture · %s", error)
                self.bridge.native_snip_failed.emit(
                    "KanjiLens could not capture the current desktop frame. "
                    "For League of Legends, use Window Mode → Borderless and retry. "
                    f"Details: {error}",
                    generation,
                )
            return
        by_rect = {
            (int(item["x"]), int(item["y"]), int(item["width"]), int(item["height"])): item
            for item in payload["frames"]
        }
        try:
            if len(by_rect) != len(self._overlay_contexts):
                raise RuntimeError(
                    f"Monitor topology changed during capture · snapshot={len(by_rect)} overlays={len(self._overlay_contexts)}"
                )
            for context in self._overlay_contexts:
                spec = context["spec"]
                rect = (int(spec["x"]), int(spec["y"]), int(spec["width"]), int(spec["height"]))
                frame_data = by_rect.get(rect)
                if frame_data is None:
                    raise RuntimeError(f"No snapshot frame matches monitor geometry {rect}")
                context["frame"] = frame_data["frame"]
                dimmed = frame_data.get("dimmed_frame")
                if dimmed is None:
                    dimmed = native_selector_build_dimmed_frame(frame_data["frame"], 0.5)
                context["dimmed_frame"] = dimmed
                context["pixel_width"] = int(frame_data["pixel_width"])
                context["pixel_height"] = int(frame_data["pixel_height"])
                context["frame_age_ms"] = max(0.0, (time.perf_counter() - float(payload["captured_at"])) * 1000.0)
                context["capture_backend"] = str(payload.get("backend") or "Unknown screen capture backend")
                context["snapshot_ready"] = True
            if self._selector_visible:
                # The light pending overlay is already on screen: repaint it with
                # the frozen frame FIRST, only then make it opaque.
                for context in self._overlay_contexts:
                    self._user32.InvalidateRect(context["hwnd"], None, False)
                for context in self._overlay_contexts:
                    self._user32.UpdateWindow(context["hwnd"])
                for context in self._overlay_contexts:
                    self._user32.SetLayeredWindowAttributes(context["hwnd"], 0, 255, self.LWA_ALPHA)
            else:
                # Normal path: the screenshot finished before the pending overlay
                # was ever needed. Show the finished frozen frame directly.
                self._reveal_overlays(tuple(self._overlay_contexts), 255)
                self._register_escape_cancel_hotkey()
                self._set_selector_cursor()
                self._selector_visible = True
                self._log_async(
                    "info",
                    "Frozen selector shown without activating foreground application · generation=%d",
                    generation,
                )
            captured_at = float(payload.get("captured_at") or time.perf_counter())
            self._log_async(
                "info",
                "Frozen desktop snapshot applied · generation=%d backend=%s monitors=%d desktop=%s grab_ms=%.1f split_ms=%.1f hotkey_to_snapshot_ms=%.1f capture_excluded=%s",
                generation, payload.get("backend", "unknown"), len(payload["frames"]), payload.get("desktop_size"),
                float(payload.get("grab_ms", 0.0)), float(payload.get("split_ms", 0.0)),
                (captured_at - float(self._active_requested_at)) * 1000.0,
                all(bool(item.get("capture_excluded")) for item in self._overlay_contexts),
            )
            self._log_async(
                "info",
                "Selector visible and painted · generation=%d hotkey_to_visible_ms=%.1f",
                generation, (time.perf_counter() - float(self._active_requested_at)) * 1000.0,
            )
            pending = self._pending_selection_commit
            if pending is not None and int(pending[1]) == int(generation):
                self._pending_selection_commit = None
                self._commit_native_selection(pending[0])
        except Exception as exc:
            kb._klog.error("Applying frozen desktop snapshot failed · generation=%d · %s", generation, exc, exc_info=True)
            self._hide_overlay_windows()
            self._pending_selection_commit = None
            self.finish_native_snip(generation)
            self._active_generation = 0
            self._active_requested_at = 0.0
            self.bridge.native_snip_failed.emit(
                "The frozen desktop image could not be displayed. For League of Legends, "
                "use Settings → Video → Window Mode → Borderless, then retry.",
                generation,
            )

    def _dispatch_capture_request(self, generation):
        with self._snip_state_lock:
            requested_at = self._pending_captures.pop(int(generation), None)
            active = self._snip_active and int(generation) == self._snip_generation
        if requested_at is None or not active:
            return
        dispatch_entered_at = time.perf_counter()
        if self._stopping.is_set() or self._listener_stopping.is_set():
            self.finish_native_snip(generation)
            self._log_async("debug", "Discarded queued native capture during application shutdown · generation=%s", generation)
            return
        try:
            # Overlay HWNDs and DWM exclusion are prepared during startup. Avoid
            # psutil/process-name lookups or synchronous logging before this point.
            if not self._overlay_contexts or any(not item.get("hwnd") for item in self._overlay_contexts):
                self._ensure_overlay_windows()
            if not self._overlay_contexts:
                raise RuntimeError("No precreated native selector windows are available")
            self._active_generation = int(generation)
            self._active_requested_at = float(requested_at)
            self._active_selection = None
            self._selection_global = None
            self._pending_selection_commit = None
            self._selector_visible = False
            for context in self._overlay_contexts:
                context["frame"] = None
                context["dimmed_frame"] = None
                context["pixel_width"] = int(context["spec"]["width"])
                context["pixel_height"] = int(context["spec"]["height"])
                context["frame_age_ms"] = -1.0
                context["snapshot_ready"] = False
                context["selection"] = None
                context["selection_note"] = ""
                context["first_paint_logged"] = False
                context["first_paint_at"] = 0.0
                context["shown_at"] = 0.0

            # Start the screenshot immediately. A light "capturing" overlay is shown
            # only if it is still not ready after PENDING_SHOW_DELAY, so a normal
            # capture goes straight from the hotkey to the finished frozen frame.
            self._schedule_pending_show(generation)

            # Foreground monitor preference is optional; calculate after the
            # selector is visible, and never query process metadata here.
            preferred_rect = None
            foreground_pid = 0
            foreground_hwnd = 0
            try:
                from ctypes import wintypes
                hwnd = self._user32.GetForegroundWindow()
                foreground_hwnd = int(hwnd or 0)
                pid = ctypes.c_ulong(0)
                if hwnd:
                    self._user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
                    foreground_pid = int(pid.value)
                foreground_rect = wintypes.RECT()
                if hwnd and self._user32.GetWindowRect(hwnd, ctypes.byref(foreground_rect)):
                    fx = (int(foreground_rect.left) + int(foreground_rect.right)) // 2
                    fy = (int(foreground_rect.top) + int(foreground_rect.bottom)) // 2
                    for context in self._overlay_contexts:
                        spec = context["spec"]
                        sx, sy = int(spec["x"]), int(spec["y"])
                        sw, sh = int(spec["width"]), int(spec["height"])
                        if sx <= fx < sx + sw and sy <= fy < sy + sh:
                            preferred_rect = (sx, sy, sw, sh)
                            break
            except Exception:
                self._log_async("debug", "Could not map foreground window to a preferred monitor")

            # If exclusion is unavailable, preserve capture-first behavior so
            # an overlay can never contaminate the screenshot.
            self._start_snapshot_worker(generation, requested_at, preferred_rect)
            self._log_async(
                "info",
                "Native capture dispatched · generation=%d selector_mode=%s hotkey_to_dispatch_ms=%.1f foreground_pid=%d hwnd=%s WDA_exclusion=%s DDA_exclusion=%s",
                generation, "capture-first-pending-after-delay",
                (time.perf_counter() - requested_at) * 1000.0,
                foreground_pid, hex(foreground_hwnd),
                all(bool(item.get("capture_affinity_error") == 0) for item in self._overlay_contexts),
                all(bool(item.get("dda_excluded")) for item in self._overlay_contexts),
            )
            self._log_async(
                "debug",
                "Native capture stages · generation=%d request_to_dispatch_ms=%.3f overlay_contexts=%d snapshot_async=True",
                generation, (dispatch_entered_at - requested_at) * 1000.0,
                len(self._overlay_contexts),
            )
        except Exception as exc:
            self._close_mss_session()
            self._hide_overlay_windows()
            self._pending_selection_commit = None
            self.finish_native_snip(generation)
            self._active_generation = 0
            self._active_requested_at = 0.0
            if self._stopping.is_set() or self._listener_stopping.is_set():
                self._log_async("debug", "Native selector setup interrupted by shutdown; no fallback UI will be opened")
            else:
                self._log_async("warning", "Native instant selector could not start; using compatibility selector: %s", exc)
                self.bridge.legacy_capture_requested.emit(float(requested_at))

    def _invalidate_all_overlays(self, paint_now=False):
        for context in tuple(self._overlay_contexts):
            hwnd = context.get("hwnd")
            if not hwnd:
                continue
            try:
                self._user32.InvalidateRect(hwnd, None, False)
                if paint_now:
                    self._user32.UpdateWindow(hwnd)
            except Exception:
                kb._klog.debug("Could not invalidate native selector monitor window", exc_info=True)

    def _hide_overlay_windows(self):
        active_selection, self._active_selection = self._active_selection, None
        self._selection_global = None
        self._selector_visible = False
        self._unregister_escape_cancel_hotkey()
        try:
            if active_selection is not None and self._user32 is not None:
                self._user32.ReleaseCapture()
        except Exception:
            pass
        for context in self._overlay_contexts:
            try:
                self._user32.ShowWindow(context["hwnd"], self.SW_HIDE)
                self._user32.SetLayeredWindowAttributes(context["hwnd"], 0, 0, self.LWA_ALPHA)
            except Exception:
                pass
        self._restore_normal_cursor()

    def _cancel_active_selection(self, reason="user"):
        generation = int(self._active_generation)
        self._pending_selection_commit = None
        self._hide_overlay_windows()
        self.finish_native_snip(generation)
        self._active_generation = 0
        self._active_requested_at = 0.0
        kb._klog.info("Native OCR selection cancelled · generation=%d reason=%s", generation, reason)
        self.bridge.native_snip_cancelled.emit(generation)

    def _window_proc(self, hwnd, message, wparam, lparam):
        try:
            key = int(hwnd or 0)
            context = self._overlay_by_hwnd.get(key)
            msg = int(message)
            if msg == self.WM_ERASEBKGND:
                return 1
            if msg == self.WM_PAINT and context is not None:
                self._paint_native_overlay(hwnd, context)
                return 0
            if msg == self.WM_MOUSEACTIVATE and context is not None:
                return self.MA_NOACTIVATE
            if msg == self.WM_SETCURSOR and context is not None:
                # Use the cached, validated handle. If it is unavailable, let
                # DefWindowProc choose the class cursor rather than hiding it.
                if self._set_selector_cursor():
                    return 1
            if msg == self.WM_LBUTTONDOWN and context is not None:
                x, y = self._lparam_point(lparam)
                spec = context["spec"]
                global_x = int(spec["x"]) + int(x)
                global_y = int(spec["y"]) + int(y)
                for item in self._overlay_contexts:
                    item["selection_note"] = ""
                self._selection_global = (global_x, global_y, global_x, global_y)
                self._active_selection = context
                self._user32.SetCapture(hwnd)
                self._invalidate_all_overlays(paint_now=True)
                self._set_selector_cursor()
                return 0
            if msg == self.WM_MOUSEMOVE and self._active_selection is context and context is not None:
                x, y = self._lparam_point(lparam)
                spec = context["spec"]
                global_x = int(spec["x"]) + int(x)
                global_y = int(spec["y"]) + int(y)
                old = self._selection_global or (global_x, global_y, global_x, global_y)
                self._selection_global = (old[0], old[1], global_x, global_y)
                # All monitor windows redraw from their frozen captured frames;
                # the restored-brightness interior follows the pointer across
                # the complete virtual desktop rather than stopping at one display.
                self._invalidate_all_overlays(paint_now=False)
                self._set_selector_cursor()
                return 0
            if msg == self.WM_LBUTTONUP and self._active_selection is context and context is not None:
                x, y = self._lparam_point(lparam)
                spec = context["spec"]
                global_x = int(spec["x"]) + int(x)
                global_y = int(spec["y"]) + int(y)
                old = self._selection_global or (global_x, global_y, global_x, global_y)
                self._selection_global = (old[0], old[1], global_x, global_y)
                self._invalidate_all_overlays(paint_now=True)
                self._commit_native_selection(context)
                if self._active_generation:
                    self._set_selector_cursor()
                return 0
            if msg == self.WM_CAPTURECHANGED and self._active_selection is context and context is not None:
                self._cancel_active_selection("mouse-capture-lost")
                return 0
            if msg in (self.WM_KEYDOWN, self.WM_SYSKEYDOWN) and int(wparam) == self.VK_ESCAPE:
                if self._snip_active:
                    self._cancel_active_selection("escape")
                return 0
            if msg == self.WM_RBUTTONDOWN:
                if self._snip_active:
                    self._cancel_active_selection("right-click")
                return 0
            if msg == self.WM_CLOSE:
                if self._snip_active:
                    self._cancel_active_selection("close")
                return 0
        except Exception:
            kb._klog.warning("Native selector window procedure failed", exc_info=True)
        if self._user32 is not None:
            return self._user32.DefWindowProcW(hwnd, message, wparam, lparam)
        return 0

    def _paint_text(self, hdc, x, y, value, color=None):
        text = str(value)
        self._gdi32.SetBkMode(hdc, 1)  # TRANSPARENT
        self._gdi32.SetTextColor(hdc, self._colorref(color or self.COLOR_TEXT))
        self._gdi32.TextOutW(hdc, int(x), int(y), text, len(text))

    def _fill_banner(self, hdc, left, top, right, bottom):
        from ctypes import wintypes
        rect = wintypes.RECT(int(left), int(top), int(right), int(bottom))
        brush = self._gdi32.CreateSolidBrush(self._colorref(self.COLOR_PANEL))
        try:
            self._user32.FillRect(hdc, ctypes.byref(rect), brush)
        finally:
            self._gdi32.DeleteObject(brush)

    def _apply_selection_cutout(self, hwnd, context):
        """Compatibility no-op: the selector is now an opaque frozen-frame overlay."""
        self._user32.InvalidateRect(hwnd, None, False)

    def _selector_paint_pixels(self, context):
        """Build the current frozen-frame display buffer for one monitor."""
        frame = context.get("frame")
        dimmed = context.get("dimmed_frame")
        if frame is None or dimmed is None:
            return dimmed
        return native_selector_frame_with_clear_selection(
            frame, dimmed,
            (int(context["spec"]["x"]), int(context["spec"]["y"]),
             int(context["spec"]["width"]), int(context["spec"]["height"])),
            self._selection_global,
        )

    def _paint_native_overlay(self, hwnd, context):
        from ctypes import wintypes
        import numpy as np
        paint = self._PAINTSTRUCT()
        hdc = self._user32.BeginPaint(hwnd, ctypes.byref(paint))
        try:
            spec = context["spec"]
            width, height = int(spec["width"]), int(spec["height"])
            pixels = self._selector_paint_pixels(context)
            if pixels is not None:
                pixels = np.ascontiguousarray(pixels, dtype=np.uint8)
                pixel_h, pixel_w = pixels.shape[:2]
                bitmap = self._BITMAPINFO()
                header = bitmap.bmiHeader
                header.biSize = ctypes.sizeof(self._BITMAPINFOHEADER)
                header.biWidth = int(pixel_w)
                header.biHeight = -int(pixel_h)  # top-down BGRA buffer
                header.biPlanes = 1
                header.biBitCount = 32
                header.biCompression = 0  # BI_RGB
                header.biSizeImage = int(pixel_w * pixel_h * 4)
                header.biXPelsPerMeter = 0
                header.biYPelsPerMeter = 0
                header.biClrUsed = 0
                header.biClrImportant = 0
                result = self._gdi32.StretchDIBits(
                    hdc, 0, 0, width, height,
                    0, 0, int(pixel_w), int(pixel_h),
                    ctypes.c_void_p(int(pixels.ctypes.data)), ctypes.byref(bitmap),
                    0, 0x00CC0020,  # DIB_RGB_COLORS, SRCCOPY
                )
                if int(result) <= 0:
                    raise OSError(ctypes.get_last_error(), "StretchDIBits could not render the frozen selector frame")
            else:
                backdrop = self._gdi32.CreateSolidBrush(self._colorref((8, 14, 24)))
                try:
                    rect = wintypes.RECT(0, 0, width, height)
                    self._user32.FillRect(hdc, ctypes.byref(rect), backdrop)
                finally:
                    self._gdi32.DeleteObject(backdrop)

            selection = self._selection_global
            if selection is not None:
                left, top, right, bottom = (int(v) for v in selection)
                left, right = sorted((left, right))
                top, bottom = sorted((top, bottom))
                sx, sy = int(spec["x"]), int(spec["y"])
                sw, sh = int(spec["width"]), int(spec["height"])
                ix1, iy1 = max(left, sx), max(top, sy)
                ix2, iy2 = min(right, sx + sw), min(bottom, sy + sh)
                if ix2 > ix1 and iy2 > iy1:
                    # Convert virtual desktop coords back to this HWND's client space.
                    client = wintypes.RECT()
                    self._user32.GetClientRect(hwnd, ctypes.byref(client))
                    cw = max(1, int(client.right - client.left))
                    ch = max(1, int(client.bottom - client.top))
                    x1 = round((ix1 - sx) * cw / max(1, sw))
                    y1 = round((iy1 - sy) * ch / max(1, sh))
                    x2 = round((ix2 - sx) * cw / max(1, sw))
                    y2 = round((iy2 - sy) * ch / max(1, sh))
                    pen = self._gdi32.CreatePen(self.PS_SOLID, self.SELECTION_BORDER, self._colorref(self.COLOR_ACCENT))
                    old_pen = self._gdi32.SelectObject(hdc, pen)
                    hollow = self._gdi32.GetStockObject(self.HOLLOW_BRUSH)
                    old_brush = self._gdi32.SelectObject(hdc, hollow)
                    self._gdi32.Rectangle(hdc, x1, y1, x2, y2)
                    self._gdi32.SelectObject(hdc, old_brush)
                    self._gdi32.SelectObject(hdc, old_pen)
                    self._gdi32.DeleteObject(pen)

            self._fill_banner(hdc, 12, 12, min(width - 12, 720), 54)
            if context.get("snapshot_ready"):
                heading = "KanjiLens Fusion  |  Frozen frame  |  Drag across monitors  |  Esc cancels"
                default_note = "Frame frozen · drag to select · the image will not move"
            else:
                heading = "KanjiLens Fusion  |  Capturing current frame…  |  Esc cancels"
                default_note = "Selector is ready · desktop frame is being captured"
            self._paint_text(hdc, 24, 26, heading)
            note = context.get("selection_note") or default_note
            if selection is not None and not context.get("selection_note"):
                x1g, y1g, x2g, y2g = selection
                note = f"Selection: {abs(x2g-x1g)} x {abs(y2g-y1g)} virtual desktop pixels"
            self._fill_banner(hdc, 12, max(12, height - 52), min(width - 12, 760), max(48, height - 12))
            self._paint_text(hdc, 24, max(24, height - 38), note,
                             self.COLOR_RED if context.get("selection_note") else self.COLOR_TEXT)
            if (context.get("shown_at") and self._active_requested_at
                    and not context.get("first_paint_logged")):
                context["first_paint_logged"] = True
                now = time.perf_counter()
                mode = "frozen-mss-snapshot" if pixels is not None else "instant-live-dim-awaiting-snapshot"
                context["first_paint_at"] = now
                self._log_async(
                    "info",
                    "Native Win32 selector first paint · monitor=%s mode=%s source=%sx%s overlay=%sx%s screenshot_rendered=%s show_to_paint_ms=%.1f hotkey_to_first_paint_ms=%.1f frame_age_ms=%.1f",
                    spec["device_name"], mode, int(context["pixel_width"]), int(context["pixel_height"]),
                    width, height, bool(pixels is not None), (now - context.get("shown_at", now)) * 1000.0,
                    (now - self._active_requested_at) * 1000.0 if self._active_requested_at else -1.0,
                    float(context.get("frame_age_ms", -1.0)),
                )
        finally:
            self._user32.EndPaint(hwnd, ctypes.byref(paint))

    def _commit_native_selection(self, context):
        selection = self._selection_global
        if selection is None:
            self._cancel_active_selection("invalid-selection")
            return
        left, top, right, bottom = (int(v) for v in selection)
        left, right = sorted((left, right))
        top, bottom = sorted((top, bottom))
        if right - left < 8 or bottom - top < 8:
            context["selection_note"] = (
                f"Selection is {right-left} x {bottom-top} desktop pixels. Select at least 8 x 8 pixels."
            )
            self._active_selection = None
            self._selection_global = None
            try:
                self._user32.ReleaseCapture()
            except Exception:
                pass
            self._invalidate_all_overlays(paint_now=True)
            return
        generation = int(self._active_generation)
        requested_at = float(self._active_requested_at)
        if any(item.get("frame") is None for item in self._overlay_contexts):
            # Selection may finish within the first ~200 ms while MSS is still
            # copying the desktop. Hold the exact selection; the frame-ready
            # message will commit it as soon as the frozen image is installed.
            self._pending_selection_commit = (context, generation)
            self._active_selection = None
            try:
                self._user32.ReleaseCapture()
            except Exception:
                pass
            for item in self._overlay_contexts:
                item["selection_note"] = "Freezing the desktop frame…"
            self._invalidate_all_overlays(paint_now=True)
            kb._klog.debug("Selection released before snapshot completion; committing when frozen frame arrives · generation=%d", generation)
            return
        crop_started = time.perf_counter()
        try:
            # Every monitor frame was detached from the same single virtual
            # desktop snapshot. No capture device or frame refresh runs during drag.
            frames = []
            for item in self._overlay_contexts:
                if item.get("frame") is None:
                    continue
                spec = item["spec"]
                frames.append({
                    "device_name": str(spec["device_name"]),
                    "x": int(spec["x"]), "y": int(spec["y"]),
                    "width": int(spec["width"]), "height": int(spec["height"]),
                    "pixel_width": int(item["pixel_width"]),
                    "pixel_height": int(item["pixel_height"]),
                    "frame": item["frame"],
                })
            image, monitor_parts, virtual_rect = native_selector_compose_virtual_desktop_roi(
                frames, (left, top, right, bottom), minimum=8
            )
            selected_at = time.perf_counter()
            single_part = len(monitor_parts) == 1
            region = {
                "capture_backend": str(context.get("capture_backend") or "One-shot frozen desktop snapshot"),
                "capture_warning": False,
                "native_snapshot": True,
                "native_snapshot_composite": not single_part,
                "device_name": monitor_parts[0]["device_name"] if single_part else "multiple",
                "virtual_desktop_rect": virtual_rect,
                "monitor_parts": monitor_parts,
                "pixel_size": (image.width, image.height),
            }
            if single_part:
                part = monitor_parts[0]
                region["pixel_rect"] = part["pixel_rect"]
                region["source_pixel_size"] = part["pixel_size"]
                region["desktop_rect"] = part["desktop_rect"]
            result = prepare_ocr_review_images({
                "image": image,
                "preview": None,
                "region": region,
            }, requested_at=selected_at)
            result["native_snip_requested_at"] = requested_at
            result["native_snip_received_at"] = selected_at
            result["native_snip_capture_backend"] = str(context.get("capture_backend") or "One-shot frozen desktop selector")
            self._hide_overlay_windows()
            self._active_generation = 0
            self._active_requested_at = 0.0
            kb._klog.info(
                "Native frozen desktop ROI committed · backend=%s desktop_rect=(%d,%d,%d,%d) size=%sx%s monitors=%s frame_source=single-hotkey-desktop-grab frame_ages_ms=%s crop_ms=%.1f hotkey_to_crop_ms=%.1f",
                str(context.get("capture_backend") or "unknown"), left, top, right, bottom, image.width, image.height,
                [part["device_name"] for part in monitor_parts],
                [round(float(item.get("frame_age_ms", -1.0)), 1) for item in self._overlay_contexts],
                (selected_at - crop_started) * 1000.0, (selected_at - requested_at) * 1000.0,
            )
            self.bridge.native_snip_ready.emit(result, generation, requested_at)
        except Exception as exc:
            self._hide_overlay_windows()
            self.finish_native_snip(generation)
            self._active_generation = 0
            self._active_requested_at = 0.0
            kb._klog.error("Native frozen MSS selection crop failed: %s", exc, exc_info=True)
            self.bridge.native_snip_failed.emit(str(exc), generation)

    def finish_native_snip(self, generation):
        finished = False
        with self._snip_state_lock:
            if int(generation) == self._snip_generation:
                finished = bool(self._snip_active)
                self._snip_active = False
                self._pending_captures.pop(int(generation), None)
        if finished:
            try:
                self.bridge.capture_finished.emit(int(generation))
            except Exception:
                pass

    def _run(self):
        try:
            from ctypes import wintypes
            user32 = ctypes.WinDLL("user32", use_last_error=True)
            kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
            user32.RegisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int, wintypes.UINT, wintypes.UINT]
            user32.RegisterHotKey.restype = wintypes.BOOL
            user32.UnregisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int]
            user32.UnregisterHotKey.restype = wintypes.BOOL
            user32.GetMessageW.argtypes = [ctypes.POINTER(wintypes.MSG), wintypes.HWND, wintypes.UINT, wintypes.UINT]
            user32.GetMessageW.restype = ctypes.c_int
            user32.PeekMessageW.argtypes = [ctypes.POINTER(wintypes.MSG), wintypes.HWND, wintypes.UINT, wintypes.UINT, wintypes.UINT]
            user32.PeekMessageW.restype = wintypes.BOOL
            user32.PostThreadMessageW.argtypes = [wintypes.DWORD, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
            user32.PostThreadMessageW.restype = wintypes.BOOL
            user32.TranslateMessage.argtypes = [ctypes.POINTER(wintypes.MSG)]
            user32.TranslateMessage.restype = wintypes.BOOL
            user32.DispatchMessageW.argtypes = [ctypes.POINTER(wintypes.MSG)]
            user32.DispatchMessageW.restype = ctypes.c_ssize_t
            user32.SetThreadDpiAwarenessContext.argtypes = [ctypes.c_void_p]
            user32.SetThreadDpiAwarenessContext.restype = ctypes.c_void_p
            previous_dpi_context = user32.SetThreadDpiAwarenessContext(ctypes.c_void_p(-4))  # PER_MONITOR_AWARE_V2
            if not previous_dpi_context:
                dpi_error = ctypes.get_last_error()
                raise OSError(dpi_error, "Could not set the native selector thread to per-monitor DPI awareness v2")
            kb._klog.info("Native selector thread DPI context set · PER_MONITOR_AWARE_V2")
            kernel32.GetCurrentThreadId.restype = wintypes.DWORD
            self._thread_id = int(kernel32.GetCurrentThreadId())
            self._listener_ident = threading.get_ident()
            if not self.HOTKEYS:
                self.error = "No valid hotkey to register: " + "; ".join(
                    f"{action}: {reason}" for action, reason in self._bad_combos.items())
                self.failed_actions = set(self._bad_combos)
                self._registered = False
                self._ready.set()
                return

            message = wintypes.MSG()
            user32.PeekMessageW(ctypes.byref(message), None, 0, 0, 0)
            registered = []
            failures = []
            for hotkey_id, (action, modifiers, virtual_key) in self.HOTKEYS.items():
                ctypes.set_last_error(0)
                if user32.RegisterHotKey(None, hotkey_id, modifiers, virtual_key):
                    registered.append(hotkey_id)
                else:
                    failures.append((hotkey_id, action, ctypes.get_last_error()))
            self.registered_ids = set(registered)
            self.failed_actions = {action for _hid, action, _code in failures} | set(self._bad_combos)
            if not registered:
                self.error = "RegisterHotKey failed for every combination: " + ", ".join(
                    f"{action}=winerror:{code}" for _hid, action, code in failures)
                self._registered = False
                self._ready.set()
                return
            if failures:
                self.error = "Some native shortcuts unavailable: " + ", ".join(
                    f"{action}=winerror:{code}" for _hid, action, code in failures)
            self._registered = True
            self._ready.set()
            while not self._listener_stopping.is_set():
                result = user32.GetMessageW(ctypes.byref(message), None, 0, 0)
                if result <= 0:
                    break
                msg_id = int(message.message)
                if msg_id == self.WM_APP_CACHE_READY:
                    self._cache_ready_on_hotkey_thread()
                    continue
                if msg_id == self.WM_APP_CAPTURE:
                    self._dispatch_capture_request(int(message.wParam))
                    continue
                if msg_id == self.WM_APP_FRAMES_READY:
                    self._complete_snapshot_worker(int(message.wParam))
                    continue
                if msg_id == self.WM_APP_PENDING_SHOW:
                    self._show_pending_selector(int(message.wParam))
                    continue
                if msg_id == self.WM_HOTKEY:
                    if int(message.wParam) == self.HOTKEY_ESCAPE_ID:
                        if self._snip_active:
                            self._cancel_active_selection("escape")
                        continue
                    item = self.HOTKEYS.get(int(message.wParam))
                    if item:
                        action = item[0]
                        received_at = time.perf_counter()
                        if action == "capture":
                            if not self.request_native_snip(received_at, self._action_modifiers.get("capture", 0)):
                                self.bridge.legacy_capture_requested.emit(received_at)
                        else:
                            self.bridge.activated.emit(action, received_at)
                    continue
                # Native overlay WM_PAINT / mouse / keyboard messages only
                # reach our WNDPROC after normal dispatch on this same thread.
                user32.TranslateMessage(ctypes.byref(message))
                user32.DispatchMessageW(ctypes.byref(message))
        except Exception as exc:
            self.error = str(exc)
            self._registered = False
            self._ready.set()
            kb._klog.warning("Native Windows hotkey listener failed", exc_info=True)
        finally:
            try:
                self._unregister_escape_cancel_hotkey()
                if self._user32 is not None and self._snip_active:
                    self._cancel_active_selection("listener-exit")
            except Exception:
                pass
            try:
                self._destroy_overlay_windows()
            except Exception:
                pass
            try:
                self._unregister_overlay_class()
            except Exception:
                pass
            try:
                self._close_mss_session()
                self._mss_monitor_specs = []
                self._mss_virtual = None
            except Exception:
                kb._klog.debug("Native-thread MSS session cleanup failed", exc_info=True)
            if 'registered' in locals():
                for hotkey_id in registered:
                    try:
                        user32.UnregisterHotKey(None, hotkey_id)
                    except Exception:
                        pass

    def _post_listener_quit(self):
        if os.name == "nt" and self._thread_id:
            self._post_native_message(self.WM_QUIT, 0, 0)

    def stop(self):
        """Request native-thread exit with a short bounded wait."""
        self._stopping.set()
        self._listener_stopping.set()
        self._post_listener_quit()
        thread = self._thread
        if thread and thread.is_alive() and threading.current_thread() is not thread:
            thread.join(timeout=0.35)
            if thread.is_alive():
                kb._klog.warning(
                    "Native hotkey thread has not exited within shutdown grace period; leaving daemon thread to finish · timeout_ms=350"
                )
        kb._klog.info("Native hotkey and on-demand MSS selector shutdown requested · UI thread wait bounded_ms=350")

class OCRProgressSignals(QObject):
    progress = Signal(int, str, int)
    pass_ready = Signal(int, object, int)


def make_icon() -> QIcon:
    pix = QPixmap(128, 128)
    pix.fill(Qt.GlobalColor.transparent)
    p = QPainter(pix)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setPen(QPen(QColor(C["accent"]), 3))
    p.setBrush(QColor(C["panel2"]))
    p.drawRoundedRect(5, 5, 118, 118, 26, 26)
    p.setPen(QColor(C["accent"]))
    p.setFont(QFont("Yu Gothic UI", 61, QFont.Weight.Bold))
    p.drawText(pix.rect(), Qt.AlignmentFlag.AlignCenter, "漢")
    p.end()
    return QIcon(pix)


def card(parent=None, name="surface") -> QFrame:
    frame = QFrame(parent)
    frame.setObjectName(name)
    frame.setFrameShape(QFrame.Shape.NoFrame)
    return frame


# Japanese-capable font stack. The global stylesheet sets font-size on every editor, and a stylesheet value beats
# QWidget.setFont, so large Japanese text must be sized through the widget's own stylesheet.
JP_FONT_CSS = "'Yu Gothic UI', 'Meiryo UI', 'Meiryo'"


def large_japanese(widget, px: int, weight: int = 500):
    widget.setStyleSheet(f"font-size: {px}px; font-weight: {weight}; font-family: {JP_FONT_CSS};")


def make_button(label: str, primary: bool = False, parent=None) -> QPushButton:
    btn = QPushButton(label, parent)
    btn.setCursor(Qt.CursorShape.PointingHandCursor)
    btn.setProperty("primary", bool(primary))
    btn.setMinimumHeight(38)
    return btn


def make_heading(title: str, subtitle: str = "") -> QWidget:
    w = QWidget()
    w.setObjectName("pageHeadingBox")
    lay = QVBoxLayout(w)
    lay.setContentsMargins(0, 0, 0, 12)
    lay.setSpacing(3)
    h = QLabel(title)
    h.setObjectName("pageHeading")
    lay.addWidget(h)
    if subtitle:
        s = QLabel(subtitle)
        s.setObjectName("pageSubtitle")
        s.setWordWrap(True)
        lay.addWidget(s)
    return w


def entry_headword(entry: dict) -> str:
    return kb.entry_headword(entry) or ""


def entry_reading(entry: dict) -> str:
    return kb.entry_reading(entry) or ""


def entry_meaning(entry: dict, max_glosses: int = 8) -> str:
    out = []
    for sense in entry.get("senses", []) or []:
        for gloss in sense.get("glosses", []) or []:
            if gloss and gloss not in out:
                out.append(str(gloss))
            if len(out) >= max_glosses:
                return "; ".join(out)
    return "; ".join(out)


def qimage_to_pil(image) -> Image.Image:
    """Convert a Qt RGB QImage to a detached PIL RGB image safely."""
    from PySide6.QtGui import QImage
    rgb = image.convertToFormat(QImage.Format.Format_RGB888)
    data = bytes(rgb.constBits().tobytes())
    return Image.frombytes("RGB", (rgb.width(), rgb.height()), data,
                           "raw", "RGB", rgb.bytesPerLine(), 1).copy()


def pil_to_qimage(image: Image.Image) -> QImage:
    rgb = image.convert("RGB")
    return QImage(rgb.tobytes(), rgb.width, rgb.height, rgb.width * 3,
                  QImage.Format.Format_RGB888).copy()


def composite_dimmed_preview(preview_qimage, logical_width, logical_height):
    """Scale a capture-worker preview up to the overlay's actual screen size
    and apply the capture overlay's dim wash, producing a ready-to-display
    QImage - meant to be called on the capture worker thread, not the UI
    thread (see the call site in OCRPage.begin_capture for why).

    QImage and a QPainter targeting one are safe to use off the GUI thread;
    QPixmap and QWidget are not. This is the reason this function builds a
    QImage rather than a QPixmap - RegionCaptureOverlay only needs one fast,
    cheap QPixmap.fromImage() call on the UI thread to use the result.
    """
    width = max(1, int(logical_width))
    height = max(1, int(logical_height))
    base = QImage(width, height, QImage.Format.Format_ARGB32_Premultiplied)
    p = QPainter(base)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, False)
    p.drawImage(base.rect(), preview_qimage, preview_qimage.rect())
    p.fillRect(base.rect(), QColor(0, 0, 0, 112))
    p.end()
    return base


def prepare_ocr_pass_display_images(passes):
    """Convert each preprocessed Lens 7 pass to a detached QImage off the UI thread."""
    prepared = []
    for source in passes or []:
        entry = dict(source)
        image = entry.pop("image", None)
        if image is not None:
            entry["display_qimage"] = pil_to_qimage(image)
        # NumPy arrays and PIL copies are no longer needed once the detached
        # display image has been made. OCR text/candidates and the image remain.
        entry.pop("array", None)
        prepared.append(entry)
    return prepared


def pil_rgba_to_qimage(image: Image.Image) -> QImage:
    rgba = image.convert("RGBA")
    return QImage(rgba.tobytes(), rgba.width, rgba.height, rgba.width * 4,
                  QImage.Format.Format_RGBA8888).copy()


def prepare_ocr_review_images(result, requested_at=None):
    """Create detached display/annotation QImages off the Qt event thread."""
    image = result["image"]
    rgb = image if image.mode == "RGB" else image.convert("RGB")
    raw = rgb.tobytes("raw", "RGB")
    result["prepared_base_qimage"] = QImage(
        raw, rgb.width, rgb.height, rgb.width * 3, QImage.Format.Format_RGB888
    ).copy()
    overlay = QImage(
        rgb.width, rgb.height, QImage.Format.Format_ARGB32_Premultiplied
    )
    overlay.fill(Qt.GlobalColor.transparent)
    result["prepared_overlay_qimage"] = overlay
    if requested_at is not None:
        result["capture_stage_started_at"] = float(requested_at)
    return result


class RegionCaptureOverlay(QWidget):
    """Instant per-monitor selector, optionally backed by a captured frame.

    The fast path shows a transparent live desktop overlay immediately. Windows
    excludes that top-level window from screen capture, while the MSS worker
    captures the real desktop in parallel. If the user finishes selecting
    before the frame is ready, the selection is held briefly and committed as
    soon as the native frame arrives. Older/unsupported capture environments
    use the original screenshot-first fallback.
    """
    captured = Signal(object)
    cancelled = Signal()

    def __init__(self, screen_spec, frame=None, parent=None, taskbar_entry=False,
                 live_preview=False, request_started_at=0.0):
        super().__init__(parent)
        frame = dict(frame or {})
        self._taskbar_entry = bool(taskbar_entry)
        self._screen_name = str(screen_spec.get("name") or frame.get("name") or "Monitor")
        self.setWindowTitle(f"KanjiLens Fusion · OCR Capture · {self._screen_name}")
        # A frameless snipping surface has no title bar; avoid generating an
        # application icon for every monitor in the latency-critical hotkey path.
        flags = Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint
        flags |= Qt.WindowType.Window if self._taskbar_entry else Qt.WindowType.Tool
        self.setWindowFlags(flags)
        self.setCursor(Qt.CursorShape.CrossCursor)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        self._live_preview = bool(live_preview and not frame.get("source_image"))
        if self._live_preview:
            self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
            self.setAttribute(Qt.WidgetAttribute.WA_NoSystemBackground, True)
            self.setAttribute(Qt.WidgetAttribute.WA_OpaquePaintEvent, False)
            self.setAutoFillBackground(False)
        else:
            self.setAttribute(Qt.WidgetAttribute.WA_OpaquePaintEvent, True)

        self._screen_spec = dict(screen_spec)
        self._screen_index = int(frame.get("screen_index", screen_spec.get("index", 0)))
        self._mss_index = int(frame.get("mss_index", self._screen_index + 1))
        logical_width = max(1, int(screen_spec.get("width") or frame.get("logical_size", (1, 1))[0]))
        logical_height = max(1, int(screen_spec.get("height") or frame.get("logical_size", (1, 1))[1]))
        ratio = max(0.5, float(screen_spec.get("device_pixel_ratio") or 1.0))
        self._pixel_w = int(frame.get("pixel_size", (round(logical_width * ratio), round(logical_height * ratio)))[0])
        self._pixel_h = int(frame.get("pixel_size", (round(logical_width * ratio), round(logical_height * ratio)))[1])
        self._source_image = frame.get("source_image")
        self._capture_warning = bool(frame.get("capture_warning", False))
        self._capture_backend = str(frame.get("capture_backend", "MSS virtual desktop"))
        self._sx = self._pixel_w / logical_width
        self._sy = self._pixel_h / logical_height
        self.setGeometry(QRect(int(screen_spec.get("x", 0)), int(screen_spec.get("y", 0)),
                               logical_width, logical_height))

        self._start = None
        self._end = None
        self._finished = False
        self._selection_locked = False
        self._pending_selection = False
        self._selection_note = ""
        self._snapshot_ready = self._source_image is not None
        self._preview = None
        self._composited_base = None
        self._capture_excluded = False
        self._request_started_at = float(request_started_at or 0.0)
        self._shown_at_perf = None
        self._first_paint_logged = False
        if self._snapshot_ready:
            self.set_frame(frame)

    def exclude_from_capture(self):
        """Ask DWM to omit this overlay from MSS screenshots (Windows 10 2004+)."""
        if os.name != "nt":
            return False
        try:
            from ctypes import wintypes
            user32 = ctypes.WinDLL("user32", use_last_error=True)
            user32.SetWindowDisplayAffinity.argtypes = [wintypes.HWND, wintypes.DWORD]
            user32.SetWindowDisplayAffinity.restype = wintypes.BOOL
            hwnd = int(self.winId())  # force creation of this top-level native window
            ctypes.set_last_error(0)
            ok = bool(user32.SetWindowDisplayAffinity(wintypes.HWND(hwnd), 0x11))
            if not ok:
                error = ctypes.get_last_error()
                kb._klog.warning("Could not exclude live OCR selector from desktop capture: hwnd=%s winerror=%s", hwnd, error)
                return False
            self._capture_excluded = True
            kb._klog.info("Live OCR selector excluded from MSS capture: screen=%s hwnd=%s", self._screen_name, hwnd)
            return True
        except Exception:
            kb._klog.warning("SetWindowDisplayAffinity unavailable for live OCR selector", exc_info=True)
            return False

    def set_frame(self, frame):
        """Attach the native capture and its ready-to-paint preview."""
        frame = dict(frame or {})
        source = frame.get("source_image")
        if source is None:
            raise RuntimeError(f"Capture frame is missing for {self._screen_name}")
        self._screen_index = int(frame.get("screen_index", self._screen_index))
        self._mss_index = int(frame.get("mss_index", self._mss_index))
        self._pixel_w, self._pixel_h = [int(v) for v in frame.get("pixel_size", source.size)]
        self._source_image = source
        self._capture_warning = bool(frame.get("capture_warning", False))
        self._capture_backend = str(frame.get("capture_backend", "MSS virtual desktop"))
        logical_width = max(1, int(self._screen_spec.get("width") or frame.get("logical_size", (self._pixel_w, self._pixel_h))[0]))
        logical_height = max(1, int(self._screen_spec.get("height") or frame.get("logical_size", (self._pixel_w, self._pixel_h))[1]))
        self._sx = self._pixel_w / logical_width
        self._sy = self._pixel_h / logical_height

        prepared = frame.get("preview_qimage")
        if isinstance(prepared, QImage) and not prepared.isNull():
            self._preview = QPixmap.fromImage(prepared)
        else:
            preview = frame.get("preview")
            self._preview = QPixmap.fromImage(pil_to_qimage(preview if preview is not None else source))
        if self._preview.isNull():
            raise RuntimeError(f"Could not build display preview: {self._screen_name}")
        composited = frame.get("composited_qimage")
        if isinstance(composited, QImage) and not composited.isNull():
            self._composited_base = QPixmap.fromImage(composited)
        else:
            self._composited_base = self._build_composited_base(logical_width, logical_height)
        self._snapshot_ready = True
        self.update()

    def _build_composited_base(self, width, height):
        base = QPixmap(max(1, int(width)), max(1, int(height)))
        p = QPainter(base)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, False)
        if self._preview is not None:
            p.drawPixmap(base.rect(), self._preview, self._preview.rect())
        p.fillRect(base.rect(), QColor(0, 0, 0, 112))
        p.end()
        return base

    def showEvent(self, event):
        super().showEvent(event)
        if self._shown_at_perf is None:
            self._shown_at_perf = time.perf_counter()

    def _selection_rect(self):
        if self._start is None or self._end is None:
            return QRect()
        return QRect(self._start, self._end).normalized().intersected(self.rect())

    def paintEvent(self, event):
        if not self._first_paint_logged:
            self._first_paint_logged = True
            if self._shown_at_perf is not None:
                now = time.perf_counter()
                kb._klog.info("OCR capture overlay first paint: screen=%s show_to_paint_ms=%.1f hotkey_to_first_paint_ms=%.1f live=%s",
                              self._screen_name, (now - self._shown_at_perf) * 1000.0,
                              (now - self._request_started_at) * 1000.0 if self._request_started_at else -1.0,
                              not self._snapshot_ready)
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, False)
        if self._snapshot_ready and self._composited_base is not None:
            p.drawPixmap(self.rect(), self._composited_base, self._composited_base.rect())
        else:
            # Transparent layered window: the actual desktop remains visible
            # beneath the selector; no screenshot is needed before interaction.
            p.fillRect(self.rect(), QColor(0, 0, 0, 112))
        r = self._selection_rect()
        if not r.isEmpty():
            if not self._snapshot_ready:
                # Cut a transparent hole through the dim wash so the target
                # remains at full brightness while the user drags.
                p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
                p.fillRect(r, Qt.GlobalColor.transparent)
                p.setCompositionMode(QPainter.CompositionMode.CompositionMode_SourceOver)
            p.fillRect(r, QColor(85, 214, 190, 26))
            p.setPen(QPen(QColor(C["accent"]), 2))
            p.drawRect(r.adjusted(0, 0, -1, -1))
        banner = QRect(12, 12, min(max(360, self.width() - 24), 680), 38)
        p.fillRect(banner, QColor(C["panel"]))
        p.setPen(QColor(C["fg"]))
        p.setFont(QFont("Segoe UI", 10))
        p.drawText(banner.adjusted(10, 0, -6, 0), Qt.AlignmentFlag.AlignVCenter,
                   f"{self._screen_name} · Drag to select text · Esc cancels all monitors")
        status_rect = QRect(12, max(12, self.height() - 52), min(max(360, self.width() - 24), 760), 38)
        p.fillRect(status_rect, QColor(C["panel"]))
        p.setPen(QColor(C["red"] if self._selection_note else C["fg"]))
        p.setFont(QFont("Segoe UI", 10))
        if self._selection_note:
            status_text = self._selection_note
        elif self._pending_selection:
            status_text = "Selection locked · finishing screen capture…"
        elif not r.isEmpty():
            px_w = max(0, round(r.width() * self._sx))
            px_h = max(0, round(r.height() * self._sy))
            if px_w < 120 or px_h < 48:
                status_text = f"Selection {px_w} × {px_h} px · small selection may reduce recognition accuracy, but will still be scanned"
            else:
                status_text = f"Selection {px_w} × {px_h} px · source pixels retained"
        else:
            status_text = "Tip: include the whole word or line, with a little space around the text."
        p.drawText(status_rect.adjusted(10, 0, -8, 0), Qt.AlignmentFlag.AlignVCenter, status_text)
        p.end()

    def _dirty_selection(self, old_end=None):
        current = self._selection_rect()
        status_rect = QRect(12, max(12, self.height() - 52), min(max(360, self.width() - 24), 760), 38)
        if old_end is None or self._start is None:
            self.update(current.adjusted(-3, -3, 3, 3) if not current.isEmpty() else self.rect())
            return
        old = QRect(self._start, old_end).normalized().intersected(self.rect())
        self.update(old.united(current).adjusted(-4, -4, 4, 4).united(status_rect))

    def mousePressEvent(self, event):
        if self._finished or self._selection_locked:
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self._selection_note = ""
            self._start = event.position().toPoint()
            self._end = self._start
            self.update()

    def mouseMoveEvent(self, event):
        if self._start is not None and not self._selection_locked:
            old_end = self._end
            self._end = event.position().toPoint()
            self._dirty_selection(old_end)

    def mouseReleaseEvent(self, event):
        if event.button() != Qt.MouseButton.LeftButton or self._start is None or self._selection_locked:
            return
        self._end = event.position().toPoint()
        rect = self._selection_rect()
        if rect.isEmpty():
            self._start = self._end = None
            self.update()
            return
        if not self._snapshot_ready:
            # Hold logical coordinates until the exact source-pixel ratio and
            # native monitor bitmap arrive from the parallel capture worker.
            self._pending_selection = True
            self._selection_locked = True
            self.setCursor(Qt.CursorShape.WaitCursor)
            self.update()
            return
        self._commit_selection(rect)

    def finish_pending_selection(self):
        if not self._pending_selection or not self._snapshot_ready or self._finished:
            return
        self._pending_selection = False
        self._selection_locked = False
        self.setCursor(Qt.CursorShape.CrossCursor)
        self._commit_selection(self._selection_rect())

    def _commit_selection(self, rect):
        x1 = max(0, min(self._pixel_w, round(rect.x() * self._sx)))
        y1 = max(0, min(self._pixel_h, round(rect.y() * self._sy)))
        x2 = max(0, min(self._pixel_w, round((rect.x() + rect.width()) * self._sx)))
        y2 = max(0, min(self._pixel_h, round((rect.y() + rect.height()) * self._sy)))
        if x2 <= x1 or y2 <= y1:
            self._selection_note = "Select a non-empty region around the text."
            self.update()
            return
        if (x2 - x1) < 8 or (y2 - y1) < 8:
            self._selection_note = (
                f"Selection is only {x2 - x1}×{y2 - y1} source pixels. "
                "Drag around the complete character or word (minimum 8×8 pixels)."
            )
            self.update()
            return
        self._finished = True
        self.hide()
        self.captured.emit({
            "screen_index": self._screen_index,
            "mss_index": self._mss_index,
            "screen_name": self._screen_name,
            "pixel_rect": (x1, y1, x2, y2),
            "source_image": self._source_image,
            "capture_warning": self._capture_warning,
            "capture_backend": self._capture_backend,
        })
        self.deleteLater()

    def keyPressEvent(self, event):
        if event.key() == Qt.Key.Key_Escape:
            self._finished = True
            self.hide()
            self.cancelled.emit()
            self.deleteLater()
        else:
            super().keyPressEvent(event)


class EditableScreenshotCanvas(QWidget):
    """Native-pixel editor with opaque annotations and bounded vector history.

    The source QImage and annotation layer use the original crop dimensions.
    Qt scales the original only for the current viewport; no reduced thumbnail is
    used as the source for drawing or rescanning. Zoom is controlled by the parent
    QScrollArea, allowing native-pixel inspection on high-resolution captures.
    """
    MAX_STROKES = 80
    MAX_POINTS_PER_STROKE = 4000
    MAX_TOTAL_POINTS = 30000

    def __init__(self, image: Image.Image, parent=None, preview: Image.Image | None = None,
                 prepared_base_qimage: QImage | None = None,
                 prepared_overlay_qimage: QImage | None = None):
        super().__init__(parent)
        self.setMouseTracking(True)
        self.setAttribute(Qt.WidgetAttribute.WA_OpaquePaintEvent, True)
        self._base = image if image.mode == "RGB" else image.convert("RGB")
        # Heavy source-image conversion and the transparent annotation layer are
        # prepared on the capture worker before this widget is constructed.
        # The fallback keeps this canvas compatible with non-capture callers.
        if isinstance(prepared_base_qimage, QImage) and not prepared_base_qimage.isNull():
            self._base_qimage = prepared_base_qimage
        else:
            self._base_qimage = pil_to_qimage(self._base)
        self._display_pil = self._base           # None when a prepared QImage is shown instead
        self._display_qimage = self._base_qimage
        self._display_serial = 0                 # changes whenever the shown picture changes (cache key)
        self._hq = None                       # (key, device-resolution QImage) once the sharp copy is ready
        self._hq_timer = QTimer(self)
        self._hq_timer.setSingleShot(True)
        self._hq_timer.setInterval(90)
        self._hq_timer.timeout.connect(self._build_hq)
        if isinstance(prepared_overlay_qimage, QImage) and not prepared_overlay_qimage.isNull():
            self._overlay_qimage = prepared_overlay_qimage
        else:
            self._overlay_qimage = QImage(
                self._base.width, self._base.height,
                QImage.Format.Format_ARGB32_Premultiplied
            )
            self._overlay_qimage.fill(Qt.GlobalColor.transparent)
        self._strokes = []
        self._redo_strokes = []
        self._active_stroke = None
        self._total_points = 0
        self._last_point = None
        self.tool = "Trace (dark)"
        self.brush_size = 9
        self._display_scale = 1.0
        self.set_display_scale(1.0)

    def set_display_image(self, image: Image.Image | None):
        """Change only the preview layer; source pixels and annotation coordinates stay intact."""
        self._display_pil = image if image is not None else self._base
        self._display_qimage = pil_to_qimage(self._display_pil)
        self._display_serial += 1
        self._hq = None
        self.update()

    def set_display_qimage(self, qimage: QImage):
        """Show a QImage prepared off-thread (an OCR filter pass) in place of the original."""
        self._display_pil = None
        self._display_qimage = qimage
        self._display_serial += 1
        self._hq = None
        self.update()

    def _display_source(self):
        if self._display_pil is not None:
            return self._display_pil
        rgb = self._display_qimage.convertToFormat(QImage.Format.Format_RGB888)
        return Image.frombuffer("RGB", (rgb.width(), rgb.height()), bytes(rgb.constBits()), "raw", "RGB", rgb.bytesPerLine(), 1)

    def set_display_scale(self, scale: float):
        """Resize the scroll-area child while preserving source-pixel coordinates."""
        scale = max(0.02, min(12.0, float(scale)))
        self._display_scale = scale
        # +2 leaves the 1 px frame that _target_rect trims, so 100% zoom maps source pixels 1:1 (no resampling blur).
        width = max(1, int(round(self._base.width * scale))) + 2
        height = max(1, int(round(self._base.height * scale))) + 2
        self.setFixedSize(width, height)
        self._hq = None
        self.update()

    def _hq_key(self, target):
        return (self._display_serial, target.width(), target.height(), round(self.devicePixelRatioF(), 2))

    def _build_hq(self):
        """Resample once, with Lanczos, to the exact device pixels the view needs.

        Qt's painter scaling is a plain bilinear lookup: shrinking a screenshot that way skips pixels
        (jagged strokes) and enlarging it blurs them. A Lanczos copy at screen resolution stays crisp.
        """
        target = self._target_rect()
        dpr = self.devicePixelRatioF()
        size = (max(1, round(target.width() * dpr)), max(1, round(target.height() * dpr)))
        if size == (self._display_qimage.width(), self._display_qimage.height()):
            self._hq = None
            return
        try:
            sharp = pil_to_qimage(self._display_source().resize(size, Image.Resampling.LANCZOS))
        except (ValueError, MemoryError):
            return
        sharp.setDevicePixelRatio(dpr)
        self._hq = (self._hq_key(target), sharp)
        self.update()

    def _target_rect(self):
        area = self.contentsRect().adjusted(1, 1, -1, -1)
        scale = min(area.width() / max(1, self._base.width),
                    area.height() / max(1, self._base.height))
        w = self._base.width * scale
        h = self._base.height * scale
        return QRect(round(area.center().x() - w / 2), round(area.center().y() - h / 2),
                     max(1, round(w)), max(1, round(h)))

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setOpacity(1.0)
        p.fillRect(self.rect(), QColor("#07101b"))
        # Use Qt's smooth transform at every zoom level. Disabling this above
        # 100% used nearest-neighbour scaling, which made Japanese glyphs appear
        # as large square pixel blocks. The original QImage remains untouched;
        # only the on-screen view is interpolated.
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, True)
        target = self._target_rect()
        # The fast bilinear draw is only a stand-in while the view is being resized; the Lanczos copy replaces it.
        if self._hq and self._hq[0] == self._hq_key(target):
            p.drawImage(target.topLeft(), self._hq[1])
        else:
            p.drawImage(target, self._display_qimage)
            if target.size() != self._display_qimage.size() and not self._hq_timer.isActive():
                self._hq_timer.start()
        p.drawImage(target, self._overlay_qimage)
        p.setPen(QPen(QColor(C["line"]), 1))
        p.drawRect(target.adjusted(0, 0, -1, -1))
        p.end()

    def _image_point(self, point):
        target = self._target_rect()
        if not target.contains(point):
            return None
        x = int((point.x() - target.x()) * self._base.width / max(1, target.width()))
        y = int((point.y() - target.y()) * self._base.height / max(1, target.height()))
        return (max(0, min(self._base.width - 1, x)),
                max(0, min(self._base.height - 1, y)))

    def _stroke_width(self):
        # Brush size is measured in visible canvas pixels and converted to
        # original-image pixels for this zoom level.
        target = self._target_rect()
        return max(1, round(self.brush_size * self._base.width / max(1, target.width())))

    @staticmethod
    def _stroke_color(tool):
        if tool in ("Trace (light)", "Mask (white)"):
            return QColor(255, 255, 255, 255)
        # Pure opaque black, not near-black. This is especially important for
        # masks over bright subtitle text.
        return QColor(0, 0, 0, 255)

    def _draw_segment(self, a, b, stroke=None):
        stroke = stroke or self._active_stroke
        if not stroke:
            return
        painter = QPainter(self._overlay_qimage)
        painter.setOpacity(1.0)
        # Masks are hard-edged, 100%-opaque fills, not soft translucent ink.
        # Trace keeps anti-aliasing for smoother handwritten corrections.
        # Pixel-editing tools should be opaque, not soft/gray from antialiased
        # edge coverage. In particular, masks must fully replace every covered pixel.
        painter.setRenderHint(QPainter.RenderHint.Antialiasing, False)
        if stroke["tool"] == "Erase edits":
            painter.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
            color = QColor(0, 0, 0, 255)
        else:
            painter.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
            color = self._stroke_color(stroke["tool"])
        pen = QPen(color, max(1, int(stroke["width"])), Qt.PenStyle.SolidLine,
                   Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        painter.setPen(pen)
        painter.setBrush(color)
        pa = QPointF(float(a[0]), float(a[1]))
        pb = QPointF(float(b[0]), float(b[1]))
        painter.drawLine(pa, pb)
        radius = max(0.5, float(stroke["width"]) / 2.0)
        painter.drawEllipse(pa, radius, radius)
        painter.drawEllipse(pb, radius, radius)
        painter.end()

    def _invalidate_stroke(self, a, b, source_width):
        target = self._target_rect()
        sx = target.width() / max(1, self._base.width)
        sy = target.height() / max(1, self._base.height)
        radius = max(4, int(source_width * sx / 2) + 3)
        x1 = round(target.x() + a[0] * sx); y1 = round(target.y() + a[1] * sy)
        x2 = round(target.x() + b[0] * sx); y2 = round(target.y() + b[1] * sy)
        dirty = QRect(min(x1, x2), min(y1, y2), abs(x2 - x1) + 1, abs(y2 - y1) + 1)
        self.update(dirty.adjusted(-radius, -radius, radius, radius))

    def mousePressEvent(self, event):
        if event.button() != Qt.MouseButton.LeftButton:
            return
        point = self._image_point(event.position().toPoint())
        if point is None:
            return
        self._active_stroke = {"tool": self.tool, "width": self._stroke_width(), "points": [point]}
        self._last_point = point
        self._draw_segment(point, point)
        self._invalidate_stroke(point, point, self._active_stroke["width"])

    def mouseMoveEvent(self, event):
        if self._active_stroke is None or self._last_point is None:
            return
        point = self._image_point(event.position().toPoint())
        if point is None:
            return
        last = self._last_point
        dx = point[0] - last[0]; dy = point[1] - last[1]
        if dx * dx + dy * dy < 2:
            return
        pts = self._active_stroke["points"]
        if len(pts) >= self.MAX_POINTS_PER_STROKE:
            pts[-1] = point
        else:
            pts.append(point)
            self._total_points += 1
        self._draw_segment(last, point)
        self._last_point = point
        self._invalidate_stroke(last, point, self._active_stroke["width"])

    def mouseReleaseEvent(self, event):
        if event.button() != Qt.MouseButton.LeftButton or self._active_stroke is None:
            return
        self._strokes.append(self._active_stroke)
        self._redo_strokes.clear()
        self._active_stroke = None
        self._last_point = None
        self._total_points = sum(len(s["points"]) for s in self._strokes)
        rebuild = False
        while self._strokes and (len(self._strokes) > self.MAX_STROKES or self._total_points > self.MAX_TOTAL_POINTS):
            if self._total_points > self.MAX_TOTAL_POINTS:
                longest = max(self._strokes, key=lambda item: len(item["points"]))
                pts = longest["points"]
                if len(pts) > 2:
                    thinned = pts[::2]
                    if thinned[-1] != pts[-1]:
                        thinned.append(pts[-1])
                    longest["points"] = thinned
                    self._total_points = sum(len(s["points"]) for s in self._strokes)
                    rebuild = True
                    continue
            self._strokes.pop(0)
            self._total_points = sum(len(s["points"]) for s in self._strokes)
            rebuild = True
        if rebuild:
            self._rebuild_overlay()

    def _paint_stroke_on_layer(self, layer, stroke):
        points = stroke.get("points") or []
        if not points:
            return
        painter = QPainter(layer)
        painter.setOpacity(1.0)
        # Pixel-editing tools should be opaque, not soft/gray from antialiased
        # edge coverage. In particular, masks must fully replace every covered pixel.
        painter.setRenderHint(QPainter.RenderHint.Antialiasing, False)
        if stroke["tool"] == "Erase edits":
            painter.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
            color = QColor(0, 0, 0, 255)
        else:
            painter.setCompositionMode(QPainter.CompositionMode.CompositionMode_Source)
            color = self._stroke_color(stroke["tool"])
        width = max(1, int(stroke["width"]))
        pen = QPen(color, width, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        painter.setPen(pen)
        painter.setBrush(color)
        path = QPainterPath(QPointF(float(points[0][0]), float(points[0][1])))
        for x, y in points[1:]:
            path.lineTo(float(x), float(y))
        painter.drawPath(path)
        radius = max(0.5, width / 2.0)
        painter.drawEllipse(QPointF(float(points[0][0]), float(points[0][1])), radius, radius)
        painter.drawEllipse(QPointF(float(points[-1][0]), float(points[-1][1])), radius, radius)
        painter.end()

    def _rebuild_overlay(self):
        # Only one full-resolution layer is retained; no second baked copy.
        self._overlay_qimage.fill(Qt.GlobalColor.transparent)
        for stroke in self._strokes:
            self._paint_stroke_on_layer(self._overlay_qimage, stroke)
        self.update()

    def undo(self):
        if self._active_stroke is not None:
            self._active_stroke = None
            self._last_point = None
        elif self._strokes:
            self._redo_strokes.append(self._strokes.pop())
            if len(self._redo_strokes) > self.MAX_STROKES:
                self._redo_strokes.pop(0)
        self._total_points = sum(len(s["points"]) for s in self._strokes)
        self._rebuild_overlay()

    def redo(self):
        if self._active_stroke is not None or not self._redo_strokes:
            return
        self._strokes.append(self._redo_strokes.pop())
        self._total_points = sum(len(s["points"]) for s in self._strokes)
        self._rebuild_overlay()

    def clear_edits(self):
        self._strokes.clear()
        self._redo_strokes.clear()
        self._active_stroke = None
        self._last_point = None
        self._total_points = 0
        self._overlay_qimage.fill(Qt.GlobalColor.transparent)
        self.update()

    def snapshot_edits(self):
        strokes = [{"tool": s["tool"], "width": int(s["width"]), "points": list(s["points"])}
                   for s in self._strokes]
        if self._active_stroke:
            strokes.append({"tool": self._active_stroke["tool"],
                            "width": int(self._active_stroke["width"]),
                            "points": list(self._active_stroke["points"])})
        return self._base, strokes

    def get_edited_image(self):
        # Compatibility only. UI actions should call snapshot_edits() and compose in a worker.
        return kb.ocr_compose_edits(self.snapshot_edits())

    def commit_edits(self):
        if self._active_stroke:
            self._strokes.append(self._active_stroke)
            self._active_stroke = None
        self._last_point = None
        self._total_points = sum(len(s["points"]) for s in self._strokes)
        self._rebuild_overlay()


def _html_escape(value):
    return str(value if value is not None else "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


def kanji_href(literal):
    # The character stays in the query: QUrl treats non-ASCII text right after // as a hostname.
    return "kanji://detail?literal=" + quote(str(literal or "")[:1], safe="")


def word_href(lookup, surface=""):
    href = "word://lookup?q=" + quote(str(lookup or "")[:80], safe="")
    return href + ("&s=" + quote(str(surface)[:80], safe="") if surface and surface != lookup else "")


def _marked(text, start, end, highlight, style):
    """Escaped text[start:end], with the part inside `highlight` (start, length) wrapped in a styled span."""
    if start >= end:
        return ""
    if not highlight:
        return _html_escape(text[start:end])
    h0, h1 = highlight[0], highlight[0] + highlight[1]
    points = sorted({start, end} | {p for p in (h0, h1) if start < p < end})
    out = []
    for lo, hi in zip(points, points[1:]):
        piece = _html_escape(text[lo:hi])
        out.append(f"<span style='{style}'>{piece}</span>" if h0 <= lo < h1 else piece)
    return "".join(out)


def linkify_japanese(text, highlight=None, highlight_style=""):
    """HTML for Japanese `text` in which every content word is a link (word://) that opens its
    details. Particles stay plain. `highlight` = (start, length) marks one span, e.g. the study word."""
    text = str(text or "")
    out, pos = [], 0
    for start, end, lookup in kb.sentence_link_spans(text):
        out.append(_marked(text, pos, start, highlight, highlight_style))
        out.append(f"<a href='{word_href(lookup, text[start:end])}' style='color:{C['blue']};text-decoration:none'>"
                   f"{_marked(text, start, end, highlight, highlight_style)}</a>")
        pos = end
    out.append(_marked(text, pos, len(text), highlight, highlight_style))
    return "".join(out)


def entry_senses(entry):
    senses = []
    for sense in entry.get("senses", []) or []:
        text = "; ".join(str(g) for g in (sense.get("glosses", []) or []) if g)
        if text:
            pos = ", ".join(str(p) for p in (sense.get("parts_of_speech", []) or []) if p)
            senses.append((text, pos))
    return senses


def entry_detail_html(entry, data, scale=1.0, header=True, recognized=""):
    """One document: headword, a highlighted DEFINITION block, examples, then a
    deliberately quiet kanji section. Shared by the Dictionary page (header=True)
    and the OCR result window (header=False: it shows the headword above the browser).
    `data` is None while examples/kanji are still loading."""
    def px(base):
        return max(9, int(round(base * float(scale))))
    esc, c = _html_escape, C
    jp = "font-family:Yu Gothic UI,Meiryo,sans-serif;"
    head = entry_headword(entry)
    reading = entry_reading(entry)
    out = []

    # -- headword + reading + a quiet source line
    if header:
        out.append(f"<div style='{jp}color:{c['accent']};font-size:{px(46)}px;font-weight:700'>{esc(head)}</div>")
        if reading and reading != head:
            out.append(f"<div style='{jp}color:{c['gold']};font-size:{px(22)}px;margin:2px 0 6px'>{esc(reading)}</div>")
    meta = []
    if entry.get("common"):
        meta.append(f"<span style='background-color:{c['accent_dark']};color:{c['accent']};font-weight:700'>&nbsp;COMMON&nbsp;</span>")
    source_text = str(entry.get("source") or "") or "Dictionary entry"
    source_html = esc(source_text)
    source_url = str(entry.get("source_url") or "")
    if source_url.startswith("https://"):
        source_html = f"<a href='{esc(source_url)}' style='color:{c['quiet']};text-decoration:none'>{source_html}</a>"
    meta.append(f"{source_html}")
    if recognized and recognized != head:
        meta.append(f"recognized as {esc(recognized)}")
    out.append(f"<div style='color:{c['quiet']};font-size:{px(13)}px;margin:0 0 10px'>{' &nbsp;·&nbsp; '.join(meta)}</div>")

    # -- DEFINITION: the part the eye should land on
    senses = entry_senses(entry)
    bar_w = max(5, px(6))
    pad = px(18)
    multi = len(senses) > 1
    rows = []
    label_span = 2 if multi else 1
    rows.append(
        f"<tr><td width='{bar_w}' bgcolor='{c['accent']}' rowspan='{len(senses) + 1 if senses else 2}'></td>"
        f"<td bgcolor='#133a40' colspan='{label_span}' style='padding:{px(15)}px {pad}px {px(2)}px {pad}px'>"
        f"<span style='color:{c['accent']};font-size:{px(13)}px;font-weight:700;letter-spacing:2px'>DEFINITION</span></td></tr>")
    if senses:
        for number, (text, pos) in enumerate(senses, 1):
            primary = number == 1
            size = px(25) if primary else px(18)
            color = "#ffffff" if primary else "#cddceb"
            weight = 600 if primary else 400
            bottom = px(16) if primary else px(8)
            if number == len(senses):
                bottom = px(16)
            cell = (f"<div style='color:{color};font-size:{size}px;font-weight:{weight}'>{esc(text)}</div>")
            if pos:
                cell += f"<div style='color:{c['muted']};font-size:{px(13)}px;margin-top:2px'>{esc(pos)}</div>"
            if multi:
                num_color = c['accent'] if primary else c['quiet']
                rows.append(
                    f"<tr><td bgcolor='#133a40' width='{px(40)}' valign='top' style='padding:{px(4 if primary else 2)}px 0 {bottom}px {pad}px'>"
                    f"<span style='color:{num_color};font-size:{px(16)}px;font-weight:700'>{number}</span></td>"
                    f"<td bgcolor='#133a40' valign='top' style='padding:{px(4 if primary else 2)}px {pad}px {bottom}px 0'>{cell}</td></tr>")
            else:
                rows.append(
                    f"<tr><td bgcolor='#133a40' valign='top' style='padding:{px(4)}px {pad}px {bottom}px {pad}px'>{cell}</td></tr>")
    else:
        rows.append(
            f"<tr><td bgcolor='#133a40' style='padding:{px(6)}px {pad}px {px(16)}px {pad}px'>"
            f"<span style='color:{c['muted']};font-size:{px(16)}px'>No gloss text is available for this entry.</span></td></tr>")
    out.append("<table width='100%' cellspacing='0' cellpadding='0' style='margin:6px 0 4px'>" + "".join(rows) + "</table>")

    # -- examples (secondary)
    if data is None:
        out.append(f"<div style='color:{c['quiet']};font-size:{px(13)}px;margin:18px 0 0'>Loading examples…</div>")
    else:
        examples = data.get("examples", []) or []
        if examples:
            out.append(f"<div style='color:{c['blue']};font-size:{px(13)}px;font-weight:700;letter-spacing:1px;margin:22px 0 4px'>EXAMPLE SENTENCES <span style='color:{c['quiet']};font-weight:400;letter-spacing:0'>&nbsp;· click any word</span></div>")
            for ex in examples:
                out.append(
                    f"<div style='margin:{px(9)}px 0 {px(12)}px'><span style='{jp}font-size:{px(22)}px;color:{c['fg']}'>{linkify_japanese(ex.get('japanese', ''))}</span><br>"
                    f"<span style='color:{c['muted']};font-size:{px(16)}px'>{esc(ex.get('english', ''))}</span></div>")

    # -- kanji details: small, grey, collapsible
    kanji_chars = list(dict.fromkeys(ch for ch in head if "一" <= ch <= "鿿"))
    if kanji_chars:
        show = bool(kb.get_setting("dict_show_kanji_breakdown", True))
        toggle = f"<a href='toggle://kanji' style='color:{c['quiet']};text-decoration:underline'>{'hide' if show else 'show'}</a>"
        out.append(f"<hr style='border:0;border-top:1px solid {c['line']};margin:20px 0 6px'>")
        out.append(f"<div style='color:{c['quiet']};font-size:{px(12)}px;font-weight:700;letter-spacing:1px;margin:6px 0 4px'>KANJI IN THIS WORD &nbsp;&nbsp;<span style='font-weight:400;letter-spacing:0'>{toggle}</span></div>")
        if show:
            breakdown = (data or {}).get("breakdown", []) if data is not None else None
            if breakdown is None:
                chips = " &nbsp; ".join(f"<a href='{kanji_href(ch)}' style='color:{c['blue']};font-size:{px(17)}px;text-decoration:none'>{ch}</a>" for ch in kanji_chars)
                out.append(f"<div style='{jp}margin:2px 0'>{chips}</div>")
            elif not breakdown:
                out.append(f"<div style='color:{c['quiet']};font-size:{px(13)}px'>No extra kanji information is available offline.</div>")
            else:
                krows = []
                for ch in breakdown[:8]:
                    literal = esc(ch.get("literal", ""))
                    meaning = esc(ch.get("meaning", "") or "Meaning not available")
                    reads = "、".join((ch.get("on_readings") or []) + (ch.get("kun_readings") or []))
                    bits = []
                    if reads:
                        bits.append(esc(reads))
                    if ch.get("stroke_count"):
                        bits.append(f"{ch['stroke_count']} strokes")
                    if ch.get("grade") is not None:
                        bits.append(f"grade {ch['grade']}")
                    sub_line = f"<br><span style='color:{c['quiet']};font-size:{px(13)}px'>{' · '.join(bits)}</span>" if bits else ""
                    common = ch.get("common_words") or []
                    if common:
                        sub_line += f"<br><span style='color:{c['quiet']};font-size:{px(12)}px'>Related: {esc(' · '.join(x.get('term', '') for x in common[:4]))}</span>"
                    krows.append(
                        f"<tr><td width='{px(36)}' valign='top' style='padding:{px(3)}px 0'><a href='{kanji_href(literal)}' style='{jp}color:{c['blue']};font-size:{px(20)}px;text-decoration:none'>{literal}</a></td>"
                        f"<td valign='top' style='padding:{px(4)}px 0'><span style='color:{c['muted']};font-size:{px(15)}px'>{meaning}</span>{sub_line}</td></tr>")
                out.append(f"<table cellspacing='0' cellpadding='0' width='100%'>{''.join(krows)}</table>")
                out.append(f"<div style='color:{c['quiet']};font-size:{px(12)}px;margin-top:2px'>Click a character for its full page.</div>")
    out.append(f"<div style='color:{c['quiet']};font-size:{px(11)}px;margin-top:14px'>Entry ID {esc(entry.get('id', ''))}</div>")
    return "".join(out)


def force_window_foreground(widget):
    """Best effort: make a top-level Qt window the foreground window with keyboard focus.
    Windows refuses SetForegroundWindow from a background process, so for a moment we
    attach to the input queue of the window that is in front (the usual workaround)."""
    if os.name != "nt":
        return False
    try:
        from ctypes import wintypes
        user32 = ctypes.WinDLL("user32", use_last_error=True)
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        user32.GetForegroundWindow.restype = wintypes.HWND
        user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
        user32.GetWindowThreadProcessId.restype = wintypes.DWORD
        user32.AttachThreadInput.argtypes = [wintypes.DWORD, wintypes.DWORD, wintypes.BOOL]
        user32.AttachThreadInput.restype = wintypes.BOOL
        user32.SetForegroundWindow.argtypes = [wintypes.HWND]
        user32.SetForegroundWindow.restype = wintypes.BOOL
        user32.BringWindowToTop.argtypes = [wintypes.HWND]
        user32.keybd_event.argtypes = [wintypes.BYTE, wintypes.BYTE, wintypes.DWORD, ctypes.c_size_t]
        user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
        user32.IsIconic.argtypes = [wintypes.HWND]
        kernel32.GetCurrentThreadId.restype = wintypes.DWORD
        hwnd = wintypes.HWND(int(widget.winId()))
        if user32.IsIconic(hwnd):
            user32.ShowWindow(hwnd, 9)  # SW_RESTORE
        front = user32.GetForegroundWindow()
        if front and int(front) == int(hwnd.value or 0):
            return True
        front_thread = user32.GetWindowThreadProcessId(front, None) if front else 0
        this_thread = kernel32.GetCurrentThreadId()
        attached = False
        if front_thread and front_thread != this_thread:
            attached = bool(user32.AttachThreadInput(front_thread, this_thread, True))
        try:
            user32.BringWindowToTop(hwnd)
            user32.SetForegroundWindow(hwnd)
            now_front = user32.GetForegroundWindow()
            if not now_front or int(now_front) != int(hwnd.value or 0):
                # Last resort: a synthetic Alt tap counts as user input, which lifts
                # Windows' foreground lock for this process.
                user32.keybd_event(0x12, 0, 0, 0)
                user32.keybd_event(0x12, 0, 2, 0)
                user32.SetForegroundWindow(hwnd)
        finally:
            if attached:
                user32.AttachThreadInput(front_thread, this_thread, False)
        now_front = user32.GetForegroundWindow()
        return bool(now_front and int(now_front) == int(hwnd.value or 0))
    except Exception:
        kb._klog.debug("force_window_foreground failed", exc_info=True)
        return False


class ToggleSwitch(QAbstractButton):
    """A small on/off switch (checkable button) used by the Settings page."""

    def __init__(self, checked=False, parent=None):
        super().__init__(parent)
        self.setCheckable(True)
        self.setChecked(bool(checked))
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFixedSize(46, 26)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)

    def sizeHint(self):
        return QSize(46, 26)

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        on = self.isChecked()
        enabled = self.isEnabled()
        track = QColor(C["accent"] if on else "#2a4259")
        if not enabled:
            track = QColor("#223244")
        p.setPen(QPen(QColor("#7ee8d4"), 1.5) if self.hasFocus() else Qt.PenStyle.NoPen)
        p.setBrush(track)
        rect = QRectF(1.0, 1.0, self.width() - 2.0, self.height() - 2.0)
        p.drawRoundedRect(rect, rect.height() / 2, rect.height() / 2)
        knob_d = rect.height() - 6.0
        x = rect.right() - knob_d - 3.0 if on else rect.left() + 3.0
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#06221f" if on else "#cfdcea") if enabled else QColor("#6d7f93"))
        p.drawEllipse(QRectF(x, rect.top() + 3.0, knob_d, knob_d))
        p.end()


class ResultRowDelegate(QStyledItemDelegate):
    """Dictionary result rows with a clear hierarchy: headword, reading, then meaning."""
    ROLE = Qt.ItemDataRole.UserRole + 1

    def __init__(self, parent, px):
        super().__init__(parent)
        self._px = px

    def _fonts(self):
        def font(families, px, weight=None):
            f = QFont()
            f.setFamilies(families)
            f.setPixelSize(px)
            f.setStyleStrategy(QFont.StyleStrategy.PreferAntialias | QFont.StyleStrategy.PreferQuality)
            if weight is not None:
                f.setWeight(weight)
            return f
        jp, ui = ["Yu Gothic UI", "Meiryo UI", "Meiryo"], ["Segoe UI", "Yu Gothic UI", "Meiryo UI"]
        return (font(jp, self._px(25), QFont.Weight.Bold), font(jp, self._px(17)),
                font(ui, self._px(17)), font(ui, max(10, self._px(11)), QFont.Weight.Bold))

    def sizeHint(self, option, index):
        head, _reading, meaning, _source = self._fonts()
        height = QFontMetrics(head).height() + QFontMetrics(meaning).height() + 26
        return QSize(max(120, option.rect.width()), height)

    def paint(self, painter, option, index):
        info = index.data(self.ROLE) or ("", "", "", "")
        head_text, reading_text, meaning_text, source_text = info[:4]
        dim = len(info) > 4 and bool(info[4])
        head_f, read_f, mean_f, src_f = self._fonts()
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        selected = bool(option.state & QStyle.StateFlag.State_Selected)
        hover = bool(option.state & QStyle.StateFlag.State_MouseOver)
        rect = QRectF(option.rect).adjusted(1.0, 2.0, -1.0, -2.0)
        fill = C["accent_dark"] if selected else (C["panel3"] if hover else C["panel2"])
        painter.setPen(QPen(QColor("#2f7f78"), 1) if selected else Qt.PenStyle.NoPen)
        painter.setBrush(QColor(fill))
        painter.drawRoundedRect(rect, 9, 9)
        if selected:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(C["accent"]))
            painter.drawRoundedRect(QRectF(rect.left() + 1, rect.top() + 9, 3.5, rect.height() - 18), 1.7, 1.7)
        inner = rect.adjusted(16.0, 8.0, -12.0, -8.0)
        left, width = int(inner.left()), int(inner.width())
        fm_head, fm_read, fm_mean, fm_src = (QFontMetrics(f) for f in (head_f, read_f, mean_f, src_f))
        line1_h = fm_head.height()
        top = int(inner.top())
        # source tag, right aligned on the first line
        src_w = 0
        if source_text:
            tag = fm_src.elidedText(str(source_text).upper(), Qt.TextElideMode.ElideRight, int(width * 0.28))
            src_w = fm_src.horizontalAdvance(tag)
            painter.setFont(src_f)
            painter.setPen(QColor(C["quiet"]))
            painter.drawText(left + width - src_w, top, src_w, line1_h,
                             int(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter), tag)
        avail = width - src_w - (10 if src_w else 0)
        head_shown = fm_head.elidedText(str(head_text), Qt.TextElideMode.ElideRight, max(40, int(avail * 0.62)))
        head_w = fm_head.horizontalAdvance(head_shown)
        painter.setFont(head_f)
        painter.setPen(QColor(C["accent"] if selected else (C["muted"] if dim else C["fg"])))
        painter.drawText(left, top, head_w + 2, line1_h, int(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter), head_shown)
        read_x = left + head_w + 14
        read_w = avail - head_w - 14
        if reading_text and reading_text != head_text and read_w > 24:
            shown = fm_read.elidedText(str(reading_text), Qt.TextElideMode.ElideRight, read_w)
            painter.setFont(read_f)
            painter.setPen(QColor(C["gold"]))
            painter.drawText(read_x, top, read_w, line1_h, int(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter), shown)
        meaning_shown = fm_mean.elidedText(str(meaning_text), Qt.TextElideMode.ElideRight, width)
        painter.setFont(mean_f)
        painter.setPen(QColor(C["quiet"] if dim else ("#d9e6f2" if selected else C["muted"])))
        painter.drawText(left, top + line1_h + 4, width, fm_mean.height(),
                         int(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter), meaning_shown)
        painter.restore()


class DictionaryPage(QWidget):
    def __init__(self, main):
        super().__init__()
        self.main = main
        self._query_seq = 0
        self._last_submitted_query = None
        self._detail_seq = 0
        self.current_entry = None
        self._extra = None          # breakdown/examples for the open entry (None while loading)
        self._scale = kb.dictionary_text_scale()
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(14)
        root.addWidget(make_heading("Dictionary", "Jitendex + Jisho with a broader Wiktionary supplement with English glosses"))

        search_card = card(name="surface")
        sc = QHBoxLayout(search_card)
        sc.setContentsMargins(14, 12, 14, 12)
        self.search_input = QLineEdit()
        self.search_input.setPlaceholderText("Search Japanese, kana, kanji, or an English gloss…")
        self.search_input.setClearButtonEnabled(True)
        self.search_input.setMinimumHeight(50)
        self.search_btn = make_button("Search", True)
        self.search_btn.setMinimumWidth(100)
        self.search_btn.setMinimumHeight(44)
        # Handwriting input: opens the on-screen Draw pad, which types the chosen
        # kanji into this box. NoFocus keeps the text cursor here when clicked.
        self.draw_btn = make_button("✎ Draw")
        self.draw_btn.setMinimumWidth(92)
        self.draw_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.draw_btn.setToolTip("Draw a kanji with the mouse instead of typing it · Ctrl+Shift+D")
        # Quick text-size buttons: the same setting as Settings > Dictionary.
        self.smaller_btn = make_button("A\u2212")
        self.larger_btn = make_button("A\uff0b")
        for button, tip in ((self.smaller_btn, "Smaller dictionary text"), (self.larger_btn, "Larger dictionary text")):
            button.setFixedWidth(46)
            button.setMinimumHeight(44)
            button.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            button.setToolTip(tip)
        self.draw_btn.setMinimumHeight(44)
        sc.addWidget(self.search_input, 1)
        sc.addWidget(self.draw_btn)
        sc.addWidget(self.search_btn)
        sc.addSpacing(6)
        sc.addWidget(self.smaller_btn)
        sc.addWidget(self.larger_btn)
        root.addWidget(search_card)

        splitter = QSplitter(Qt.Orientation.Horizontal)
        splitter.setChildrenCollapsible(False)
        left = card(name="surface")
        ll = QVBoxLayout(left)
        ll.setContentsMargins(14, 13, 14, 14)
        title = QLabel("MATCHES")
        title.setObjectName("eyebrow")
        self.result_count = QLabel("Ready")
        self.result_count.setObjectName("subtleLabel")
        top = QHBoxLayout()
        top.addWidget(title)
        top.addStretch(1)
        top.addWidget(self.result_count)
        ll.addLayout(top)
        self.results = QListWidget()
        self.results.setSpacing(2)
        self.results.setMouseTracking(True)
        self.results.setItemDelegate(ResultRowDelegate(self.results, self._px))
        self.results.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.results.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.results.customContextMenuRequested.connect(self._show_results_context_menu)
        ll.addWidget(self.results, 1)
        right = card(name="surface")
        rl = QVBoxLayout(right)
        rl.setContentsMargins(20, 18, 20, 18)
        self.detail = QTextBrowser()
        self.detail.setObjectName("detailBrowser")
        self.detail.setOpenExternalLinks(False)
        self.detail.setOpenLinks(False)
        self.detail.anchorClicked.connect(self._on_detail_anchor)
        self.detail.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.detail.customContextMenuRequested.connect(self._show_detail_context_menu)
        self.detail.setPlaceholderText("Select a result to inspect readings, meanings, kanji, and examples.")
        rl.addWidget(self.detail, 1)
        action_row = QHBoxLayout()
        self.copy_btn = make_button("Copy headword")
        self.save_list_combo = QComboBox()
        self.save_list_combo.setMinimumWidth(190)
        self.save_list_combo.setMinimumHeight(38)
        self.save_list_combo.setToolTip("Destination for the next saved word. Your last choice is remembered.")
        self.main.register_list_target_combo(self.save_list_combo)
        self.save_btn = make_button("＋ Add to list", True)
        self.copy_btn.clicked.connect(self.copy_headword)
        self.save_btn.clicked.connect(self.add_current)
        action_row.addWidget(self.copy_btn)
        action_row.addStretch(1)
        action_row.addWidget(QLabel("Save to"))
        action_row.addWidget(self.save_list_combo)
        action_row.addWidget(self.save_btn)
        rl.addLayout(action_row)
        splitter.addWidget(left)
        splitter.addWidget(right)
        splitter.setSizes([400, 700])
        root.addWidget(splitter, 1)

        self._debounce = QTimer(self)
        self._debounce.setSingleShot(True)
        self._debounce.setInterval(400)
        self._debounce.timeout.connect(self.search)
        self.search_input.textChanged.connect(lambda _t: self._debounce.start())
        self.search_input.returnPressed.connect(self.search)
        self.search_btn.clicked.connect(self.search)
        self.draw_btn.clicked.connect(lambda _checked=False: self.main.toggle_draw_pad())
        self.smaller_btn.clicked.connect(lambda _checked=False: self.step_text_scale(-1))
        self.larger_btn.clicked.connect(lambda _checked=False: self.step_text_scale(1))
        self.results.itemClicked.connect(self._on_result_clicked)
        self._apply_text_scale(rerender=False)
        self._show_empty("Search to see results.")

    # ---- text size -----------------------------------------------------------
    TEXT_SCALES = (90, 100, 115, 130, 150)

    def _px(self, base):
        return max(9, int(round(base * self._scale)))

    def set_text_scale(self, percent):
        try:
            percent = int(percent)
        except (TypeError, ValueError):
            return
        kb.set_setting("dictionary_text_scale", percent)
        self._apply_text_scale()

    def step_text_scale(self, direction):
        current = int(round(self._scale * 100))
        scales = list(self.TEXT_SCALES)
        index = min(range(len(scales)), key=lambda i: abs(scales[i] - current))
        index = max(0, min(len(scales) - 1, index + int(direction)))
        self.set_text_scale(scales[index])
        self.main.set_status(f"Dictionary text size {scales[index]}%")

    def _apply_text_scale(self, rerender=True):
        self._scale = kb.dictionary_text_scale()
        self.search_input.setStyleSheet(f"QLineEdit {{ font-size: {self._px(18)}px; }}")
        self.result_count.setStyleSheet(f"font-size: {self._px(12)}px;")
        self.results.scheduleDelayedItemsLayout()
        self.results.viewport().update()
        if rerender and self.current_entry:
            self._render_detail(keep_scroll=True)

    def refresh_detail(self):
        """Re-draw the open entry (used when a dictionary display setting changes)."""
        if self.current_entry:
            self._render_detail(keep_scroll=True)

    def _show_empty(self, message):
        self.detail.setHtml(f"<div style='color:{C['muted']};padding:30px 8px;font-size:{self._px(17)}px'>{message}</div>")

    def search_for(self, query):
        self.search_input.setText(query or "")
        self.search_input.setFocus()
        self.search()

    def search(self):
        self._debounce.stop()
        query = self.search_input.text().strip()
        if query and not self.main._database_is_ready:
            self.result_count.setText("Preparing local database…")
            self.main.set_status("Opening the local database; dictionary search will start automatically")
            QTimer.singleShot(180, self.search)
            return
        if query == self._last_submitted_query and query:
            return
        self._last_submitted_query = query
        self._query_seq += 1
        seq = self._query_seq
        if not query:
            self.results.clear()
            self.result_count.setText("0 results")
            self._show_empty("Enter a word or English meaning above.")
            return
        self.result_count.setText("Searching…")
        self.main.set_status(f"Searching for {query!r}…")

        def work():
            kb.db_push_history(query)
            return kb.jm_search(query, limit=80)

        self.main.submit_task(f"dictionary-search-{seq}", work,
                              lambda entries, s=seq, q=query: self._show_results(s, q, entries),
                              lambda error, s=seq: self._search_error(s, error))

    def _search_error(self, seq, error):
        if seq != self._query_seq:
            return
        self.result_count.setText("Search failed")
        self._show_empty("Search failed. Open Settings → Logs for the traceback.")

    def _show_results(self, seq, query, entries):
        if seq != self._query_seq:
            return  # Ignore stale results from a fast series of keypresses.
        self.results.clear()
        for entry in entries:
            head = entry_headword(entry) or query
            reading = entry_reading(entry)
            meaning = entry_meaning(entry, 2)
            source = str(entry.get("source") or "")
            item = QListWidgetItem(f"{head}   {reading}   {meaning}")
            item.setData(Qt.ItemDataRole.UserRole, entry)
            item.setData(ResultRowDelegate.ROLE, (head, reading, meaning, source))
            item.setToolTip(f"{head} · {reading}\n{entry_meaning(entry, 6)}\nSource: {source or 'Unknown'}")
            self.results.addItem(item)
        self.result_count.setText(f"{len(entries)} result{'s' if len(entries) != 1 else ''}")
        self.main.set_status(f"Dictionary search complete · {len(entries)} results")
        if entries:
            self.results.setCurrentRow(0)
            self._show_entry(entries[0])
        else:
            self._show_empty(
                f"No dictionary match for <b>{self._escape(query)}</b>. "
                "Check the spelling or network connection. Online lookup can be switched off in Settings; "
                "your own word lists and cached results remain available.")

    @staticmethod
    def _escape(value):
        return str(value).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")

    def _on_result_clicked(self, item):
        entry = item.data(Qt.ItemDataRole.UserRole)
        if entry:
            self._show_entry(entry)

    def _show_entry(self, entry):
        self.current_entry = entry
        self.main.current_entry = entry
        self._extra = None
        seq = self._detail_seq = self._detail_seq + 1
        head = entry_headword(entry)
        self._render_detail()

        def work():
            return {"breakdown": kb.kanji_breakdown(head), "examples": kb.tatoeba_search(head, limit=3)}

        self.main.submit_task(f"dictionary-detail-{seq}", work,
                              lambda data, s=seq, h=head: self._append_extra(s, h, data),
                              lambda _error, s=seq: self._append_extra(s, head, {"breakdown": [], "examples": []}))

    def _append_extra(self, seq, head, data):
        if seq != self._detail_seq or not self.current_entry:
            return
        self._extra = data or {"breakdown": [], "examples": []}
        self._render_detail(keep_scroll=True)

    def _render_detail(self, keep_scroll=False):
        if not self.current_entry:
            return
        bar = self.detail.verticalScrollBar()
        position = bar.value() if keep_scroll else 0
        self.detail.setHtml(self._detail_html())
        if keep_scroll and position:
            QTimer.singleShot(0, lambda: bar.setValue(position))

    def _senses(self, entry):
        return entry_senses(entry)

    def _detail_html(self):
        return entry_detail_html(self.current_entry, self._extra, self._scale)

    def _on_detail_anchor(self, url):
        parsed = url if isinstance(url, QUrl) else QUrl(str(url))
        if parsed.scheme().lower() == "toggle":
            kb.set_setting("dict_show_kanji_breakdown", not bool(kb.get_setting("dict_show_kanji_breakdown", True)))
            self.refresh_detail()
        else:
            self.main.open_text_link(parsed)

    def _show_results_context_menu(self, pos):
        item = self.results.itemAt(pos)
        if not item:
            return
        self.results.setCurrentItem(item)
        entry = item.data(Qt.ItemDataRole.UserRole)
        if not entry:
            return
        menu = QMenu(self)
        menu.addAction("Open word details", lambda: self._show_entry(entry))
        menu.addAction("Copy headword", lambda: QApplication.clipboard().setText(entry_headword(entry)))
        menu.addAction("Copy reading", lambda: QApplication.clipboard().setText(entry_reading(entry)))
        menu.addAction(f"＋ Save to {self.main.list_name_for_id(self.save_list_combo.currentData())}", lambda e=entry: self.main.add_entry_to_selected_list(e, self.save_list_combo.currentData()))
        menu.addAction("Speak Japanese", lambda: kb.speak(entry_headword(entry)))
        menu.exec(self.results.mapToGlobal(pos))

    def _show_detail_context_menu(self, pos):
        menu = QMenu(self)
        selected = self.detail.textCursor().selectedText()
        if selected:
            menu.addAction("Copy selected text", lambda: QApplication.clipboard().setText(selected))
        url = self.detail.anchorAt(pos)
        if url.startswith("kanji://"):
            menu.addAction("Open individual kanji details", lambda: self.main.open_text_link(QUrl(url)))
        elif url.startswith("word://"):
            menu.addAction("Open word details", lambda: self.main.open_text_link(QUrl(url)))
        elif url.startswith(("http://", "https://")):
            menu.addAction("Open dictionary source", lambda: self._on_detail_anchor(QUrl(url)))
        if self.current_entry:
            menu.addAction("Copy headword", self.copy_headword)
            menu.addAction(f"Save headword to {self.main.list_name_for_id(self.save_list_combo.currentData())}", self.add_current)
        if menu.isEmpty():
            return
        menu.exec(self.detail.mapToGlobal(pos))

    def copy_headword(self):
        if self.current_entry:
            QApplication.clipboard().setText(entry_headword(self.current_entry))
            self.main.set_status("Headword copied to clipboard")

    def add_current(self):
        entry = self.current_entry
        if not entry:
            QMessageBox.information(self, "Select a word", "Choose a dictionary result first.")
            return
        self.main.add_entry_to_selected_list(entry, self.save_list_combo.currentData())


class WordListsPage(QWidget):
    def __init__(self, main):
        super().__init__()
        self.main = main
        self._words_seq = 0
        self._lists_seq = 0
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(14)
        root.addWidget(make_heading("Word Lists", "Keep vocabulary organized locally and export it when you need it."))
        toolbar = card(name="surface")
        tl = QVBoxLayout(toolbar)
        tl.setContentsMargins(16, 14, 16, 14)
        tl.setSpacing(10)
        title_row = QHBoxLayout()
        title_col = QVBoxLayout()
        self.active_list_title = QLabel("Your vocabulary collections")
        self.active_list_title.setObjectName("listHeroTitle")
        self.active_list_meta = QLabel("Choose a collection to browse words, notes, examples and study cards.")
        self.active_list_meta.setObjectName("subtleLabel")
        self.active_list_meta.setWordWrap(True)
        title_col.addWidget(self.active_list_title)
        title_col.addWidget(self.active_list_meta)
        title_row.addLayout(title_col, 1)
        self.add_list_btn = make_button("＋ New list", True)
        self.rename_btn = make_button("Rename")
        self.delete_list_btn = make_button("Delete list")
        self.export_btn = make_button("Export CSV")
        title_row.addWidget(self.add_list_btn)
        title_row.addWidget(self.rename_btn)
        title_row.addWidget(self.delete_list_btn)
        title_row.addWidget(self.export_btn)
        tl.addLayout(title_row)
        pick_row = QHBoxLayout()
        active_label = QLabel("OPEN COLLECTION")
        active_label.setObjectName("eyebrow")
        self.list_combo = QComboBox()
        self.list_combo.setMinimumWidth(300)
        self.list_combo.setMinimumHeight(40)
        self.list_combo.setToolTip("The collection currently displayed below.")
        pick_row.addWidget(active_label)
        pick_row.addWidget(self.list_combo, 1)
        pick_row.addStretch(1)
        tl.addLayout(pick_row)
        root.addWidget(toolbar)
        self.table = QTableWidget(0, 6)
        self.table.setHorizontalHeaderLabels(["Japanese", "Reading", "Meaning", "Example sentence", "Notes", "Added"])
        self._sort_column = 5
        self._sort_order = Qt.SortOrder.DescendingOrder
        self.table.setAlternatingRowColors(True)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.setWordWrap(False)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._show_word_context_menu)
        self.table.verticalHeader().setVisible(False)
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Interactive)
        self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.Interactive)
        self.table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.Interactive)
        self.table.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(4, QHeaderView.ResizeMode.Interactive)
        self.table.horizontalHeader().setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        self.table.setColumnWidth(0, 150)
        self.table.setColumnWidth(1, 140)
        self.table.setColumnWidth(2, 190)
        self.table.setColumnWidth(3, 390)
        self.table.setColumnWidth(4, 150)
        self.table.setColumnWidth(5, 178)
        self.table.horizontalHeader().setSortIndicator(self._sort_column, self._sort_order)
        self.table.horizontalHeader().sortIndicatorChanged.connect(self._sort_indicator_changed)
        self.table.setSortingEnabled(True)
        self.table.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.table.setHorizontalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        root.addWidget(self.table, 1)
        bottom = QHBoxLayout()
        self.count = QLabel("0 words · Ctrl-click or Shift-click to select multiple")
        self.count.setObjectName("subtleLabel")
        bottom.addWidget(self.count); bottom.addStretch(1)
        root.addLayout(bottom)
        add_current_row = QHBoxLayout()
        add_current_row.addWidget(QLabel("Save current dictionary match to"))
        self.add_selected_combo = QComboBox()
        self.add_selected_combo.setMinimumWidth(190)
        self.add_selected_combo.setMinimumHeight(38)
        self.main.register_list_target_combo(self.add_selected_combo)
        self.add_selected_btn = make_button("＋ Add dictionary word", True)
        add_current_row.addWidget(self.add_selected_combo, 1)
        add_current_row.addWidget(self.add_selected_btn)
        root.addLayout(add_current_row)
        self.edit_word_btn = make_button("Edit / Notes")
        self.add_example_btn = make_button("＋ Example")
        self.generate_missing_btn = make_button("Generate missing sentences", True)
        self.move_words_btn = make_button("Move selected")
        self.study_btn = make_button("Study deck")
        self.delete_word_btn = make_button("Delete selected")
        action_grid = QGridLayout(); action_grid.setHorizontalSpacing(8); action_grid.setVerticalSpacing(8)
        action_buttons = (self.edit_word_btn, self.add_example_btn, self.generate_missing_btn,
                          self.move_words_btn, self.study_btn, self.delete_word_btn)
        for i, btn in enumerate(action_buttons):
            btn.setMinimumHeight(36)
            action_grid.addWidget(btn, i // 3, i % 3)
            action_grid.setColumnStretch(i % 3, 1)
        root.addLayout(action_grid)
        self._needs_refresh = True
        self._last_rendered_list_id = None
        self._last_rendered_count = -1
        self._count_check_seq = 0
        self.list_combo.currentIndexChanged.connect(self._on_current_list_changed)
        self.add_list_btn.clicked.connect(self.create_list)
        self.rename_btn.clicked.connect(self.rename_list)
        self.delete_list_btn.clicked.connect(self.delete_list)
        self.export_btn.clicked.connect(self.export_csv)
        self.add_selected_btn.clicked.connect(self.add_selected_dictionary_word)
        self.edit_word_btn.clicked.connect(self.edit_selected_word)
        self.add_example_btn.clicked.connect(self.add_example_for_selected)
        self.generate_missing_btn.clicked.connect(self.generate_missing_sentences)
        self.move_words_btn.clicked.connect(self.move_selected_words)
        self.study_btn.clicked.connect(self.open_study_deck)
        self.delete_word_btn.clicked.connect(self.delete_selected_words)
        self.table.cellDoubleClicked.connect(self._cell_double_clicked)
        QTimer.singleShot(0, self.refresh_lists)

    def current_list_id(self):
        value = self.list_combo.currentData()
        return int(value) if value is not None else None

    def refresh_lists(self, select_id=None, select_name=None):
        old_id = self.current_list_id() if self.list_combo.count() else None
        target = select_id if select_id is not None else old_id
        self._lists_seq += 1
        seq = self._lists_seq
        self.list_combo.setEnabled(False)
        self.main.submit_task(f"wordlists-load-{seq}", kb.db_get_lists,
                              lambda rows, q=seq, wanted=target, name=select_name: self._render_lists(q, rows, wanted, name),
                              lambda error, q=seq: self._lists_failed(q, error))

    def _render_lists(self, seq, rows, target_id, target_name=None):
        if seq != self._lists_seq:
            return
        self.list_combo.blockSignals(True)
        try:
            self.list_combo.clear()
            for row in rows:
                self.list_combo.addItem(str(row["name"]), int(row["id"]))
            selected = False
            if target_id is not None:
                idx = self.list_combo.findData(int(target_id))
                if idx >= 0:
                    self.list_combo.setCurrentIndex(idx)
                    selected = True
            if not selected and target_name:
                idx = self.list_combo.findText(target_name)
                if idx >= 0:
                    self.list_combo.setCurrentIndex(idx)
                    selected = True
            if not selected and self.list_combo.count():
                preferred = self.main.default_list_id()
                idx = self.list_combo.findData(preferred) if preferred is not None else -1
                self.list_combo.setCurrentIndex(idx if idx >= 0 else 0)
            self.list_combo.setEnabled(self.list_combo.count() > 0)
        finally:
            self.list_combo.blockSignals(False)
        self._update_active_list_header()
        self.main.set_list_cache(rows, preferred_id=self.current_list_id())
        # Do not populate a hidden table during startup or while the user is
        # working on another page; navigation will refresh it when needed.
        if self.main.stack.currentWidget() is self:
            self.refresh_words()
        else:
            self._needs_refresh = True
        self.main.refresh_all_target_combos()

    def _on_current_list_changed(self, *_):
        self._update_active_list_header()
        self._needs_refresh = True
        self.refresh_words()

    def _update_active_list_header(self):
        name = self.list_combo.currentText().strip() if self.list_combo.count() else "No collection selected"
        self.active_list_title.setText(name or "No collection selected")
        self.active_list_meta.setText("Your active collection · Ctrl-click or Shift-click to work with multiple words. Right-click any entry for actions.")

    def refresh_if_needed(self):
        """Check for changes without running SQLite work on the GUI thread."""
        list_id = self.current_list_id()
        if list_id is None:
            if self._needs_refresh or self._last_rendered_list_id is not None:
                self.refresh_lists()
            return
        if self._needs_refresh or list_id != self._last_rendered_list_id:
            self.refresh_words()
            return
        # PotPlayer can add words outside this window. Check the row count in a
        # worker so a large collection never stalls navigation between tabs.
        self._count_check_seq += 1
        seq = self._count_check_seq
        self.main.submit_task(
            f"wordlist-count-check-{seq}",
            lambda lid=list_id: kb.db_word_count(lid),
            lambda count, s=seq, lid=list_id: self._count_check_complete(s, lid, count),
            lambda _error, s=seq: None)

    def _count_check_complete(self, seq, list_id, count):
        if (seq != self._count_check_seq or list_id != self.current_list_id()
                or self.main.stack.currentWidget() is not self):
            return
        try:
            count = int(count)
        except (TypeError, ValueError):
            return
        if count != self._last_rendered_count:
            self.refresh_words()

    def _lists_failed(self, seq, _error):
        if seq == self._lists_seq:
            self.list_combo.setEnabled(True)
            self.main.set_status("Could not load word lists; see kanjilens_fusion.log")

    def _sort_indicator_changed(self, column, order):
        self._sort_column = int(column)
        self._sort_order = order

    def refresh_words(self, *_):
        list_id = self.current_list_id()
        self._needs_refresh = True
        self._words_seq += 1
        seq = self._words_seq
        # Sorting while incremental rows are being constructed makes Qt move
        # half-built rows. Disable it for the render, then restore the last sort.
        self.table.setSortingEnabled(False)
        self.table.setRowCount(0)
        if list_id is None:
            self.count.setText("0 words")
            self.table.setSortingEnabled(True)
            return
        self.count.setText("Loading words…")
        def work(lid=list_id):
            return kb.db_get_words_for_table(lid, limit=300), kb.db_word_count(lid)
        self.main.submit_task(
            f"wordlist-load-{seq}", work,
            lambda result, s=seq, lid=list_id: self._render_words(s, lid, result[0], result[1]),
            lambda _error, s=seq: self._words_failed(s))

    def _words_failed(self, seq):
        if seq == self._words_seq:
            self.table.setSortingEnabled(True)
            self.count.setText("Could not load words")
            self.main.set_status("Could not load words; see kanjilens_fusion.log")

    def _render_words(self, seq, list_id, words, total_count=None):
        if seq != self._words_seq or list_id != self.current_list_id():
            return
        if self.main.stack.currentWidget() is not self:
            self._needs_refresh = True
            return
        total_count = len(words) if total_count is None else int(total_count)
        shown_count = len(words)
        self.table.setUpdatesEnabled(False)
        self.table.clearContents()
        self.table.setRowCount(shown_count)
        # Smaller batches let Windows input/paint events run between table chunks.
        batch_size = 25
        def render_batch(start=0):
            if seq != self._words_seq or list_id != self.current_list_id():
                return
            stop = min(shown_count, start + batch_size)
            self.table.setUpdatesEnabled(False)
            try:
                for row_i in range(start, stop):
                    word = words[row_i]
                    created = str(word["created_at"] or "")
                    added_display = created.replace("T", " ")[:19] if created else ""
                    example_jp = str(word.get("example_japanese") or "")
                    example_status = str(word.get("example_status") or "missing")
                    if example_jp:
                        example_display = example_jp
                        example_tip = "Japanese: " + example_jp
                        if word.get("example_reading"):
                            example_tip += "\nReading: " + str(word.get("example_reading"))
                        if word.get("example_english"):
                            example_tip += "\nEnglish: " + str(word.get("example_english"))
                        example_tip += "\nSource: " + str(word.get("example_source") or "Unknown")
                    elif example_status in ("pending", "generating"):
                        example_display = "Preparing sentence…" if example_status == "generating" else "Queued for Ollama…"
                        example_tip = "A Japanese example sentence will appear here when Ollama finishes."
                    elif example_status == "failed":
                        example_display = "Generation failed · right-click to retry"
                        example_tip = str(word.get("example_error") or "Check that Ollama is running and a model is configured.")
                    else:
                        example_display = "No example yet · use Generate missing sentences"
                        example_tip = "Generate a natural Japanese sentence with the configured Ollama model."
                    vals = [word["japanese"], word["reading"], word["meaning"],
                            example_display, word["notes"], added_display]
                    for col_i, value in enumerate(vals):
                        item = QTableWidgetItem(str(value or ""))
                        item.setToolTip(example_tip if col_i == 3 else str(value or ""))
                        if col_i == 0:
                            item.setData(Qt.ItemDataRole.UserRole, int(word["id"]))
                            item.setFont(QFont("Yu Gothic UI", 12, QFont.Weight.DemiBold))
                        if col_i == 3:
                            item.setData(Qt.ItemDataRole.UserRole + 1, example_status)
                            if not example_jp:
                                item.setForeground(QColor(C["muted"] if example_status != "failed" else C["gold"]))
                        if col_i == 5:
                            item.setToolTip(f"Added: {created}" if created else "Added date unavailable")
                        self.table.setItem(row_i, col_i, item)
            finally:
                self.table.setUpdatesEnabled(True)
            if stop < shown_count:
                self.count.setText(f"Rendering {stop:,} of {total_count:,} words…")
                QTimer.singleShot(5, lambda next_start=stop: render_batch(next_start))
            else:
                if total_count > shown_count:
                    self.count.setText(f"Showing {shown_count:,} of {total_count:,} words · CSV export includes all")
                else:
                    self.count.setText(f"{total_count} word{'s' if total_count != 1 else ''}")
                self._needs_refresh = False
                self._last_rendered_list_id = list_id
                self._last_rendered_count = total_count
                self.table.setSortingEnabled(True)
                self.table.sortItems(self._sort_column, self._sort_order)
                # This also catches words saved through the PotPlayer bridge or
                # another app-side route that inserted a durable pending job.
                self.main.kick_auto_sentence_queue()
        QTimer.singleShot(0, render_batch)

    def create_list(self):
        name, ok = QInputDialog.getText(self, "New word list", "List name:")
        name = name.strip()
        if ok and name:
            self.add_list_btn.setEnabled(False)
            self.main.submit_task(
                f"wordlist-create-{time.time_ns()}", lambda n=name: kb.db_add_list(n, C["accent"]),
                lambda new_id, n=name: self._list_created(new_id, n), self._list_mutation_failed)

    def _list_created(self, new_id, name):
        self.add_list_btn.setEnabled(True)
        self.main.refresh_list_cache(preferred_id=new_id)
        self.refresh_lists(select_id=new_id)
        self.main.set_status(f"Created word list: {name}")

    def rename_list(self):
        lid = self.current_list_id()
        if lid is None:
            return
        current = self.list_combo.currentText()
        name, ok = QInputDialog.getText(self, "Rename word list", "New name:", text=current)
        name = name.strip()
        if ok and name and name != current:
            self.rename_btn.setEnabled(False)
            self.main.submit_task(
                f"wordlist-rename-{lid}-{time.time_ns()}", lambda list_id=lid, n=name: kb.db_rename_list(list_id, n),
                lambda _result, list_id=lid, n=name: self._list_renamed(list_id, n), self._list_mutation_failed)

    def _list_renamed(self, list_id, name):
        self.rename_btn.setEnabled(True)
        self.refresh_lists(select_id=list_id)
        self.main.refresh_list_cache(preferred_id=list_id)
        self.main.set_status(f"Renamed list to {name}")

    def delete_list(self):
        lid = self.current_list_id()
        name = self.list_combo.currentText()
        if lid is None:
            return
        if QMessageBox.question(self, "Delete word list", f"Delete '{name}' and its words? This cannot be undone.") != QMessageBox.StandardButton.Yes:
            return
        self.delete_list_btn.setEnabled(False)
        self.main.submit_task(
            f"wordlist-delete-{lid}-{time.time_ns()}", lambda list_id=lid: kb.db_delete_list(list_id),
            lambda _result, n=name: self._list_deleted(n), self._list_mutation_failed)

    def _list_deleted(self, name):
        self.delete_list_btn.setEnabled(True)
        self.refresh_lists()
        self.main.refresh_list_cache()
        self.main.set_status(f"Deleted list: {name}")

    def _list_mutation_failed(self, error):
        for button in (self.add_list_btn, self.rename_btn, self.delete_list_btn):
            button.setEnabled(True)
        kb._klog.error("Word-list operation failed: %s", error)
        QMessageBox.warning(self, "Word-list operation failed", str(error))

    def add_selected_dictionary_word(self):
        if self.main.current_entry:
            self.main.add_entry_to_selected_list(self.main.current_entry, self.add_selected_combo.currentData())
        else:
            QMessageBox.information(self, "Select a word", "Choose a Dictionary result first.")

    def selected_word_rows(self):
        rows = sorted({idx.row() for idx in self.table.selectionModel().selectedRows()})
        selected = []
        for row in rows:
            first = self.table.item(row, 0)
            if first is not None:
                wid = first.data(Qt.ItemDataRole.UserRole)
                if wid is not None:
                    selected.append({"id": int(wid), "row": row,
                                     "japanese": first.text(),
                                     "reading": self.table.item(row, 1).text() if self.table.item(row, 1) else "",
                                     "meaning": self.table.item(row, 2).text() if self.table.item(row, 2) else "",
                                     "notes": self.table.item(row, 4).text() if self.table.item(row, 4) else ""})
        return selected

    def _cell_double_clicked(self, row, column):
        first = self.table.item(row, 0)
        if not first:
            return
        if column == 0:
            self.main.show_dictionary_query(first.text())
        elif column == 3:
            self.show_example_for_word(int(first.data(Qt.ItemDataRole.UserRole)))
        else:
            self.edit_word(int(first.data(Qt.ItemDataRole.UserRole)))

    def _show_word_context_menu(self, pos):
        item = self.table.itemAt(pos)
        if item is not None and not item.isSelected():
            self.table.clearSelection()
            self.table.selectRow(item.row())
        selected = self.selected_word_rows()
        if not selected:
            return
        menu = QMenu(self)
        if len(selected) == 1:
            word = selected[0]
            menu.addAction("Open in Dictionary", lambda w=word["japanese"]: self.main.show_dictionary_query(w))
            menu.addAction("Edit Japanese, reading, meaning and notes", lambda wid=word["id"]: self.edit_word(wid))
            menu.addAction("Generate / retry AI sentence", lambda wid=word["id"]: self.main.retry_auto_sentence(wid))
            menu.addAction("Add example sentence…", lambda wid=word["id"]: self.add_example_for_word(wid))
            menu.addAction("Copy Japanese", lambda w=word["japanese"]: QApplication.clipboard().setText(w))
        menu.addAction(f"Move {len(selected)} selected word(s)…", self.move_selected_words)
        menu.addAction(f"Delete {len(selected)} selected word(s)…", self.delete_selected_words)
        menu.addSeparator()
        menu.addAction("Study this list with AI examples", self.open_study_deck)
        menu.exec(self.table.mapToGlobal(pos))

    def edit_selected_word(self):
        selected = self.selected_word_rows()
        if len(selected) != 1:
            QMessageBox.information(self, "Select one word", "Select exactly one word to edit its notes and details.")
            return
        self.edit_word(selected[0]["id"])

    def edit_word(self, word_id):
        word_id = int(word_id)
        self.main.submit_task(
            f"word-edit-load-{word_id}-{time.time_ns()}",
            lambda wid=word_id: kb.db_get_word(wid),
            lambda row, wid=word_id: self._edit_word_loaded(wid, row),
            lambda error: self.main.set_status("Could not load this word for editing; see kanjilens_fusion.log"))

    def _edit_word_loaded(self, word_id, row):
        if not row:
            QMessageBox.information(self, "Word unavailable", "This saved word no longer exists.")
            self.refresh_words()
            return
        dialog = QDialog(self)
        dialog.setWindowTitle("Edit vocabulary and notes")
        dialog.resize(560, 590)
        lay = QVBoxLayout(dialog)
        lay.setSpacing(10)
        lay.addWidget(QLabel("JAPANESE"))
        jp = QLineEdit(str(row.get("japanese") or "")); large_japanese(jp, 22); lay.addWidget(jp)
        lay.addWidget(QLabel("READING"))
        reading = QLineEdit(str(row.get("reading") or "")); lay.addWidget(reading)
        lay.addWidget(QLabel("MEANING"))
        meaning = QPlainTextEdit(); meaning.setPlainText(str(row.get("meaning") or "")); meaning.setMaximumHeight(110); lay.addWidget(meaning)
        lay.addWidget(QLabel("PERSONAL NOTES"))
        notes = QPlainTextEdit(); notes.setPlainText(str(row.get("notes") or "")); notes.setPlaceholderText("Usage notes, mnemonic, context, source…"); lay.addWidget(notes, 1)
        buttons = QHBoxLayout(); buttons.addStretch(1)
        cancel = make_button("Cancel"); save = make_button("Save changes", True)
        buttons.addWidget(cancel); buttons.addWidget(save); lay.addLayout(buttons)
        cancel.clicked.connect(dialog.reject)
        def save_changes():
            save.setEnabled(False)
            self.main.submit_task(
                f"word-edit-save-{word_id}-{time.time_ns()}",
                lambda wid=word_id, j=jp.text(), r=reading.text(), m=meaning.toPlainText(), n=notes.toPlainText(): kb.db_update_word(wid, j, r, m, n),
                lambda _result: self._edit_word_saved(dialog, word_id),
                lambda error: self._edit_word_save_failed(dialog, save, error))
        save.clicked.connect(save_changes)
        dialog.exec()

    def _edit_word_saved(self, dialog, word_id):
        dialog.accept()
        self.refresh_words()
        self.main.set_status("Vocabulary details and notes saved")

    def _edit_word_save_failed(self, dialog, save_button, error):
        save_button.setEnabled(True)
        kb._klog.error("Updating saved vocabulary failed: %s", error)
        QMessageBox.warning(dialog, "Could not save", str(error))

    def add_example_for_selected(self):
        selected = self.selected_word_rows()
        if len(selected) != 1:
            QMessageBox.information(self, "Select one word", "Select exactly one vocabulary entry to add an example sentence.")
            return
        self.add_example_for_word(selected[0]["id"])

    def add_example_for_word(self, word_id):
        word_id = int(word_id)
        self.main.submit_task(
            f"word-example-target-{word_id}-{time.time_ns()}",
            lambda wid=word_id: kb.db_get_word(wid),
            lambda word, wid=word_id: self._add_example_word_loaded(wid, word),
            lambda error: self.main.set_status("Could not load the selected word; see kanjilens_fusion.log"))

    def _add_example_word_loaded(self, word_id, word):
        if not word:
            return
        dialog = QDialog(self); dialog.setWindowTitle(f"Example sentence · {word['japanese']}"); dialog.resize(560, 420)
        lay = QVBoxLayout(dialog); lay.addWidget(QLabel("JAPANESE SENTENCE"))
        sentence = QPlainTextEdit(); large_japanese(sentence, 21); sentence.setPlaceholderText("Enter a natural Japanese sentence…"); lay.addWidget(sentence, 1)
        lay.addWidget(QLabel("READING (HIRAGANA)")); ex_reading = QLineEdit(); lay.addWidget(ex_reading)
        lay.addWidget(QLabel("ENGLISH TRANSLATION")); english = QPlainTextEdit(); english.setMaximumHeight(90); lay.addWidget(english)
        btns = QHBoxLayout(); btns.addStretch(1); cancel = make_button("Cancel"); save = make_button("Save example", True); btns.addWidget(cancel); btns.addWidget(save); lay.addLayout(btns)
        cancel.clicked.connect(dialog.reject)
        def save_example():
            save.setEnabled(False)
            self.main.submit_task(
                f"word-example-save-{word_id}-{time.time_ns()}",
                lambda wid=word_id, jp=sentence.toPlainText(), rd=ex_reading.text(), en=english.toPlainText(): kb.db_add_word_example(wid, jp, rd, en, "Manual"),
                lambda _result: self._manual_example_saved(dialog, word),
                lambda error: self._manual_example_save_failed(dialog, save, error))
        save.clicked.connect(save_example); dialog.exec()

    def _manual_example_saved(self, dialog, word):
        dialog.accept()
        self.refresh_words()
        self.main.set_status(f"Example sentence saved for {word['japanese']}")
        self.main.study_page.refresh_deck()

    def _manual_example_save_failed(self, dialog, save_button, error):
        save_button.setEnabled(True)
        kb._klog.error("Saving a manual example sentence failed: %s", error)
        QMessageBox.warning(dialog, "Could not save example", str(error))

    def show_example_for_word(self, word_id):
        word_id = int(word_id)
        def work(wid=word_id):
            return kb.db_get_word(wid), kb.db_get_word_examples(wid)
        self.main.submit_task(
            f"word-example-view-{word_id}-{time.time_ns()}", work,
            lambda result, wid=word_id: self._show_example_loaded(wid, result[0], result[1]),
            lambda error: self.main.set_status("Could not load the example sentence; see kanjilens_fusion.log"))

    def _show_example_loaded(self, word_id, word, examples):
        if not word:
            return
        if not examples:
            self.add_example_for_word(word_id)
            return
        example = sorted(examples, key=lambda ex: (str(ex.get("source") or "").lower() != "ollama", -int(ex.get("id") or 0)))[0]
        dialog = QDialog(self)
        dialog.setWindowTitle(f"Example sentence · {word['japanese']}")
        dialog.resize(620, 360)
        layout = QVBoxLayout(dialog)
        layout.addWidget(QLabel("JAPANESE SENTENCE"))
        sentence = QPlainTextEdit(); sentence.setReadOnly(True)
        large_japanese(sentence, 26)
        sentence.setPlainText(str(example.get("japanese") or ""))
        layout.addWidget(sentence, 1)
        layout.addWidget(QLabel("READING"))
        reading = QLineEdit(str(example.get("reading") or "")); reading.setReadOnly(True); layout.addWidget(reading)
        layout.addWidget(QLabel("ENGLISH TRANSLATION"))
        english = QPlainTextEdit(); english.setReadOnly(True); english.setMaximumHeight(90)
        english.setPlainText(str(example.get("english") or "")); layout.addWidget(english)
        close = make_button("Close"); close.clicked.connect(dialog.accept)
        layout.addWidget(close, 0, Qt.AlignmentFlag.AlignRight)
        dialog.exec()

    def generate_missing_sentences(self):
        list_id = self.current_list_id()
        if list_id is None:
            return
        self.generate_missing_btn.setEnabled(False)
        self.count.setText("Queueing words that need example sentences…")
        self.main.submit_task(
            f"wordlist-enqueue-missing-{list_id}-{time.time_ns()}",
            lambda lid=list_id: kb.db_enqueue_missing_example_jobs(lid, limit=500, retry_failed=True),
            lambda count, lid=list_id: self._missing_sentences_queued(lid, count),
            lambda error, lid=list_id: self._missing_sentences_queue_failed(lid, error),
        )

    def _missing_sentences_queued(self, list_id, count):
        self.generate_missing_btn.setEnabled(True)
        if list_id != self.current_list_id():
            return
        self.main._auto_sentence_paused = False
        self.main._auto_sentence_consecutive_failures = 0
        self.refresh_words()
        self.main.set_status(f"Queued {int(count)} missing sentence(s) for background generation")
        self.main.kick_auto_sentence_queue(delay_ms=250)

    def _missing_sentences_queue_failed(self, list_id, error):
        self.generate_missing_btn.setEnabled(True)
        kb._klog.error("Queueing missing word examples failed for list=%s: %s", list_id, error)
        self.main.set_status("Could not queue missing sentences; see kanjilens_fusion.log")

    def update_sentence_cell(self, word_id, example=None, status=None, error=""):
        """Update just one sentence cell instead of rebuilding the entire table."""
        wanted = int(word_id)
        row_index = -1
        for row in range(self.table.rowCount()):
            item = self.table.item(row, 0)
            if item is not None and item.data(Qt.ItemDataRole.UserRole) == wanted:
                row_index = row
                break
        if row_index < 0:
            self._needs_refresh = True
            return
        item = self.table.item(row_index, 3)
        if item is None:
            item = QTableWidgetItem()
            self.table.setItem(row_index, 3, item)
        if example:
            sentence = str(example.get("japanese") or "")
            reading = str(example.get("reading") or "")
            english = str(example.get("english") or "")
            item.setText(sentence)
            item.setToolTip("Japanese: " + sentence + ("\nReading: " + reading if reading else "") +
                            ("\nEnglish: " + english if english else "") +
                            "\nSource: " + str(example.get("source") or "Ollama"))
            item.setForeground(QColor(C["fg"]))
            item.setData(Qt.ItemDataRole.UserRole + 1, "ready")
        else:
            value = str(status or "pending")
            display = ("Queued for Ollama…" if value == "pending" else
                       "Preparing sentence…" if value == "generating" else
                       "Generation failed · right-click to retry" if value == "failed" else
                       "No example yet · use Generate missing sentences")
            item.setText(display)
            item.setToolTip(str(error or "A Japanese example sentence will appear here when generation finishes."))
            item.setData(Qt.ItemDataRole.UserRole + 1, value)
            item.setForeground(QColor(C["gold"] if value == "failed" else C["muted"]))

    def move_selected_words(self):
        selected = self.selected_word_rows()
        if not selected:
            QMessageBox.information(self, "Select words", "Select one or more rows first. Use Ctrl-click or Shift-click for multiple selection.")
            return
        lists = [x for x in self.main._list_cache if int(x["id"]) != self.current_list_id()]
        if not lists:
            if not self.main._list_cache_ready:
                self.main.refresh_list_cache()
                self.main.set_status("Loading destination lists. Open Move selected again in a moment.")
                return
            QMessageBox.information(self, "No destination", "Create another word list before moving words."); return
        names = [str(x["name"]) for x in lists]
        name, ok = QInputDialog.getItem(self, "Move selected words", f"Move {len(selected)} word(s) to:", names, 0, False)
        if not ok: return
        destination = next(int(x["id"]) for x in lists if str(x["name"]) == name)
        ids = [int(x["id"]) for x in selected]
        self.move_words_btn.setEnabled(False)
        self.main.submit_task(
            f"move-saved-words-{time.time_ns()}",
            lambda word_ids=ids, dest=destination: kb.db_move_words(word_ids, dest),
            lambda moved, n=name, count=len(ids): self._move_words_done(moved, n, count),
            lambda error: self._move_words_failed(error),
        )

    def _move_words_done(self, moved, name, selected_count):
        self.move_words_btn.setEnabled(True)
        self.refresh_words()
        self.main.refresh_list_cache()
        skipped = int(selected_count) - int(moved)
        self.main.set_status(
            f"Moved {moved} word(s) to {name}; {skipped} duplicate(s) left in the source list" if skipped
            else f"Moved {moved} word(s) to {name}")

    def _move_words_failed(self, error):
        self.move_words_btn.setEnabled(True)
        kb._klog.error("Moving selected vocabulary failed: %s", error)
        QMessageBox.warning(self, "Move failed", str(error))

    def delete_selected_words(self):
        selected = self.selected_word_rows()
        if not selected: return
        preview = ", ".join(x["japanese"] for x in selected[:5])
        if len(selected) > 5: preview += f", and {len(selected)-5} more"
        if QMessageBox.question(self, "Delete selected words", f"Delete {len(selected)} selected word(s)?\n\n{preview}\n\nThis also removes their saved example sentences.") != QMessageBox.StandardButton.Yes:
            return
        self.delete_word_btn.setEnabled(False)
        selected_ids = [int(x["id"]) for x in selected]
        self.main.submit_task(
            f"delete-saved-words-{time.time_ns()}",
            lambda ids=selected_ids: kb.db_delete_words(ids),
            self._selected_words_deleted,
            self._selected_words_delete_failed)

    def _selected_words_deleted(self, removed):
        self.delete_word_btn.setEnabled(True)
        self.refresh_words()
        self.main.study_page.refresh_deck()
        self.main.set_status(f"Deleted {removed} word(s)")

    def _selected_words_delete_failed(self, error):
        self.delete_word_btn.setEnabled(True)
        kb._klog.error("Deleting selected vocabulary failed: %s", error)
        QMessageBox.warning(self, "Delete failed", str(error))

    def open_study_deck(self):
        self.main.study_page.select_list(self.current_list_id())
        self.main.switch_page("study")

    def delete_word(self):
        # Compatibility alias for older UI callbacks.
        self.delete_selected_words()

    def export_csv(self):
        lid = self.current_list_id()
        if lid is None:
            return
        name = self.list_combo.currentText().strip().replace(" ", "_") or "word_list"
        path, _ = QFileDialog.getSaveFileName(self, "Export word list", str(BASE_DIR / f"{name}.csv"), "CSV files (*.csv)")
        if not path:
            return
        self.export_btn.setEnabled(False)
        self.main.submit_task(
            f"wordlist-export-{time.time_ns()}", lambda list_id=lid, output=path: kb.db_export_csv(list_id, output),
            lambda _result, output=path: self._csv_exported(output), self._csv_export_failed)

    def _csv_exported(self, path):
        self.export_btn.setEnabled(True)
        self.main.set_status(f"Exported word list to {path}")

    def _csv_export_failed(self, error):
        self.export_btn.setEnabled(True)
        kb._klog.error("CSV export failed: %s", error)
        QMessageBox.warning(self, "Export failed", "See kanjilens_fusion.log.")

    def _open_row(self, row, _column):
        item = self.table.item(row, 0)
        if item:
            self.main.show_dictionary_query(item.text())


def _lookup_best_ocr_meaning(query: str, local_only: bool = False):
    """Return a concise dictionary definition for OCR text, preferring exact forms.

    If the captured text is a subtitle fragment, fall back to the first useful
    content token rather than treating an entire sentence as a vocabulary entry.
    This runs only in a worker thread.
    """
    query = str(query or "").strip()
    if not query:
        return {"meaning": "", "matched_word": "", "dictionary_word": "", "reading": ""}

    def norm(value):
        return "".join(str(value or "").split()).casefold()

    def forms(entry):
        return [str(value) for value in (entry.get("kanji") or []) + (entry.get("readings") or []) if str(value).strip()]

    def gloss(entry):
        chunks = []
        for sense in (entry.get("meanings") or entry.get("senses") or [])[:4]:
            vals = [str(x).strip() for x in (sense.get("glosses") or []) if str(x).strip()]
            if not vals:
                continue
            pos = [str(x).strip() for x in (sense.get("parts_of_speech") or []) if str(x).strip()]
            label = ", ".join(pos[:2])
            chunks.append((label + ": " if label else "") + ", ".join(vals[:3]))
        return "; ".join(chunks)[:1600]

    lookup_fn = kb._flask_lookup_local if local_only else kb._flask_lookup
    try:
        direct = lookup_fn(query, limit=8)
    except Exception:
        direct = []
    chosen = next((e for e in direct if any(norm(query) == norm(f) for f in forms(e))), None)
    matched_word = query

    if chosen is None:
        try:
            tokens = kb._flask_tokenize(query)
        except Exception:
            tokens = []
        candidates = []
        seen = set()
        for token in sorted(tokens, key=lambda t: (bool(t.get("is_content")), len(str(t.get("base") or t.get("surface") or ""))), reverse=True):
            if not token.get("is_content", True):
                continue
            candidate = str(token.get("base") or token.get("surface") or "").strip()
            key = norm(candidate)
            if not candidate or key == norm(query) or key in seen:
                continue
            seen.add(key)
            candidates.append(candidate)
            if len(candidates) >= 4:
                break
        for candidate in candidates:
            try:
                found = lookup_fn(candidate, limit=6)
            except Exception:
                found = []
            exact = next((e for e in found if any(norm(candidate) == norm(f) for f in forms(e))), None)
            if exact or found:
                chosen = exact or found[0]
                matched_word = candidate
                break

    # If no exact word/token could be grounded, don't invent a meaning from an
    # unrelated fuzzy match. The user can enter the definition manually.
    if chosen is None:
        return {"meaning": "", "matched_word": "", "dictionary_word": "", "reading": ""}
    return {
        "meaning": gloss(chosen),
        "matched_word": matched_word,
        "dictionary_word": kb.entry_headword(chosen),
        "reading": kb.entry_reading(chosen),
    }


def _ocr_dictionary_candidates(text: str, limit: int = 32):
    """Split recognized Japanese into dictionary-searchable content words/phrases.

    Janome supplies morphology where available. Adjacent noun morphemes are
    merged into compounds (e.g. 学校 + 生活 -> 学校生活); particles and
    punctuation separate candidates. This preserves a whole-text fallback
    when the tokenizer is unavailable instead of inventing segmentation.
    """
    raw = str(text or "").strip()
    if not raw:
        return []
    candidates = []
    seen = set()

    def add(surface, base="", reading="", pos=""):
        surface = str(surface or "").strip()
        base = str(base or surface).strip()
        if not surface:
            return
        # Exclude punctuation-only tokens and Japanese particles accidentally
        # returned by a tokenizer fallback.
        if not re.search(r"[\u3040-\u30ff\u3400-\u9fff]", surface):
            return
        if surface in {"は", "が", "を", "に", "へ", "で", "と", "も", "の", "ね", "よ", "か", "な", "や", "て", "だ", "です", "ます"}:
            return
        key = (surface, base)
        if key in seen:
            return
        seen.add(key)
        candidates.append({"surface": surface, "base": base,
                           "reading": reading or kb.ocr_reading(surface), "pos": pos})

    # Split hard sentence boundaries first so morphology does not bridge them.
    chunks = [x.strip() for x in re.split(r"[\r\n。！？!?；;]+", raw) if x.strip()]
    for chunk in chunks:
        try:
            tokens = kb._flask_tokenize(chunk)
        except Exception:
            tokens = []
        # The fallback tokenizer returns the whole chunk as a single token.
        if not tokens or (len(tokens) == 1 and tokens[0].get("surface") == chunk and not tokens[0].get("pos")):
            add(chunk, chunk, kb.ocr_reading(chunk), "phrase")
            continue

        noun_surface, noun_base, noun_reading = [], [], []
        def flush_nouns():
            if noun_surface:
                add("".join(noun_surface), "".join(noun_base), "".join(noun_reading), "名詞")
                noun_surface.clear(); noun_base.clear(); noun_reading.clear()

        for token in tokens:
            surface = str(token.get("surface") or "").strip()
            base = str(token.get("base") or surface).strip()
            reading = str(token.get("reading") or "").strip()
            pos = str(token.get("pos") or "")
            if not surface:
                continue
            # Janome content nouns can safely be combined when directly
            # adjacent; particles and other parts of speech flush the group.
            if token.get("is_content", True) and pos == "名詞":
                noun_surface.append(surface)
                noun_base.append(base)
                noun_reading.append(reading if reading and reading != "*" else "")
                continue
            flush_nouns()
            if token.get("is_content", True) and pos not in {"助詞", "助動詞", "記号", "補助記号", "BOS/EOS"}:
                add(surface, base, reading if reading and reading != "*" else kb.ocr_reading(surface), pos)
        flush_nouns()

    # If tokenization returned only function words or punctuation, keep the
    # user's recognized phrase visible as a single lookup candidate.
    if not candidates:
        add(raw, raw, kb.ocr_reading(raw), "phrase")
    return candidates[:max(1, min(48, int(limit)))]


def _ocr_dictionary_entry_rows(text: str):
    """Resolve every OCR candidate locally first, with bounded online fallback."""
    candidates = _ocr_dictionary_candidates(text)
    rows = []
    missing = []

    def norm(value):
        return "".join(str(value or "").split()).casefold()

    def search_candidate(candidate, online=False):
        probes = []
        for value in (candidate.get("surface"), candidate.get("base")):
            value = str(value or "").strip()
            if value and value not in probes:
                probes.append(value)
        found = []
        for probe in probes:
            try:
                results = kb.jm_search(probe, limit=8) if online else kb.jm_search_local(probe, limit=8)
            except Exception:
                results = []
            exact = []
            for entry in results or []:
                forms = [str(x) for x in (entry.get("kanji") or []) + (entry.get("readings") or []) if x]
                if any(norm(probe) == norm(form) for form in forms):
                    exact.append(entry)
            if exact:
                found = exact[:3]
                break
            # Do not show unrelated fuzzy results as if they were a match.
        return found

    for candidate in candidates:
        matches = search_candidate(candidate, online=False)
        if matches:
            for entry in matches:
                head = kb.entry_headword(entry) or candidate["surface"]
                rows.append({"candidate": candidate, "entry": entry,
                             "headword": head,
                             "reading": kb.entry_reading(entry) or candidate.get("reading", ""),
                             "meaning": kb.entry_first_gloss(entry)})
        else:
            missing.append(candidate)
            rows.append({"candidate": candidate, "entry": None,
                         "headword": candidate["surface"],
                         "reading": candidate.get("reading", ""), "meaning": ""})

    return rows


def _ocr_dictionary_online_fallback(rows):
    """Resolve a small number of local misses after the list is already visible."""
    updated = [dict(row) for row in (rows or [])]
    missing_indices = [i for i, row in enumerate(updated) if not row.get("entry")]
    for index in missing_indices[:8]:
        candidate = updated[index].get("candidate") or {}
        probes = []
        for value in (candidate.get("surface"), candidate.get("base")):
            value = str(value or "").strip()
            if value and value not in probes:
                probes.append(value)
        matches = []
        for probe in probes:
            try:
                results = kb.jm_search(probe, limit=8)
            except Exception:
                results = []
            normalized = "".join(probe.split()).casefold()
            for entry in results or []:
                forms = [str(x) for x in (entry.get("kanji") or []) + (entry.get("readings") or []) if x]
                if any("".join(form.split()).casefold() == normalized for form in forms):
                    matches.append(entry)
            if matches:
                break
        if not matches:
            continue
        replacement = []
        for entry in matches[:3]:
            head = kb.entry_headword(entry) or candidate.get("surface", "")
            replacement.append({"candidate": candidate, "entry": entry,
                                "headword": head,
                                "reading": kb.entry_reading(entry) or candidate.get("reading", ""),
                                "meaning": kb.entry_first_gloss(entry)})
        updated[index:index + 1] = replacement
    return updated


class OCRResultDialog(QDialog):
    """One independently editable OCR capture page inside OCR Result Studio."""
    resultChosen = Signal(str, str, object, str)
    closeRequested = Signal(object)

    def __init__(self, main, image, passes, parent=None, preview=None,
                 prepared_base_qimage=None, prepared_overlay_qimage=None):
        # KANJILENS_POST_OCR_LAYOUT_V1: two-column layout (capture+tools left,
        # recognized text/reading/translation+dictionary right), matching
        # KanjiLens_Post_OCR_Layout_V1_Reading_Restored.html. v1.1 removes the
        # redundant caption/eyebrow labels and tightens panel padding/spacing
        # per follow-up feedback on v1.0. v1.2 (Template A, chosen from the
        # three-template mockup) hides the headword/reading/translation card
        # and the activity-status line entirely, drops the DRAW/MASK and "N
        # matches" captions, widens the dictionary list:detail split from 4:6
        # to 3:7, and removes the WORD LIST caption; the refresh (↻) button
        # is kept. Every attribute created below is the same one every other
        # method in this class already reads and writes; only their layout
        # and visibility changed.
        super().__init__(parent)
        self.main = main
        self._passes = [dict(p) for p in (passes or [])]
        self._active_index = None
        self._rescan_busy = False
        self._meaning_seq = 0
        self._meaning_loaded_query = ""
        self._meaning_inflight_query = ""
        self._meaning_auto_value = ""
        self._meaning_user_edited = False
        self._pending_save = False
        self._pending_save_query = ""
        self._scan_loading = False
        self.setWindowTitle("KanjiLens · OCR Review")
        self._session_closed = False
        parent_width = max(1180, int(main.width()) if main is not None else 1480)
        parent_height = max(700, int(main.height()) if main is not None else 900)
        target_width = max(1180, min(1540, parent_width - 12))
        target_height = max(700, min(940, parent_height - 24))
        self.setMinimumSize(min(1180, target_width), min(700, target_height))
        self.resize(target_width, target_height)

        self._entries_seq = 0
        self._details_seq = 0
        self._dictionary_rows = []
        self._selected_dictionary_row = None
        self._entries_timer = QTimer(self)
        self._entries_timer.setSingleShot(True)
        self._entries_timer.setInterval(120)
        self._entries_timer.timeout.connect(self._start_dictionary_entries_lookup)

        root = QVBoxLayout(self)
        root.setContentsMargins(8, 6, 8, 8)
        root.setSpacing(5)

        # self.top_status is kept alive (unconditional self.top_status.setText(...)
        # calls exist in finish_scan()) but given no visible home: the window/tab
        # title already shows which capture this is, and activity_status below
        # already mirrors every message top_status would have shown.
        self.top_status = QLabel("Screenshot captured · preparing recognition")
        self.top_status.setObjectName("subtleLabel")
        self.top_status.hide()

        # Two-column workspace: capture + draw tools on the left, recognized
        # text/reading/translation and the dictionary on the right. (Layout
        # matches KanjiLens_Post_OCR_Layout_V1_Reading_Restored.html.)
        workspace = QSplitter(Qt.Orientation.Horizontal, self)
        workspace.setChildrenCollapsible(False)
        workspace.setHandleWidth(6)
        workspace.setStyleSheet("QSplitter::handle { background: #263b53; border-radius: 3px; }")

        # LEFT: original OCR capture, six-pass mode strip and annotation tools.
        self.image_panel = QFrame(self)
        self.image_panel.setObjectName("ocrReviewPane")
        image_layout = QVBoxLayout(self.image_panel)
        image_layout.setContentsMargins(8, 8, 8, 8)
        image_layout.setSpacing(5)
        image_header = QHBoxLayout()
        image_header.addStretch(1)
        self.zoom_combo = QComboBox()
        self.zoom_combo.addItem("Fit", None)
        self.zoom_combo.addItem("100%", 1.0)
        self.zoom_combo.addItem("150%", 1.5)
        self.zoom_combo.addItem("200%", 2.0)
        self.zoom_combo.addItem("300%", 3.0)
        self.zoom_combo.addItem("500%", 5.0)
        self.zoom_combo.addItem("800%", 8.0)
        self.zoom_combo.addItem("1200%", 12.0)
        self.zoom_combo.setToolTip("Fit changes only the view. Original screenshot pixels are preserved for drawing and OCR.")
        self.zoom_combo.setMaximumWidth(100)
        image_header.addWidget(self.zoom_combo)
        image_layout.addLayout(image_header)

        self.canvas_scroll = QScrollArea(self.image_panel)
        self.canvas_scroll.setObjectName("ocrCanvasScroll")
        self.canvas_scroll.setWidgetResizable(False)
        self.canvas_scroll.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.canvas_scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.canvas_scroll.setStyleSheet("QScrollArea#ocrCanvasScroll { background: #07101b; border: 1px solid #263b53; border-radius: 8px; }")
        self.canvas = EditableScreenshotCanvas(
            image, prepared_base_qimage=prepared_base_qimage,
            prepared_overlay_qimage=prepared_overlay_qimage,
        )
        self.canvas_scroll.setWidget(self.canvas)
        self.canvas_scroll.setMinimumHeight(220)
        image_layout.addWidget(self.canvas_scroll, 1)

        self.filters_panel = QFrame(self.image_panel)
        self.filters_panel.setObjectName("ocrFilterStrip")
        self.filters_panel.setMaximumHeight(42)
        filters_layout = QHBoxLayout(self.filters_panel)
        filters_layout.setContentsMargins(4, 2, 4, 2)
        filters_layout.setSpacing(7)
        filter_title = QLabel("OCR MODE")
        filter_title.setObjectName("eyebrow")
        filters_layout.addWidget(filter_title)
        self.filter_current_label = QLabel("Waiting for six-pass scan…")
        self.filter_current_label.setObjectName("subtleLabel")
        self.filter_current_label.setWordWrap(False)
        filters_layout.addWidget(self.filter_current_label, 1)
        self.variant_count = QLabel("0 / 6")
        self.variant_count.setObjectName("subtleLabel")
        filters_layout.addWidget(self.variant_count)
        self.filter_status_label = QLabel("Tab / Shift+Tab")
        self.filter_status_label.setObjectName("subtleLabel")
        filters_layout.addWidget(self.filter_status_label)
        image_layout.addWidget(self.filters_panel)

        tools_row1 = QHBoxLayout()
        tools_row1.setSpacing(8)
        self.tool_combo = QComboBox()
        self.tool_combo.addItems(["Trace (dark)", "Trace (light)", "Mask (white)", "Mask (dark)", "Erase edits"])
        self.tool_combo.setToolTip("Choose how to draw on the OCR capture.")
        self.brush_size = QSlider(Qt.Orientation.Horizontal)
        self.brush_size.setRange(2, 30)
        self.brush_size.setValue(9)
        self.brush_label = QLabel("9 px")
        self.brush_label.setMinimumWidth(34)
        tools_row1.addWidget(self.tool_combo, 2)
        tools_row1.addWidget(self.brush_size, 2)
        tools_row1.addWidget(self.brush_label)
        image_layout.addLayout(tools_row1)

        tools_row2 = QHBoxLayout()
        tools_row2.setSpacing(7)
        self.undo_btn = make_button("Undo")
        self.redo_btn = make_button("Redo")
        self.reset_btn = make_button("Reset marks")
        self.rescan_btn = make_button("Rescan marked image")
        tools_row2.addWidget(self.undo_btn)
        tools_row2.addWidget(self.redo_btn)
        tools_row2.addWidget(self.reset_btn)
        tools_row2.addWidget(self.rescan_btn, 1)
        image_layout.addLayout(tools_row2)
        workspace.addWidget(self.image_panel)

        # RIGHT: recognized text / reading / translation, then the dictionary
        # list and selected-entry detail, all inside one card to match the
        # mockup's single right-hand panel.
        right_panel = QFrame(self)
        right_panel.setObjectName("ocrReviewPane")
        right_layout = QVBoxLayout(right_panel)
        right_layout.setContentsMargins(8, 8, 8, 8)
        right_layout.setSpacing(5)

        text_field_box = QFrame(right_panel)
        text_field_box.setStyleSheet("QFrame { background:#0a1726; border:1px solid #263b53; border-radius:9px; }")
        text_field_layout = QVBoxLayout(text_field_box)
        text_field_layout.setContentsMargins(9, 6, 9, 6)
        text_field_layout.setSpacing(4)
        self.result_text = QPlainTextEdit()
        self.result_text.setObjectName("ocrHeadwordEditor")
        self.result_text.setPlaceholderText("Recognized Japanese appears here. Each word/phrase will be looked up separately.")
        self.result_text.setMinimumHeight(110)
        self.result_text.setMaximumHeight(170)
        self.result_text.setFrameShape(QFrame.Shape.NoFrame)
        self.result_text.setStyleSheet(
            f"QPlainTextEdit#ocrHeadwordEditor {{ background: transparent; border: 0; padding: 0; "
            f"font-size: 28px; font-weight: 600; font-family: {JP_FONT_CSS}; }}")
        text_field_layout.addWidget(self.result_text, 1)
        text_field_box.hide()

        reading_field_box = QFrame(right_panel)
        reading_field_box.setStyleSheet("QFrame { background:#0a1726; border:1px solid #263b53; border-radius:9px; }")
        reading_field_layout = QVBoxLayout(reading_field_box)
        reading_field_layout.setContentsMargins(9, 5, 9, 5)
        reading_field_layout.setSpacing(3)
        self.reading = QLineEdit(right_panel)
        self.reading.setPlaceholderText("Hiragana reading (editable)")
        self.reading.setFrame(False)
        self.reading.setStyleSheet(f"QLineEdit {{ background:transparent; border:0; padding:0; color:{C['fg']}; font-size:17px; }}")
        reading_field_layout.addWidget(self.reading)
        reading_field_box.hide()

        translation_field_box = QFrame(right_panel)
        translation_field_box.setStyleSheet("QFrame { background:#0a1726; border:1px solid #263b53; border-radius:9px; }")
        translation_field_layout = QVBoxLayout(translation_field_box)
        translation_field_layout.setContentsMargins(9, 5, 9, 5)
        translation_field_layout.setSpacing(3)
        self.meaning = QPlainTextEdit(right_panel)
        self.meaning.setMaximumHeight(44)
        self.meaning.setFrameShape(QFrame.Shape.NoFrame)
        self.meaning.setStyleSheet(f"QPlainTextEdit {{ background:transparent; border:0; padding:0; color:{C['fg']}; font-size:15px; }}")
        translation_field_layout.addWidget(self.meaning)
        translation_field_box.hide()

        self.activity_status = QLabel("Recognizing in the background…")
        self.activity_status.setObjectName("subtleLabel")
        self.activity_status.setWordWrap(True)
        self.activity_status.hide()

        # Dictionary row (list + selected-entry detail) beneath recognized text.
        dictionary_area = QSplitter(Qt.Orientation.Horizontal, right_panel)
        dictionary_area.setChildrenCollapsible(False)
        dictionary_area.setHandleWidth(6)
        dictionary_area.setStyleSheet("QSplitter::handle { background: #263b53; border-radius: 3px; }")

        self.entries_panel = QFrame(self)
        self.entries_panel.setObjectName("ocrReviewPane")
        entries_layout = QVBoxLayout(self.entries_panel)
        entries_layout.setContentsMargins(9, 9, 9, 9)
        entries_layout.setSpacing(6)
        self.entries_status = QLabel("Waiting for OCR text…")
        self.entries_status.setObjectName("subtleLabel")
        self.entries_status.hide()
        self.entries_list = QListWidget()
        self.entries_list.setObjectName("ocrDictionaryEntryList")
        self.entries_list.setSpacing(4)
        self.entries_list.setUniformItemSizes(False)
        self.entries_list.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.entries_list.setMouseTracking(True)
        self.entries_list.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.entries_list.setItemDelegate(ResultRowDelegate(
            self.entries_list, lambda base: max(9, int(round(base * kb.dictionary_text_scale())))))
        self.entries_list.setStyleSheet("QListWidget#ocrDictionaryEntryList { background:#0a1726; border:1px solid #263b53; border-radius:8px; padding:5px; } QListWidget#ocrDictionaryEntryList::item { padding:9px 8px; border-bottom:1px solid #1b3046; border-radius:5px; } QListWidget#ocrDictionaryEntryList::item:selected { background:#143e42; border:1px solid #55d6be; }")
        self.entries_list.itemSelectionChanged.connect(self._on_dictionary_entry_selected)
        entries_layout.addWidget(self.entries_list, 1)
        dictionary_area.addWidget(self.entries_panel)

        self.details_panel = QFrame(self)
        self.details_panel.setObjectName("ocrReviewPane")
        details_layout = QVBoxLayout(self.details_panel)
        details_layout.setContentsMargins(9, 9, 9, 9)
        details_layout.setSpacing(6)
        self.selected_headword = QLabel("選択してください")
        self.selected_headword.setObjectName("ocrSelectedHeadword")
        self.selected_headword.setWordWrap(True)
        self.selected_headword.setAlignment(Qt.AlignmentFlag.AlignHCenter | Qt.AlignmentFlag.AlignVCenter)
        self.selected_headword.setMinimumHeight(64)
        self.selected_headword.setStyleSheet(f"font-family:'Yu Gothic UI','Meiryo';font-size:54px;font-weight:700;color:{C['accent']};padding:4px;")
        details_layout.addWidget(self.selected_headword)
        self.selected_reading = QLabel("Reading appears here")
        self.selected_reading.setAlignment(Qt.AlignmentFlag.AlignHCenter)
        self.selected_reading.setStyleSheet(f"font-size:24px;color:{C['gold']};padding:0 4px 7px 4px;")
        details_layout.addWidget(self.selected_reading)
        self.details_status = QLabel("Select a dictionary entry from the middle list.")
        self.details_status.setObjectName("subtleLabel")
        self.details_status.setWordWrap(True)
        details_layout.addWidget(self.details_status)
        self.details_browser = QTextBrowser()
        self.details_browser.setObjectName("ocrKanjiDetailsBrowser")
        self.details_browser.setOpenExternalLinks(False)
        self.details_browser.setOpenLinks(False)
        self.details_browser.anchorClicked.connect(self._on_kanji_detail_anchor)
        self.details_browser.setStyleSheet("QTextBrowser#ocrKanjiDetailsBrowser { background:#0a1726; border:1px solid #263b53; border-radius:8px; padding:7px; }")
        self.details_browser.setHtml(f"<div style='color:{C['muted']};padding:16px'>Choose a word or phrase in the middle list to see its dictionary meaning, readings and individual kanji details.</div>")
        details_layout.addWidget(self.details_browser, 1)
        dictionary_area.addWidget(self.details_panel)
        # KANJILENS_POST_OCR_LAYOUT_V1_2: list:detail widened from 4:6 to 3:7
        # (the definition panel was reported too small).
        dictionary_area.setStretchFactor(0, 3)
        dictionary_area.setStretchFactor(1, 7)
        right_layout.addWidget(dictionary_area, 7)
        # A freshly-created splitter has no geometry yet, so sizes set here
        # would just be normalized away once it is actually shown; apply the
        # intended list:detail split once the event loop lays it out. The
        # setStretchFactor calls above keep this ratio on later resizes too.
        QTimer.singleShot(0, lambda: dictionary_area.setSizes([260, 640]))

        workspace.addWidget(right_panel)
        workspace.setStretchFactor(0, 52)
        workspace.setStretchFactor(1, 48)
        workspace.setSizes([int(target_width * 0.52), int(target_width * 0.48)])
        for pane in (self.image_panel, right_panel, self.entries_panel, self.details_panel):
            pane.setStyleSheet("QFrame#ocrReviewPane { background:#111f31; border:1px solid #263b53; border-radius:10px; }")
        root.addWidget(workspace, 1)

        # self.reading / self.meaning are intentionally hidden again as of
        # KANJILENS_POST_OCR_LAYOUT_V1_2 (see right_panel construction above);
        # the existing save/undo code paths that read and write them are
        # unchanged.
        self.meaning_status = QLabel(self)
        self.meaning_status.hide()

        footer = QHBoxLayout()
        self.save_list_combo = QComboBox()
        self.save_list_combo.setMinimumWidth(190)
        self.save_list_combo.setMinimumHeight(38)
        self.save_list_combo.setToolTip("Choose where the selected dictionary entry will be saved. Last choice is remembered.")
        self.main.register_list_target_combo(self.save_list_combo)
        self.refresh_lists_btn = make_button("↻")
        self.refresh_lists_btn.setMaximumWidth(40)
        self.refresh_lists_btn.setToolTip("Refresh word lists")
        self.save_list_btn = make_button("＋ Add selected entry to list", True)
        self.copy_text_btn = make_button("Copy OCR text")
        self.copy_text_btn.setMaximumWidth(132)
        self.copy_text_btn.setEnabled(False)
        self.copy_text_btn.setToolTip("Copy the complete recognized text from this OCR tab to the Windows clipboard")
        self.use_btn = make_button("Accept OCR text")
        self.cancel_btn = make_button("Close")
        footer.addWidget(self.save_list_combo, 1)
        footer.addWidget(self.refresh_lists_btn)
        footer.addWidget(self.save_list_btn)
        footer.addStretch(1)
        footer.addWidget(self.copy_text_btn)
        footer.addWidget(self.use_btn)
        footer.addWidget(self.cancel_btn)
        root.addLayout(footer)

        self._meaning_lookup_timer = QTimer(self)
        self._meaning_lookup_timer.setSingleShot(True)
        self._meaning_lookup_timer.setInterval(80)
        self._meaning_lookup_timer.timeout.connect(self._start_meaning_lookup)

        # Connect each control exactly once. Repeated connections caused the
        # initial OCR result population and lookup scheduling to run twice.
        self.tool_combo.currentTextChanged.connect(self._set_tool)
        self.brush_size.valueChanged.connect(self._set_brush_size)
        self.zoom_combo.currentIndexChanged.connect(self._apply_canvas_zoom)
        self.undo_btn.clicked.connect(self.canvas.undo)
        self.redo_btn.clicked.connect(self.canvas.redo)
        self.reset_btn.clicked.connect(self.canvas.clear_edits)
        self.result_text.textChanged.connect(self._on_result_text_changed)
        self.copy_text_btn.clicked.connect(self.copy_recognized_text)
        self.result_text.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.result_text.customContextMenuRequested.connect(self._show_result_text_context_menu)
        self.copy_all_shortcut = QShortcut(QKeySequence("Ctrl+Shift+C"), self)
        self.copy_all_shortcut.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        self.copy_all_shortcut.activated.connect(self._copy_all_recognized_text)
        self.reading.textChanged.connect(self._save_active_edits)
        self.meaning.textChanged.connect(self._on_meaning_changed)
        self.rescan_btn.clicked.connect(self.rescan)
        self.save_list_btn.clicked.connect(self.save_to_selected_list)
        self.refresh_lists_btn.clicked.connect(self.refresh_save_lists)
        self.use_btn.clicked.connect(self.use_result)
        self.cancel_btn.clicked.connect(self.request_close)

        self.refresh_save_lists()
        self._populate_variants(select_first=True)
        self.set_scan_loading(not bool(self._passes), "Recognizing text…" if not self._passes else "")
        for widget in [self, *self.findChildren(QWidget)]:
            widget.installEventFilter(self)
        self.setModal(False)
        QTimer.singleShot(0, self._apply_canvas_zoom)

    def request_close(self):
        if self._session_closed:
            return
        self._session_closed = True
        self.closeRequested.emit(self)

    def set_scan_loading(self, loading: bool, message: str = ""):
        self._scan_loading = bool(loading)
        have_results = bool(self._passes)
        self.use_btn.setEnabled(have_results and not self._scan_loading)
        self.save_list_btn.setEnabled(have_results and self.save_list_combo.count() > 0)
        self.rescan_btn.setEnabled(not self._rescan_busy and not self._scan_loading)
        if message:
            self.activity_status.setText(message)
            if hasattr(self, "top_status"):
                self.top_status.setText(message)

    def set_scan_status(self, message: str, pct: int = -1):
        if getattr(self, "_scan_loading", False):
            # Keep runtime/engine chatter out of the word definition field.
            text = str(message or "Recognizing…")
            if text.startswith("OCR ") and ": " in text:
                text = text.split(": ", 1)[1]
            self.activity_status.setText(text)
            if hasattr(self, "top_status"):
                self.top_status.setText(text)

    def append_scan_result(self, entry, index):
        index = int(index)
        if index < 0 or index >= 6:
            return
        self._save_active_edits()
        while len(self._passes) <= index:
            self._passes.append({"text": "", "reading": ""})
        self._passes[index] = dict(entry)
        if self._active_index is None:
            self._select_variant(index)
        self._update_pass_labels()
        self.activity_status.setText("Six recognition modes are being prepared…" if self._scan_loading else "Recognition mode ready.")
        have_results = any(str(item.get("text") or "").strip() for item in self._passes)
        self.use_btn.setEnabled(have_results and not self._scan_loading)
        self.save_list_btn.setEnabled(have_results and self.save_list_combo.count() > 0)

    def finish_scan(self, passes=None, elapsed=None):
        self._save_active_edits()
        for index, entry in enumerate(passes or []):
            if index >= 6:
                break
            if index < len(self._passes):
                existing = self._passes[index]
                merged = dict(entry)
                if index == self._active_index:
                    for key in ("text", "reading", "meaning"):
                        if key in existing:
                            merged[key] = existing[key]
                self._passes[index] = merged
            else:
                self._passes.append(dict(entry))
        self.set_scan_loading(False)
        self._update_pass_labels()
        if self._passes:
            self.activity_status.setText("All OCR modes are ready. Press Tab to cycle through the saved image and text results.")
            self.top_status.setText("Six-pass recognition complete")
            if self._active_index is None:
                self._select_variant(0)
            elif 0 <= self._active_index < len(self._passes):
                # Refresh the active canvas from the detached worker-prepared
                # pass image, preserving the user's edits to its OCR text.
                self._select_variant(self._active_index)
        else:
            self.activity_status.setText("No OCR passes were returned. Edit the screenshot and rescan.")
            self.top_status.setText("No OCR result · screenshot retained")
        have_results = any(str(item.get("text") or "").strip() for item in self._passes)
        self.use_btn.setEnabled(have_results)
        self.save_list_btn.setEnabled(have_results and self.save_list_combo.count() > 0)

    def set_scan_result(self, passes, elapsed=None):
        self.finish_scan(passes, elapsed)

    def set_scan_failed(self, message):
        self._scan_loading = False
        self._update_pass_labels()
        have_results = any(str(item.get("text") or "").strip() for item in self._passes)
        self.use_btn.setEnabled(have_results)
        self.save_list_btn.setEnabled(have_results and self.save_list_combo.count() > 0)
        self.rescan_btn.setEnabled(not self._rescan_busy)
        if have_results:
            self.activity_status.setText("Some OCR modes completed before the scan failed. Their saved results remain available with Tab.")
            self.top_status.setText("Partial six-pass results available")
        else:
            self.activity_status.setText("Recognition failed. The screenshot remains editable; try rescan.")
            self.top_status.setText("Recognition failed · screenshot retained")

    def refresh_save_lists(self):
        try:
            self.main.refresh_all_target_combos()
            self.save_list_btn.setEnabled(self.save_list_combo.count() > 0 and bool(self._passes))
            if not self.save_list_combo.count():
                self.activity_status.setText("Create a word list before saving.")
        except Exception:
            kb.log_exception("Could not load OCR Result Studio word-list destinations")
            self.activity_status.setText("Word lists could not be loaded. See kanjilens_fusion.log.")

    def copy_recognized_text(self):
        """Copy the complete recognized text from this OCR tab."""
        try:
            # Preserve the OCR field exactly, including leading/trailing spaces
            # and line breaks. Use strip() only to test whether it is empty.
            text = self.result_text.toPlainText()
            if not text.strip():
                self.activity_status.setText("There is no recognized text to copy yet.")
                return False
            clipboard = QApplication.clipboard()
            clipboard.setText(text)
            # Qt owns the platform clipboard integration; read back once so a
            # failed Windows clipboard write is reported instead of silently
            # pretending the user's copy succeeded.
            copied = clipboard.text()
            normalize_newlines = lambda value: str(value).replace("\r\n", "\n").replace("\r", "\n")
            if normalize_newlines(copied) != normalize_newlines(text):
                kb._klog.warning("OCR clipboard verification mismatch · expected_chars=%d actual_chars=%d", len(text), len(copied))
                self.activity_status.setText("Clipboard copy could not be verified. Try selecting the text and pressing Ctrl+C.")
                return False
            self.activity_status.setText(f"Copied {len(text)} characters to the clipboard.")
            kb._klog.info("Complete OCR result text copied to clipboard · chars=%d", len(text))
            return True
        except Exception as exc:
            kb._klog.error("Copying OCR result text to clipboard failed: %s", exc, exc_info=True)
            self.activity_status.setText("Copy failed. See kanjilens_fusion.log for details.")
            return False

    def _show_result_text_context_menu(self, position):
        menu = self.result_text.createStandardContextMenu()
        menu.addSeparator()
        action = menu.addAction("Copy all recognized OCR text")
        action.triggered.connect(lambda: self._copy_all_recognized_text())
        menu.exec(self.result_text.mapToGlobal(position))

    def _copy_all_recognized_text(self):
        self.copy_recognized_text()

    def _on_result_text_changed(self):
        # Keep the explicit clipboard action visibly available only when the
        # active result tab contains text. This avoids a silent no-op button.
        if hasattr(self, "copy_text_btn"):
            self.copy_text_btn.setEnabled(bool(self.result_text.toPlainText().strip()))
        self._save_active_edits()
        self._entries_timer.start()

    def _start_dictionary_entries_lookup(self):
        query = self.result_text.toPlainText().strip()
        self._entries_seq += 1
        seq = self._entries_seq
        self._dictionary_rows = []
        self.entries_list.clear()
        self._selected_dictionary_row = None
        if not query:
            self.entries_status.setText("No OCR text")
            self.selected_headword.setText("選択してください")
            self.selected_reading.setText("Reading appears here")
            self.details_status.setText("Select a dictionary entry from the middle list.")
            self.details_browser.setHtml(f"<div style='color:{C['muted']};padding:16px'>No recognized text is available in this OCR mode.</div>")
            self.save_list_btn.setEnabled(False)
            return
        self.entries_status.setText("Splitting text and searching dictionary…")
        self.details_status.setText("Dictionary entries are being prepared in the background.")
        self.save_list_btn.setEnabled(False)
        self.main.submit_task(
            f"ocr-dictionary-entries-{seq}",
            lambda q=query: _ocr_dictionary_entry_rows(q),
            lambda rows, s=seq, q=query: self._dictionary_entries_ready(s, q, rows),
            lambda error, s=seq, q=query: self._dictionary_entries_failed(s, q, error),
            lane="interactive",
        )

    @staticmethod
    def _make_entry_item(row):
        """One list row: word, reading and meaning with a clear visual order."""
        candidate = row.get("candidate") or {}
        source = str(candidate.get("surface") or row.get("headword") or "")
        head = str(row.get("headword") or source)
        reading = str(row.get("reading") or "")
        has_entry = bool(row.get("entry"))
        meaning = str(row.get("meaning") or "No dictionary match found")
        prefix = f"{source} → " if source and source != head else ""
        item = QListWidgetItem(f"{prefix}{head}   {reading}   {meaning[:180]}")
        item.setData(Qt.ItemDataRole.UserRole, row)
        item.setData(ResultRowDelegate.ROLE, (f"{prefix}{head}", reading, meaning[:240], "", not has_entry))
        item.setToolTip(f"Recognized: {source}\nHeadword: {head}\nReading: {reading}\n{meaning}")
        return item

    def _dictionary_entries_ready(self, seq, query, rows):
        if seq != self._entries_seq or query != self.result_text.toPlainText().strip():
            return
        self._dictionary_rows = list(rows or [])
        self.entries_list.clear()
        for row in self._dictionary_rows:
            self.entries_list.addItem(self._make_entry_item(row))
        matched = sum(1 for row in self._dictionary_rows if row.get("entry"))
        self.entries_status.setText(f"{matched} matches · {len(self._dictionary_rows)} entries")
        if self._dictionary_rows:
            self.entries_list.setCurrentRow(0)
            if not self.entries_list.selectedItems():
                self._on_dictionary_entry_selected()
        else:
            self.selected_headword.setText("該当なし")
            self.selected_reading.setText("")
            self.details_status.setText("No searchable Japanese words or phrases were detected.")
            self.details_browser.setHtml(f"<div style='color:{C['muted']};padding:16px'>Edit the OCR text or choose another OCR mode.</div>")
        selected = self._selected_dictionary_row or {}
        self.save_list_btn.setEnabled(bool(selected.get("entry")) and self.save_list_combo.count() > 0)
        # Local hits and unresolved terms are visible now. Try a bounded online
        # fallback separately so a slow network never delays first display.
        if any(not row.get("entry") for row in self._dictionary_rows):
            self.entries_status.setText(f"{matched} local matches · checking online for remaining entries…")
            self.main.submit_task(
                f"ocr-dictionary-online-{seq}",
                lambda snapshot=list(self._dictionary_rows): _ocr_dictionary_online_fallback(snapshot),
                lambda online_rows, s=seq, q=query: self._dictionary_online_entries_ready(s, q, online_rows),
                lambda error, s=seq: kb._klog.debug("OCR online dictionary fallback failed: %s", error),
                lane="interactive",
            )

    def _dictionary_online_entries_ready(self, seq, query, rows):
        if seq != self._entries_seq or query != self.result_text.toPlainText().strip():
            return
        previous = self._selected_dictionary_row or {}
        previous_candidate = (previous.get("candidate") or {}).get("surface")
        self._dictionary_rows = list(rows or [])
        self.entries_list.clear()
        selected_index = 0
        for index, row in enumerate(self._dictionary_rows):
            self.entries_list.addItem(self._make_entry_item(row))
            source = str((row.get("candidate") or {}).get("surface") or row.get("headword") or "")
            if previous_candidate and source == previous_candidate and row.get("entry"):
                selected_index = index
        if self._dictionary_rows:
            self.entries_list.setCurrentRow(selected_index)
            if not self.entries_list.selectedItems():
                self._on_dictionary_entry_selected()
        matched = sum(1 for row in self._dictionary_rows if row.get("entry"))
        self.entries_status.setText(f"{matched} matches · {len(self._dictionary_rows)} entries")
        selected = self._selected_dictionary_row or {}
        self.save_list_btn.setEnabled(bool(selected.get("entry")) and self.save_list_combo.count() > 0)

    def _dictionary_entries_failed(self, seq, query, error):
        if seq != self._entries_seq or query != self.result_text.toPlainText().strip():
            return
        self.entries_status.setText("Dictionary lookup failed")
        self.details_status.setText("See kanjilens_fusion.log for the lookup error.")
        kb._klog.error("OCR multi-entry dictionary lookup failed: %s", error)

    def _on_dictionary_entry_selected(self):
        items = self.entries_list.selectedItems()
        if not items:
            return
        row = items[0].data(Qt.ItemDataRole.UserRole)
        if not isinstance(row, dict):
            return
        self._selected_dictionary_row = row
        entry = row.get("entry")
        candidate = row.get("candidate") or {}
        head = str(row.get("headword") or candidate.get("surface") or "")
        reading = str(row.get("reading") or "")
        # Keep the hidden reading editor attached to the complete OCR pass;
        # the selected dictionary entry's reading is shown in selected_reading.
        self._meaning_loaded_query = str(candidate.get("surface") or head)
        self.selected_headword.setText(head or "—")
        self.selected_reading.setText(reading or "Reading unavailable")
        self.save_list_btn.setEnabled(self.save_list_combo.count() > 0)
        if not entry:
            self.details_status.setText("No exact dictionary entry was found for this recognized word.")
            self.details_browser.setHtml(
                f"<div style='color:{C['muted']};font-size:17px'>Recognized text: {self._escape_html(candidate.get('surface',''))}</div>"
                f"<div style='margin-top:12px;color:{C['muted']};font-size:15px'>Try correcting the OCR text or selecting another OCR mode.</div>"
            )
            return

        self._ocr_extra = None
        self._render_ocr_details()
        self.details_status.setText("Loading kanji readings, meanings and example sentences…")
        self._details_seq += 1
        detail_seq = self._details_seq
        entry_id = entry.get("id")

        def work():
            return {"breakdown": kb.kanji_breakdown(head),
                    "examples": kb.tatoeba_search(head, limit=3)}

        self.main.submit_task(
            f"ocr-entry-details-{detail_seq}", work,
            lambda data, s=detail_seq, h=head, eid=entry_id: self._ocr_entry_details_ready(s, h, eid, data),
            lambda error, s=detail_seq, h=head: self._ocr_entry_details_failed(s, h, error),
            lane="interactive",
        )

    @staticmethod
    def _escape_html(value):
        return (str(value or "").replace("&", "&amp;").replace("<", "&lt;")
                .replace(">", "&gt;").replace('"', "&quot;"))

    def _render_ocr_details(self, keep_scroll=False):
        """Definition panel, examples and the quiet kanji section for the selected row
        (the same layout as the main Dictionary page)."""
        row = self._selected_dictionary_row or {}
        entry = row.get("entry")
        if not entry:
            return
        candidate = row.get("candidate") or {}
        bar = self.details_browser.verticalScrollBar()
        position = bar.value() if keep_scroll else 0
        self.details_browser.setHtml(entry_detail_html(
            entry, getattr(self, "_ocr_extra", None), kb.dictionary_text_scale(),
            header=False, recognized=str(candidate.get("surface") or "")))
        if keep_scroll and position:
            QTimer.singleShot(0, lambda: bar.setValue(position))

    def _ocr_entry_details_ready(self, seq, head, entry_id, data):
        if seq != self._details_seq or not self._selected_dictionary_row:
            return
        if str(self._selected_dictionary_row.get("headword") or "") != str(head):
            return
        self._ocr_extra = data or {"breakdown": [], "examples": []}
        self._render_ocr_details(keep_scroll=True)
        kanji_count = len((self._ocr_extra.get("breakdown") or []))
        example_count = len((self._ocr_extra.get("examples") or []))
        self.details_status.setText(f"Dictionary entry {entry_id or ''} · {kanji_count} kanji · {example_count} examples")

    def _ocr_entry_details_failed(self, seq, head, error):
        if seq != self._details_seq:
            return
        self.details_status.setText("Kanji details could not be loaded; the dictionary meaning remains available.")
        kb._klog.error("OCR dictionary kanji details failed for %s: %s", head, error)
        self._ocr_extra = {"breakdown": [], "examples": []}
        self._render_ocr_details(keep_scroll=True)

    def _on_kanji_detail_anchor(self, url):
        parsed = url if isinstance(url, QUrl) else QUrl(str(url))
        if parsed.scheme().lower() == "toggle":
            kb.set_setting("dict_show_kanji_breakdown", not bool(kb.get_setting("dict_show_kanji_breakdown", True)))
            self._render_ocr_details(keep_scroll=True)
        else:
            self.main.open_text_link(parsed)

    def _on_meaning_changed(self):
        if self.meaning.toPlainText() != self._meaning_auto_value:
            self._meaning_user_edited = True
        self._save_active_edits()

    def _start_meaning_lookup(self):
        query = self.result_text.toPlainText().strip()
        if not query or (self._meaning_user_edited and self.meaning.toPlainText().strip()):
            return
        if self._meaning_loaded_query == query:
            return
        seq = self._meaning_seq
        self._meaning_inflight_query = query
        self.meaning_status.setText("Checking local Jitendex…")
        self.main.submit_task(
            f"ocr-meaning-local-{seq}",
            lambda q=query: _lookup_best_ocr_meaning(q, local_only=True),
            lambda result, s=seq, q=query: self._meaning_local_done(s, q, result),
            lambda error, s=seq, q=query: self._meaning_lookup_failed(s, q, error),
            lane="interactive",
        )

    def _meaning_local_done(self, seq, query, result):
        if seq != self._meaning_seq or query != self.result_text.toPlainText().strip():
            return
        if str((result or {}).get("meaning") or "").strip():
            self._meaning_lookup_done(seq, query, result)
            self.meaning_status.setText("Local dictionary result")
            return
        # No local definition: only now try the online/cache-expanded dictionary.
        self.meaning_status.setText("No local match · checking online dictionary…")
        self._meaning_inflight_query = query
        self.main.submit_task(
            f"ocr-meaning-online-{seq}",
            lambda q=query: _lookup_best_ocr_meaning(q, local_only=False),
            lambda value, s=seq, q=query: self._meaning_lookup_done(s, q, value),
            lambda error, s=seq, q=query: self._meaning_lookup_failed(s, q, error),
            lane="interactive",
        )

    def _meaning_lookup_done(self, seq, query, result):
        if seq != self._meaning_seq or query != self.result_text.toPlainText().strip():
            return
        self._meaning_inflight_query = ""
        self._meaning_loaded_query = query
        meaning = str((result or {}).get("meaning") or "").strip()
        matched = str((result or {}).get("matched_word") or "").strip()
        if not self._meaning_user_edited:
            self._meaning_auto_value = meaning
            self.meaning.blockSignals(True)
            self.meaning.setPlainText(meaning)
            self.meaning.blockSignals(False)
            self._save_active_edits()
        if meaning:
            self.meaning_status.setText(f"Definition found{(' · ' + matched) if matched and matched != query else ''}")
        else:
            self.meaning_status.setText("No definition found. You can enter one manually.")
        if self._pending_save and self._pending_save_query == query:
            self._pending_save = False
            self._pending_save_query = ""
            self.save_to_selected_list()

    def _meaning_lookup_failed(self, seq, query, error):
        if seq != self._meaning_seq or query != self.result_text.toPlainText().strip():
            return
        self._meaning_inflight_query = ""
        self._meaning_loaded_query = query
        self.meaning_status.setText("Dictionary unavailable; enter a meaning manually if needed.")
        kb._klog.debug("OCR dictionary lookup failed for %r: %s", query, error)
        if self._pending_save and self._pending_save_query == query:
            self._pending_save = False
            self._pending_save_query = ""
            self.save_to_selected_list()

    def save_to_selected_list(self):
        self._save_active_edits()
        if self._active_index is None or not self._passes:
            QMessageBox.information(self, "No OCR result", "Choose an available OCR mode first.")
            return
        row = self._selected_dictionary_row
        if not row:
            QMessageBox.information(self, "Select an entry", "Choose a dictionary entry from the middle list first.")
            return
        if not row.get("entry"):
            QMessageBox.information(self, "No dictionary entry", "This OCR word has no exact dictionary match and cannot be saved as a dictionary word yet.")
            return
        list_id = self.save_list_combo.currentData()
        list_name = self.save_list_combo.currentText().strip()
        if list_id is None:
            QMessageBox.information(self, "No word list", "Create a word list first.")
            return
        text = str(row.get("headword") or "").strip()
        reading = str(row.get("reading") or "").strip()
        meaning = str(row.get("meaning") or "").strip()
        if not text:
            QMessageBox.information(self, "No Japanese word", "The selected dictionary entry has no headword.")
            return
        self.main.remember_list_target(int(list_id), self.save_list_combo)
        self.save_list_btn.setEnabled(False)
        self.activity_status.setText(f"Saving {text} to {list_name} in the background…")
        self.main.submit_task(
            f"save-ocr-studio-word-{time.time_ns()}",
            lambda lid=int(list_id), jp=text, rd=reading, m=meaning: kb.db_save_word(lid, jp, rd, m, notes=""),
            lambda saved, jp=text, rd=reading, name=list_name, lid=int(list_id): self._ocr_studio_word_saved(saved, jp, rd, name, lid),
            self._ocr_studio_word_save_failed)

    def _ocr_studio_word_saved(self, saved, text, reading, list_name, list_id):
        self.save_list_btn.setEnabled(bool(self._selected_dictionary_row and self._selected_dictionary_row.get("entry")) and self.save_list_combo.count() > 0)
        if not saved:
            QMessageBox.information(self, "Already saved", f"{text} is already in {list_name}.")
            self.meaning_status.setText(f"Already in {list_name}.")
            return
        self.resultChosen.emit(text, reading, None, "OCR")
        self.main.lists_page._needs_refresh = True
        if self.main.lists_page.current_list_id() == int(list_id):
            self.main.lists_page.refresh_words()
        self.main.kick_auto_sentence_queue()
        self.activity_status.setText(f"Added {text} to {list_name}.")
        self.main.set_status(f"Added OCR word to {list_name}")

    def _ocr_studio_word_save_failed(self, error):
        self.save_list_btn.setEnabled(bool(self._passes) and self.save_list_combo.count() > 0)
        kb._klog.error("Saving OCR Result Studio word failed: %s", error)
        QMessageBox.warning(self, "Save failed", "Could not save this word. See kanjilens_fusion.log.")

    def eventFilter(self, watched, event):
        if event.type() == QEvent.Type.KeyPress:
            key = event.key()
            modifiers = event.modifiers()
            ctrl = bool(modifiers & Qt.KeyboardModifier.ControlModifier)
            shift = bool(modifiers & Qt.KeyboardModifier.ShiftModifier)
            if key in (Qt.Key.Key_Tab, Qt.Key.Key_Backtab):
                # Ctrl+Tab belongs to the outer browser-like result tabs; bare
                # Tab / Shift+Tab switch the six OCR image-recognition passes.
                if ctrl:
                    host = self.window()
                    if shift or key == Qt.Key.Key_Backtab:
                        if hasattr(host, "previous_tab"):
                            host.previous_tab()
                            return True
                    elif hasattr(host, "next_tab"):
                        host.next_tab()
                        return True
                    return False
                # Qt normally reports Shift+Tab as Key_Backtab, not Key_Tab.
                # Catch both so cycling always wins over ordinary focus traversal.
                if shift or key == Qt.Key.Key_Backtab:
                    self.previous_variant()
                else:
                    self.next_variant()
                return True
            if ctrl and key == Qt.Key.Key_Y:
                self.canvas.redo()
                return True
            if ctrl and key == Qt.Key.Key_Z and not shift:
                focus = QApplication.focusWidget()
                text_has_focus = bool(focus) and (
                    focus is self.result_text or focus is self.reading or focus is self.meaning or
                    self.result_text.isAncestorOf(focus) or self.reading.isAncestorOf(focus) or self.meaning.isAncestorOf(focus)
                )
                if text_has_focus:
                    return False
                self.canvas.undo()
                return True
            if ctrl and shift and key == Qt.Key.Key_R:
                self.rescan(); return True
            if key == Qt.Key.Key_F5:
                self.rescan(); return True
            if ctrl and key == Qt.Key.Key_S:
                self.save_to_selected_list(); return True
            if key == Qt.Key.Key_Escape:
                self.request_close(); return True
        return super().eventFilter(watched, event)

    def previous_variant(self):
        count = len(self._passes)
        if count:
            current = self._active_index if self._active_index is not None else 0
            self._select_variant((current - 1) % count)

    def next_variant(self):
        count = len(self._passes)
        if count:
            current = self._active_index if self._active_index is not None else -1
            self._select_variant((current + 1) % count)

    def _visible_variant_indices(self):
        # Keep all six saved pass slots, including duplicate or empty OCR text.
        # Lens 7's Tab viewer cycles modes, not just unique recognition strings.
        return list(range(min(6, len(self._passes))))

    def _update_pass_labels(self):
        count = len(self._visible_variant_indices())
        if self._active_index is not None and self._active_index < count:
            entry = self._passes[self._active_index]
            key = str(entry.get("key") or chr(ord("A") + self._active_index))
            name = str(entry.get("name") or f"Pass {key}")
            self.filter_current_label.setText(name)
            self.filter_current_label.setToolTip(f"Pass {key} is selected. Tab moves forward; Shift+Tab moves backward.")
            self.filter_status_label.setText(f"{self._active_index + 1}/6 · Tab / Shift+Tab")
            self.variant_count.setText(f"{count} / 6")
        else:
            self.filter_current_label.setText("Waiting for six-pass scan…" if self._scan_loading else "No OCR mode selected")
            self.filter_status_label.setText("Tab: next · Shift+Tab: previous")
            self.variant_count.setText(f"{count} / 6")

    def _apply_canvas_zoom(self, *_):
        try:
            scale = self.zoom_combo.currentData()
            if scale is None:
                viewport = self.canvas_scroll.viewport().size()
                sx = max(1, viewport.width() - 8) / max(1, self.canvas._base.width)
                sy = max(1, viewport.height() - 8) / max(1, self.canvas._base.height)
                scale = max(0.02, min(sx, sy, 6.0))
            self.canvas.set_display_scale(float(scale))
            self.canvas_scroll.horizontalScrollBar().setValue(0)
            self.canvas_scroll.verticalScrollBar().setValue(0)
        except Exception:
            kb.log_exception("Updating OCR editor zoom failed")

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if hasattr(self, "zoom_combo") and self.zoom_combo.currentData() is None:
            QTimer.singleShot(0, self._apply_canvas_zoom)

    def _set_tool(self, text):
        self.canvas.tool = text

    def _set_brush_size(self, value):
        self.canvas.brush_size = int(value)
        self.brush_label.setText(f"{value} px")

    def _save_active_edits(self, *_):
        if self._active_index is None or self._active_index >= len(self._passes):
            return
        self._passes[self._active_index]["text"] = self.result_text.toPlainText()
        self._passes[self._active_index]["reading"] = self.reading.text()
        if not hasattr(self, "_selected_dictionary_row") or not self._selected_dictionary_row:
            self._passes[self._active_index]["meaning"] = self.meaning.toPlainText()

    def _populate_variants(self, select_first=False, select_index=None):
        indices = self._visible_variant_indices()
        if not indices:
            self._active_index = None
            self._update_pass_labels()
            return
        if select_index is None:
            if select_first or self._active_index is None:
                select_index = indices[0]
            else:
                select_index = self._active_index
        if select_index not in indices:
            select_index = indices[0]
        if self._active_index != select_index:
            self._select_variant(select_index)
        else:
            self._update_pass_labels()

    def _select_variant(self, index):
        try:
            idx = int(index)
        except (TypeError, ValueError):
            return
        if not (0 <= idx < len(self._passes)):
            return
        self._save_active_edits()
        self._active_index = idx
        entry = self._passes[idx]
        # Switch the main screenshot canvas to this precomputed filter image.
        # The original base image and annotation coordinates remain unchanged.
        display_qimage = entry.get("display_qimage")
        if isinstance(display_qimage, QImage) and not display_qimage.isNull():
            self.canvas.set_display_qimage(display_qimage)
        elif entry.get("image") is not None:
            self.canvas.set_display_image(entry.get("image"))
        else:
            self.canvas.set_display_image(None)
        self._update_pass_labels()
        self._meaning_seq += 1
        self._meaning_lookup_timer.stop()
        self._meaning_inflight_query = ""
        self._entries_timer.stop()
        self._entries_seq += 1
        self._selected_dictionary_row = None
        self.save_list_btn.setEnabled(False)
        self.entries_list.clear()
        self.entries_status.setText("Preparing entries for this OCR mode…")
        self._pending_save = False
        self._pending_save_query = ""
        self.result_text.blockSignals(True)
        self.reading.blockSignals(True)
        self.meaning.blockSignals(True)
        self.result_text.setPlainText(str(entry.get("text") or ""))
        self.reading.setText(str(entry.get("reading") or ""))
        self._meaning_auto_value = str(entry.get("meaning") or "")
        self._meaning_user_edited = False
        self.meaning.setPlainText(self._meaning_auto_value)
        self.result_text.blockSignals(False)
        self.reading.blockSignals(False)
        self.meaning.blockSignals(False)
        # Variant switches intentionally block textChanged while restoring a
        # saved pass, so update the copy action explicitly here.
        self.copy_text_btn.setEnabled(bool(self.result_text.toPlainText().strip()))
        query = self.result_text.toPlainText().strip()
        self._meaning_loaded_query = query if self._meaning_auto_value else ""
        if query:
            self._entries_timer.start()
        else:
            self._start_dictionary_entries_lookup()

    def rescan(self):
        if self._rescan_busy or getattr(self, "_scan_loading", False):
            return
        self._save_active_edits()
        snapshot = self.canvas.snapshot_edits()
        self._rescan_busy = True
        self.rescan_btn.setEnabled(False)
        self.activity_status.setText("Running all six OCR modes on the marked image…")
        self.main.set_ocr_status("scanning", "OCR is reprocessing all six modes in the background.")
        self.main.set_status("OCR six-mode rescan running in background")
        kb._klog.info("OCR edited-image rescan queued on serialized OCR lane · tab=%s", self.windowTitle())
        def work():
            started = time.perf_counter()
            edited = kb.ocr_compose_edits(snapshot)
            passes = kb.ocr_run_passes(edited)
            passes = prepare_ocr_pass_display_images(passes)
            return {"passes": passes, "elapsed": time.perf_counter() - started}
        self.main.submit_task(
            f"ocr-rescan-{time.time_ns()}", work, self._rescan_done, self._rescan_failed,
            lane="ocr",
        )

    def _rescan_done(self, result):
        self._rescan_busy = False
        incoming = [dict(p) for p in (result.get("passes", []) if isinstance(result, dict) else result or [])]
        self._save_active_edits()
        self._passes = incoming
        self._active_index = None
        self._populate_variants(select_first=True)
        self.set_scan_loading(False)
        self.rescan_btn.setEnabled(True)
        self.activity_status.setText("All six modes rescanned. Press Tab to cycle through the saved results.")
        self.main.set_ocr_status("ready", "Japanese OCR engine is loaded and ready for another capture.")
        self.main.set_status("OCR six-mode edited-image rescan complete")
        kb._klog.info("OCR edited-image rescan completed · tab=%s passes=%d", self.windowTitle(), len(incoming))

    def _rescan_failed(self, error):
        self._rescan_busy = False
        self.rescan_btn.setEnabled(True)
        self.activity_status.setText("Rescan failed. The screenshot remains editable; try again.")
        kb._klog.error("OCR edited-image rescan failed · tab=%s · %s", self.windowTitle(), error)
        self.main.set_ocr_status("ready" if kb._ocr_ready else "failed", "OCR engine is loaded." if kb._ocr_ready else "OCR engine is unavailable; see kanjilens_fusion.log.")
        kb._klog.error("OCR rescan failed: %s", error)

    def use_result(self):
        self._save_active_edits()
        if self._active_index is None or not self._passes:
            QMessageBox.information(self, "No OCR result", "Choose an available text option first.")
            return
        text = self.result_text.toPlainText().strip()
        if not text:
            QMessageBox.information(self, "No Japanese text", "Correct the text or select a different option.")
            return
        self.resultChosen.emit(text, self.reading.text().strip(), None, "OCR")
        self.request_close()


class OCRResultStudioWindow(QDialog):
    """Browser-like host for multiple independent OCR review sessions."""
    def __init__(self, main):
        # No owner window. A dialog that is *owned* by the main window is always stacked
        # above it and is hidden/minimized with it, so the two could never be used side
        # by side. This is a free-standing window instead (own taskbar button).
        super().__init__(None)
        self.main = main
        self._placed = False
        self.setWindowTitle("KanjiLens · OCR Result Studio")
        self.setWindowFlags(Qt.WindowType.Window | Qt.WindowType.WindowTitleHint |
                            Qt.WindowType.WindowSystemMenuHint | Qt.WindowType.WindowMinimizeButtonHint |
                            Qt.WindowType.WindowMaximizeButtonHint | Qt.WindowType.WindowCloseButtonHint)
        self.setWindowIcon(main.windowIcon())
        self.setAttribute(Qt.WidgetAttribute.WA_QuitOnClose, False)   # closing it never quits the app
        self.setModal(False)
        self.resize(1308, 830)
        self.setMinimumSize(1180, 700)
        root = QVBoxLayout(self)
        root.setContentsMargins(8, 8, 8, 8)
        root.setSpacing(0)
        self.tabs = QTabWidget(self)
        self.tabs.setDocumentMode(True)
        self.tabs.setMovable(True)
        self.tabs.setTabsClosable(True)
        self.tabs.setUsesScrollButtons(True)
        self.tabs.tabCloseRequested.connect(self._close_tab_at)
        self.tabs.setStyleSheet(
            "QTabWidget::pane { border:1px solid #263b53; background:#091321; border-radius:8px; }"
            "QTabBar::tab { background:#111f31; color:#9cafc5; padding:10px 18px; "
            "margin-right:3px; border:1px solid #263b53; border-bottom:0; "
            "border-top-left-radius:7px; border-top-right-radius:7px; min-width:120px; }"
            "QTabBar::tab:selected { background:#17283d; color:#eaf2fb; "
            "border-color:#55d6be; }"
            "QTabBar::close-button { subcontrol-position:right; }"
        )
        root.addWidget(self.tabs, 1)
        self.tabs.currentChanged.connect(self._update_title)
        self._shortcut_next = QShortcut(QKeySequence("Ctrl+Tab"), self)
        self._shortcut_next.activated.connect(self.next_tab)
        self._shortcut_previous = QShortcut(QKeySequence("Ctrl+Shift+Tab"), self)
        self._shortcut_previous.activated.connect(self.previous_tab)
        self._shortcut_close = QShortcut(QKeySequence("Ctrl+W"), self)
        self._shortcut_close.activated.connect(self.close_current_tab)

    def add_result_page(self, page, title):
        # A QDialog can also act as a QWidget. Remove its top-level Dialog flag
        # before inserting it into the tab stack so it is a real tab page.
        page.setWindowFlags(Qt.WindowType.Widget)
        page.setModal(False)
        index = self.tabs.addTab(page, str(title))
        self.tabs.setCurrentIndex(index)
        page.show()
        self._update_title(index)
        self._place_once()
        self.show()
        self.raise_()
        self.activateWindow()
        return index

    def _place_once(self):
        """First open: put the window on a different monitor than the main window when there
        is one, otherwise centred on the main window's screen. Later opens keep wherever the
        user moved it."""
        if self._placed:
            return
        self._placed = True
        try:
            screens = QApplication.screens()
            main_screen = self.main.screen()
            target = next((sc for sc in screens if sc is not main_screen), main_screen)
            area = target.availableGeometry()
            width = min(self.width(), area.width())
            height = min(self.height(), area.height())
            self.resize(width, height)
            self.move(area.x() + (area.width() - width) // 2, area.y() + (area.height() - height) // 2)
        except Exception:
            kb._klog.debug("Could not place the OCR result window", exc_info=True)

    def reject(self):
        # Esc must close through closeEvent so every OCR tab is released properly.
        self.close()

    def current_page(self):
        widget = self.tabs.currentWidget()
        return widget if isinstance(widget, OCRResultDialog) else None

    def page_for_index(self, index):
        widget = self.tabs.widget(int(index))
        return widget if isinstance(widget, OCRResultDialog) else None

    def close_page(self, page):
        index = self.tabs.indexOf(page)
        if index < 0:
            return
        self.tabs.removeTab(index)
        try:
            page.setParent(None)
            page.deleteLater()
        except RuntimeError:
            pass
        self._update_title(self.tabs.currentIndex())
        if self.tabs.count() == 0:
            self.hide()

    def _close_tab_at(self, index):
        page = self.page_for_index(index)
        if page is not None:
            page.request_close()

    def close_current_tab(self):
        page = self.current_page()
        if page is not None:
            page.request_close()

    def next_tab(self):
        count = self.tabs.count()
        if count > 1:
            self.tabs.setCurrentIndex((self.tabs.currentIndex() + 1) % count)

    def previous_tab(self):
        count = self.tabs.count()
        if count > 1:
            self.tabs.setCurrentIndex((self.tabs.currentIndex() - 1) % count)

    def _update_title(self, _index=-1):
        page = self.current_page()
        if page is None:
            self.setWindowTitle("KanjiLens · OCR Result Studio")
        else:
            self.setWindowTitle(f"KanjiLens · OCR Result Studio · {self.tabs.tabText(self.tabs.currentIndex())}")

    def closeEvent(self, event):
        # Closing the Studio window closes every tab/session; a future capture
        # can create and show a fresh Studio window without restarting the app.
        pages = [self.page_for_index(i) for i in range(self.tabs.count())]
        for page in pages:
            if page is not None:
                page.request_close()
        event.accept()


class OCRPage(QWidget):
    def __init__(self, main):
        super().__init__()
        self.main = main
        self._overlays = []
        self._live_capture_mode = False
        self._busy = False
        self._capture_preparing = False
        self._capture_active = False  # true from first trigger until cancel/result close
        self._last_capture_request_at = 0.0
        self._inference_running = False
        self._capture_warmup_started = False
        self._capture_warmed = False
        self._model_warmup_started = False
        self._ocr_sequence = 0
        self._last_image = None
        self._last_image_path = ""
        self._last_region = None
        self._capture_started_at = 0.0
        self._capture_generation = 0
        self._result_dialog = None  # currently selected tab; retained for older UI helpers
        self._result_studio = None
        self._ocr_sessions = {}  # sequence -> independently editable OCRResultDialog page
        self._inference_sessions = set()
        self._scan_started_by_session = {}
        self._screen_cache = []
        self._connected_screen_ids = set()
        self._progress_signals = OCRProgressSignals(self)
        self._progress_signals.progress.connect(self._model_progress)
        self._progress_signals.pass_ready.connect(self._on_ocr_pass_ready)
        self._scan_started_at = 0.0
        self._scan_heartbeat = QTimer(self)
        self._scan_heartbeat.setInterval(1000)
        self._scan_heartbeat.timeout.connect(self._scan_heartbeat_tick)
        # Keeps the OCR runtime (weights, kernels, allocator pools) resident while
        # the app sits in the tray, so the first scan after a long idle period is as
        # fast as the tenth. Only runs when nothing else is happening.
        self._ocr_keep_warm_timer = QTimer(self)
        self._ocr_keep_warm_timer.setInterval(150_000)
        self._ocr_keep_warm_timer.timeout.connect(self._ocr_keep_warm_tick)
        self._ocr_keep_warm_pending = False
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(12)
        root.addWidget(make_heading("OCR Capture Controller", "Internal capture controller for the global shortcut and Capture OCR button. Each new capture opens its own tab in OCR Result Studio."))
        controls = card(name="surface")
        cl = QHBoxLayout(controls)
        cl.setContentsMargins(16, 12, 16, 12)
        self.capture_btn = make_button("⌗ Capture from any monitor", True)
        self.capture_btn.setMinimumWidth(220)
        self.clear_btn = make_button("Clear text")
        self.status = QLabel("Use the Capture OCR button, or the global hotkey set in Settings, or the one below.")
        self.status.setWordWrap(True)
        self.status.setObjectName("subtleLabel")
        cl.addWidget(self.capture_btn)
        cl.addWidget(self.clear_btn)
        cl.addWidget(self.status, 1)
        root.addWidget(controls)
        text_card = card(name="surface")
        tc = QVBoxLayout(text_card)
        tc.setContentsMargins(16, 13, 16, 15)
        tc.addWidget(QLabel("SELECTED RESULT · EDITABLE"))
        self.text = QPlainTextEdit()
        self.text.setPlaceholderText("Chosen OCR text appears here after you use a result from OCR Result Studio.")
        self.text.setMinimumHeight(160)
        large_japanese(self.text, 24)
        tc.addWidget(self.text, 1)
        readrow = QHBoxLayout()
        readrow.addWidget(QLabel("Reading"))
        self.reading = QLineEdit()
        self.reading.setPlaceholderText("Hiragana reading (editable)")
        readrow.addWidget(self.reading, 1)
        tc.addLayout(readrow)
        actions = QHBoxLayout()
        self.lookup_btn = make_button("Open in Dictionary", True)
        self.save_btn = make_button("Save to Word List")
        self.history_btn = make_button("View OCR History")
        actions.addWidget(self.lookup_btn); actions.addWidget(self.save_btn); actions.addWidget(self.history_btn); actions.addStretch(1)
        tc.addLayout(actions)
        root.addWidget(text_card, 1)
        self.capture_btn.clicked.connect(self.begin_capture)
        self.clear_btn.clicked.connect(self.clear)
        self.lookup_btn.clicked.connect(self.lookup_text)
        self.save_btn.clicked.connect(self.save_to_list)
        self.history_btn.clicked.connect(lambda: self.main.switch_page("history"))
        # The primary Windows path is a resident native selector backed by
        # one-shot MSS virtual-desktop snapshots. Keep cached Qt geometry for the Qt fallback
        # and for the repeat-region workflow on every platform.
        self._refresh_screen_cache()
        app = QApplication.instance()
        try:
            app.screenAdded.connect(self._screen_configuration_changed)
            app.screenRemoved.connect(self._screen_configuration_changed)
        except Exception:
            kb._klog.debug("Could not subscribe to display topology changes", exc_info=True)
        self.refresh_hotkey_labels(
            describe_hotkey_combo(kb.get_hotkey("capture", HOTKEY_DEFAULTS["capture"])),
            describe_hotkey_combo(kb.get_hotkey("search", HOTKEY_DEFAULTS["search"])))

    def refresh_hotkey_labels(self, capture_label, search_label):
        self.status.setText(
            f"Use {capture_label} or the Capture OCR button to read text on screen, and {search_label} to open the dictionary search. "
            "Compare passes, edit the screenshot, and save directly from OCR Result Studio.")

    def _refresh_screen_cache(self):
        """Snapshot display geometry once; hotkey callbacks never query QScreen."""
        app = QApplication.instance()
        rows = []
        primary = app.primaryScreen() if app else None
        for index, screen in enumerate(app.screens() if app else []):
            try:
                geo = screen.geometry()
                screen_key = id(screen)
                if screen_key not in self._connected_screen_ids:
                    try:
                        screen.geometryChanged.connect(self._screen_configuration_changed)
                        self._connected_screen_ids.add(screen_key)
                    except Exception:
                        pass
                rows.append({"spec": {
                    "name": str(screen.name()), "x": int(geo.x()), "y": int(geo.y()),
                    "width": int(geo.width()), "height": int(geo.height()),
                    "device_pixel_ratio": float(screen.devicePixelRatio()),
                    "primary": screen is primary,
                    "index": index,
                }})
            except RuntimeError:
                continue
        self._screen_cache = rows
        kb._klog.info("OCR screen topology cache refreshed: displays=%d geometries=%s",
                      len(rows), [(x["spec"]["name"], x["spec"]["width"], x["spec"]["height"]) for x in rows])

    def _screen_configuration_changed(self, *_args):
        # Geometry refreshes are debounced and never run inside the hotkey handler.
        QTimer.singleShot(300, self._refresh_screen_cache)

    def _cached_screen_specs(self):
        # Do not call QScreen.geometry()/name() here. On this machine a geometry
        # getter blocked the Qt thread for 5.35 seconds despite a warm screen cache.
        return [dict(row["spec"]) for row in tuple(self._screen_cache) if row.get("spec")]

    def prewarm_capture_backend(self):
        """Warm the same on-demand MSS capture path used by the native selector."""
        if self._capture_warmup_started or self._capture_warmed:
            return
        self._capture_warmup_started = True
        kb._klog.info("OCR on-demand MSS capture backend startup warm-up queued")
        self.main.submit_task(
            f"ocr-capture-warmup-startup-{time.time_ns()}",
            kb.ocr_prewarm_capture,
            self._capture_warmup_done,
            self._capture_warmup_failed,
            lane="capture",
        )

    def _capture_warmup_done(self, result):
        self._capture_warmup_started = False
        self._capture_warmed = True
        kb._klog.info("OCR capture backend is warm before user shortcut · %s", result)

    def _capture_warmup_failed(self, error):
        self._capture_warmup_started = False
        kb._klog.warning("OCR capture backend startup warm-up failed; it will initialize on first capture: %s", error)

    def prewarm_ocr_model(self):
        """Load Manga OCR itself (not just the screenshot backend) in the
        background shortly after startup, on the same dedicated 'ocr' lane
        real inference uses - so it's serialized with, never concurrent
        with, an actual capture. Previously this only ever happened lazily
        on the user's first capture, which meant the first real OCR attempt
        of every session paid the full cold-start cost (observed at ~88s:
        ~60s to import torch, ~13s to construct the model) while the user
        waited with the result dialog already open. ocr_load_models() is
        idempotent and lock-protected (checked against _ocr_ready), so if a
        real capture is requested before this finishes, it simply waits on
        the same load already in progress rather than starting a second one.
        """
        if self._model_warmup_started or kb._ocr_ready:
            return
        self._model_warmup_started = True
        kb._klog.info("OCR model startup warm-up queued on the ocr lane")
        # status_cb runs on the background worker thread, so it must go
        # through the same Qt signal the lazy-load path uses (progress.emit,
        # queued-connected to _model_progress) rather than call a
        # main-thread/widget-touching method directly from here.
        self.main.submit_task(
            f"ocr-model-warmup-startup-{time.time_ns()}",
            lambda: kb.ocr_load_models(
                lambda item: self._progress_signals.progress.emit(-1, item[0], int(item[1]))),
            self._model_warmup_done,
            self._model_warmup_failed,
            lane="ocr",
        )

    def _model_warmup_done(self, result):
        self._model_warmup_started = False
        kb._klog.info("OCR model is warm before user capture · %s · %s", result, kb.ocr_runtime_summary())
        if not self._ocr_keep_warm_timer.isActive():
            self._ocr_keep_warm_timer.start()

    def _ocr_keep_warm_tick(self):
        if not kb.get_setting("ocr_keep_warm", True):
            return
        if (self._ocr_keep_warm_pending or not kb._ocr_ready or self._inference_sessions
                or self._capture_active or self._capture_preparing):
            return
        self._ocr_keep_warm_pending = True

        def finished(_value=None):
            self._ocr_keep_warm_pending = False

        self.main.submit_task(
            f"ocr-keep-warm-{time.time_ns()}", kb.ocr_keep_warm, finished, finished, lane="ocr",
        )

    def _model_warmup_failed(self, error):
        self._model_warmup_started = False
        kb._klog.warning("OCR model startup warm-up failed; it will retry on first capture: %s", error)

    def _model_progress(self, sequence, message, pct):
        if pct == 101:
            self.main.set_ocr_status("scanning", message)
        elif pct < 0:
            self.main.set_ocr_status("failed", message)
        elif pct >= 100:
            self.main.set_ocr_status("ready", message)
        else:
            self.main.set_ocr_status("loading", message)
        dialog = self._ocr_sessions.get(int(sequence)) if int(sequence) >= 0 else None
        if dialog is not None and not getattr(dialog, "_session_closed", False):
            dialog.set_scan_status(message, 99 if pct == 101 else pct)

    def _scan_heartbeat_tick(self):
        active = False
        now = time.perf_counter()
        for sequence, dialog in list(self._ocr_sessions.items()):
            if not getattr(dialog, "_scan_loading", False):
                continue
            active = True
            started = self._scan_started_by_session.get(sequence, now)
            elapsed = max(0, int(now - started))
            if not kb._ocr_ready:
                dialog.set_scan_status(
                    f"The Japanese OCR model is initializing in the background ({elapsed}s elapsed). "
                    "The screenshot editor remains interactive."
                )
            else:
                dialog.set_scan_status(
                    f"OCR is processing this capture in the background ({elapsed}s elapsed)."
                )
        if not active:
            self._scan_heartbeat.stop()

    def begin_capture(self, trigger_received_at=0.0):
        """Start the app-owned frozen MSS selector; use the Qt path if native setup is unavailable."""
        native = getattr(self.main, "_native_hotkeys", None)
        requested_at = float(trigger_received_at or time.perf_counter())
        if os.name == "nt" and native is not None:
            started = native.request_native_snip(requested_at)
            if started:
                self.status.setText("Select the Japanese text · native capture is ready.")
                return
            kb._klog.info("Native desktop selector not ready for this request; using KanjiLens selector fallback")
        if not self._screen_cache:
            self._refresh_screen_cache()
        self._begin_capture_custom(requested_at)

    def _begin_inference(self, image, requested_at=0.0):
        """Queue OCR for `image` right now and return a handle for the result tab.

        Inference used to start only after the result window had been built and
        painted (plus a 35 ms delay). The window build is the slow part on a busy
        machine, so the model now starts first and the tab attaches when ready.
        Results that arrive before the tab exists are held and retried briefly."""
        self._ocr_sequence += 1
        sequence = self._ocr_sequence
        started = time.perf_counter()
        self._scan_started_at = started  # retained for compatibility with existing status helpers
        self._scan_started_by_session[sequence] = started
        self._inference_sessions.add(sequence)
        self._inference_running = True
        holder = {"dialog": None, "abandoned": False}

        def work():
            load_elapsed = 0.0
            if not kb._ocr_ready:
                load_started = time.perf_counter()
                if not kb.ocr_load_models(
                        lambda item, s=sequence: self._progress_signals.progress.emit(s, item[0], int(item[1]))):
                    raise RuntimeError("Manga OCR could not initialize. Check kanjilens_fusion.log.")
                load_elapsed = time.perf_counter() - load_started
            self._progress_signals.progress.emit(sequence, "Recognizing all six OCR modes in one batch", 101)
            scan_started = time.perf_counter()
            passes = kb.ocr_run_passes(image)
            passes = prepare_ocr_pass_display_images(passes)
            inference_elapsed = time.perf_counter() - scan_started
            return {"passes": passes, "elapsed": time.perf_counter() - started,
                    "model_load_elapsed": load_elapsed, "inference_elapsed": inference_elapsed,
                    "size": image.size, "sequence": sequence}

        kb._klog.info(
            "OCR inference queued immediately on selection · sequence=%d size=%sx%s hotkey_to_queue_ms=%.1f",
            sequence, image.width, image.height,
            (time.perf_counter() - float(requested_at)) * 1000.0 if requested_at else -1.0,
        )
        self.main.submit_task(
            f"ocr-infer-{sequence}-{time.time_ns()}", work,
            lambda value, s=sequence, h=holder: self._deliver_ocr_result("done", value, s, h),
            lambda error, s=sequence, h=holder: self._deliver_ocr_result("error", error, s, h),
            lane="ocr",
        )
        return {"sequence": sequence, "holder": holder, "started": started}

    def _deliver_ocr_result(self, kind, payload, sequence, holder, attempt=0):
        dialog = holder.get("dialog")
        if dialog is None and not holder.get("abandoned") and attempt < 40:
            # The result tab is still being built (or failed to build): retry for up to ~2 s.
            QTimer.singleShot(50, lambda: self._deliver_ocr_result(kind, payload, sequence, holder, attempt + 1))
            return
        handler = self._on_ocr_done if kind == "done" else self._on_ocr_error
        handler(payload, sequence, dialog)

    @Slot(object, int, float)
    def _native_snip_ready(self, result, generation, requested_at):
        """Receive the in-memory frozen MSS crop and enter the existing OCR flow."""
        native = getattr(self.main, "_native_hotkeys", None)
        prestarted = None
        try:
            if self._capture_preparing:
                kb._klog.warning("Discarding native snip image because another capture is still being prepared")
                return
            # Start OCR first: everything below (tray restore, bookkeeping, building
            # the result tab) now overlaps with inference instead of delaying it.
            early_image = result.get("image")
            if early_image is not None:
                prestarted = self._begin_inference(early_image, requested_at)
            # A capture can be started while the main window is minimized to
            # the tray. Restore it only after the user has completed selection,
            # so it never delays the native snipping UI itself.
            if not self.main.isVisible():
                self.main._restore_from_tray("native-snipping-complete")
            self._capture_generation += 1
            self._capture_active = True
            self._capture_preparing = False
            self._live_capture_mode = False
            self._last_capture_request_at = time.monotonic()
            # MSS monitor identifiers and Qt friendly display names are not
            # interchangeable. Match cached physical desktop geometry,
            # not those unrelated strings. Cross-monitor composites intentionally
            # need a fresh selection for repeat capture.
            self._last_region = None
            region_info = result.get("region") or {}
            if region_info.get("native_snapshot") and region_info.get("pixel_rect") and not region_info.get("native_snapshot_composite"):
                desktop_rect = tuple(int(v) for v in region_info.get("desktop_rect", ()))
                for screen_index, screen_spec in enumerate(self._cached_screen_specs()):
                    candidate_rect = (
                        int(screen_spec.get("x", 0)), int(screen_spec.get("y", 0)),
                        int(screen_spec.get("width", 0)), int(screen_spec.get("height", 0)),
                    )
                    if len(desktop_rect) == 4 and candidate_rect == desktop_rect:
                        self._last_region = {
                            "screen_index": screen_index,
                            "screen_name": str(screen_spec.get("name") or region_info.get("device_name") or ""),
                            "pixel_rect": tuple(int(v) for v in region_info["pixel_rect"]),
                            "pixel_size": tuple(int(v) for v in region_info.get("source_pixel_size", (0, 0))),
                            "native_snapshot": True,
                        }
                        kb._klog.info("Native region retained for repeat capture by geometry · screen_index=%d name=%s desktop_rect=%s rect=%s",
                                      screen_index, self._last_region["screen_name"], desktop_rect, self._last_region["pixel_rect"])
                        break
                if self._last_region is None:
                    kb._klog.warning("Native region was captured but could not be mapped by Qt screen geometry; repeat-region will request a new selection · device=%s desktop_rect=%s",
                                     region_info.get("device_name", ""), desktop_rect)
            elif region_info.get("native_snapshot_composite"):
                kb._klog.info("Cross-monitor region captured from %d MSS monitor frames; repeat-region will request a new selection",
                              len(region_info.get("monitor_parts") or []))
            self.capture_btn.setEnabled(False)
            self.status.setText("Screen region captured · opening OCR review.")
            self.main.set_status("Frozen desktop region captured · opening OCR review")
            image = result.get("image")
            if image is None:
                raise RuntimeError("Screen capture returned an empty image.")
            kb._klog.info(
                "Native region handed to OCR review · backend=%s size=%sx%s hotkey_to_review_ms=%.1f",
                region_info.get("capture_backend", "unknown"), image.width, image.height,
                (time.perf_counter() - float(requested_at)) * 1000.0,
            )
            handle, prestarted = prestarted, None
            self._region_cropped(result, prestarted=handle)
        except Exception:
            if prestarted is not None:
                prestarted["holder"]["abandoned"] = True
            self._capture_active = False
            self._capture_preparing = False
            self._busy = False
            self.capture_btn.setEnabled(True)
            kb.log_exception("Could not open OCR review for the native screen region")
            self.main.set_status("Could not open OCR review for the captured region; see kanjilens_fusion.log")
        finally:
            if native is not None:
                native.finish_native_snip(generation)

    @Slot(str, int)
    def _native_snip_failed(self, message, generation):
        self._capture_active = False
        self._capture_preparing = False
        self._busy = False
        self.capture_btn.setEnabled(True)
        if not self.main.isVisible():
            self.main._restore_from_tray("native-snipping-failed")
        self.status.setText("Game/display capture unavailable · try Borderless mode")
        self.main.set_status("Screen capture returned a blank frame · League: switch Window Mode to Borderless and retry")
        kb._klog.error("Native game/display capture failed · generation=%d · %s", generation, message)

    @Slot(int)
    def _native_snip_cancelled(self, generation):
        if not self._capture_active and not self._capture_preparing:
            self.capture_btn.setEnabled(True)
        self.status.setText("Capture cancelled.")
        kb._klog.info("Native app-owned capture cancelled · generation=%d", generation)

    @Slot()
    def _native_capture_rejected(self):
        self.main.set_status("A screen selection is already in progress. Finish or cancel it before starting another.")


    def _begin_capture_custom(self, trigger_received_at=0.0):
        now = time.monotonic()
        capture_started = time.perf_counter()
        hotkey_started = float(trigger_received_at or capture_started)
        setup_started = capture_started
        kb._klog.debug("OCR begin_capture entered on Qt thread: monotonic=%.6f", now)
        # Result tabs and their OCR inference jobs do not block another capture.
        # Only one active selector/capture-preparation phase is allowed at once.
        if self._capture_active or self._capture_preparing:
            kb._klog.debug("Ignoring duplicate OCR capture while selector/capture preparation is active")
            return
        if now - self._last_capture_request_at < 0.12:
            return

        self._close_overlays()
        screen_specs = self._cached_screen_specs()
        if not screen_specs:
            self.main.set_status("Refreshing display information before capture…")
            QTimer.singleShot(0, self._refresh_screen_cache)
            QTimer.singleShot(80, self.begin_capture)
            return

        self._last_capture_request_at = now
        self._capture_generation += 1
        capture_generation = self._capture_generation
        self._capture_started_at = capture_started
        self._capture_active = True
        self._capture_preparing = True
        self._busy = False
        QToolTip.hideText()
        self.capture_btn.setEnabled(False)
        self.status.setText("Select now · screen capture is running in parallel.")
        self.main.set_status("OCR selector opened; capturing the source frame in parallel")

        # Fast path: create a transparent selector immediately. WDA_EXCLUDEFROMCAPTURE
        # makes MSS see the desktop behind it, not the selector. If Windows cannot
        # apply that affinity, fall back to the original screenshot-first flow.
        live_overlays = []
        live_supported = (os.name == "nt")
        try:
            taskbar_index = next((i for i, spec in enumerate(screen_specs)
                                  if spec.get("primary") is True), 0)
            if live_supported:
                for index, spec in enumerate(screen_specs):
                    overlay = RegionCaptureOverlay(
                        spec, frame=None, taskbar_entry=(index == taskbar_index), live_preview=True,
                        request_started_at=hotkey_started
                    )
                    live_overlays.append(overlay)
                    if not overlay.exclude_from_capture():
                        live_supported = False
                        break
            else:
                live_supported = False
        except Exception:
            kb._klog.warning("Could not prepare the live OCR selector; using screenshot-first fallback", exc_info=True)
            live_supported = False

        if live_supported and len(live_overlays) == len(screen_specs):
            self._overlays = live_overlays
            self._live_capture_mode = True
            for overlay in self._overlays:
                overlay.captured.connect(self._on_region_selected)
                overlay.cancelled.connect(self._cancel_capture)
            for overlay in self._overlays:
                overlay.show()
            if self._overlays:
                self._overlays[0].raise_(); self._overlays[0].activateWindow(); self._overlays[0].setFocus()
            overlay_shown_ms = (time.perf_counter() - capture_started) * 1000.0
            kb._klog.info("OCR live selectors shown immediately: monitors=%d hotkey_to_selector_ms=%.1f key_event_to_show_ms=%.1f affinity=excluded",
                          len(self._overlays), overlay_shown_ms,
                          (time.perf_counter() - hotkey_started) * 1000.0)
        else:
            for overlay in live_overlays:
                try:
                    overlay.hide(); overlay.deleteLater()
                except Exception:
                    pass
            self._overlays = []
            self._live_capture_mode = False
            kb._klog.warning("Instant live selector unavailable; using screenshot-first fallback")

        close_elapsed = time.perf_counter() - setup_started
        kb._klog.info("OCR hotkey setup stages: selector_setup=%.1fms cached_screens=%.1fms total_before_dispatch=%.1fms displays=%d live=%s",
                      close_elapsed * 1000.0, 0.0,
                      (time.perf_counter() - setup_started) * 1000.0, len(screen_specs), self._live_capture_mode)

        def capture_and_prepare(specs=screen_specs, started=capture_started, generation=capture_generation):
            worker_entry = time.perf_counter()
            kb._klog.info("OCR capture task function entered: hotkey_to_worker_ms=%.1f thread=%s",
                          (worker_entry - started) * 1000.0, threading.current_thread().name)
            frames = kb.ocr_capture_previews(specs, request_started_at=started)
            for frame in frames:
                preview = frame.get("preview") or frame.get("source_image")
                if preview is None:
                    continue
                rgb = preview if preview.mode == "RGB" else preview.convert("RGB")
                raw = rgb.tobytes("raw", "RGB")
                frame["preview_qimage"] = QImage(
                    raw, rgb.width, rgb.height, rgb.width * 3, QImage.Format.Format_RGB888
                ).copy()
                frame["preview"] = None
                frame["selector_preview_size"] = (rgb.width, rgb.height)
                logical_size = frame.get("logical_size") or (rgb.width, rgb.height)
                frame["composited_qimage"] = composite_dimmed_preview(
                    frame["preview_qimage"], logical_size[0], logical_size[1])
            finished = time.perf_counter()
            kb._klog.info("OCR capture task prepared previews: total_ms=%.1f displays=%d qimage_ready=True",
                          (finished - started) * 1000.0, len(frames))
            for frame in frames:
                frame["worker_finished_perf"] = finished
            return generation, frames

        self.main.submit_task(
            f"ocr-screen-previews-{time.time_ns()}", capture_and_prepare,
            self._screen_previews_ready,
            lambda error, generation=capture_generation: self._screen_previews_failed_for_generation(error, generation),
            lane="capture",
        )

    def begin_recapture(self):
        """Repeat the previous region against a fresh frame without reopening the selector."""
        native = getattr(self.main, "_native_hotkeys", None)
        if native is not None and native.snip_active:
            return
        if not self._last_region or (self._last_region.get("native_snapshot") and "screen_index" not in self._last_region):
            self.begin_capture()
            return
        if self._capture_active or self._capture_preparing:
            self.main.set_status("A screen selection is already in progress. Finish it before repeating the region.")
            return
        now = time.monotonic()
        if now - self._last_capture_request_at < 0.25:
            return
        screen_specs = self._cached_screen_specs()
        if not screen_specs:
            self.main.set_status("Refreshing display information before repeating the region…")
            QTimer.singleShot(0, self._refresh_screen_cache)
            QTimer.singleShot(120, self.begin_recapture)
            return
        specs = screen_specs
        self._last_capture_request_at = now
        self._capture_started_at = time.perf_counter()
        self._capture_active = True
        self._capture_preparing = True
        self._busy = True
        QToolTip.hideText()
        self.capture_btn.setEnabled(False)
        self.status.setText("Repeating the previous screen region…")
        self.main.set_status("Capturing the previous OCR rectangle from a fresh monitor frame")
        saved = dict(self._last_region)
        repeat_requested_at = self._capture_started_at
        def repeat_and_prepare(ss=specs, reg=saved, requested=repeat_requested_at):
            return prepare_ocr_review_images(kb.ocr_capture_reuse_region(ss, reg), requested)
        self.main.submit_task(
            f"ocr-repeat-region-{time.time_ns()}", repeat_and_prepare,
            self._repeat_region_ready, self._screen_previews_failed, lane="capture",
        )

    def _repeat_region_ready(self, result):
        self._capture_preparing = False
        self._capture_active = True
        self._region_cropped(result)

    def _screen_previews_ready(self, result):
        try:
            generation, frames = result
        except Exception:
            kb._klog.error("OCR capture worker returned an invalid result payload")
            return
        if generation != self._capture_generation:
            kb._klog.info("Discarding stale OCR capture result: worker_generation=%d current_generation=%d",
                          generation, self._capture_generation)
            return
        if not self._capture_preparing:
            return
        callback_started = time.perf_counter()
        worker_finished = float(frames[0].get("worker_finished_perf", callback_started)) if frames else callback_started
        ui_queue_ms = max(0.0, (callback_started - worker_finished) * 1000.0)
        screen_specs = self._cached_screen_specs()
        if len(frames) != len(screen_specs):
            self._capture_active = False
            self._capture_preparing = False
            self._close_overlays()
            self.capture_btn.setEnabled(True)
            self.status.setText("The monitor list changed during capture. Try again.")
            kb._klog.warning("OCR capture display count changed: frames=%d screens=%d", len(frames), len(screen_specs))
            return
        try:
            if self._live_capture_mode and self._overlays:
                by_index = {int(frame.get("screen_index", -1)): frame for frame in frames}
                overlays = list(self._overlays)
                for overlay in overlays:
                    frame = by_index.get(int(overlay._screen_index))
                    if frame is None:
                        raise RuntimeError(f"No source frame returned for {overlay._screen_name}")
                    overlay.set_frame(frame)
                self._capture_preparing = False
                frame_ready_ms = (time.perf_counter() - self._capture_started_at) * 1000.0 if self._capture_started_at else -1.0
                kb._klog.info("OCR live selectors received native frames: monitors=%d hotkey_to_frame_ms=%.1f ui_queue_ms=%.1f",
                              len(overlays), frame_ready_ms, ui_queue_ms)
                for overlay in overlays:
                    overlay.finish_pending_selection()
                if self._capture_active and not self._busy:
                    self.status.setText(f"Select text on any of {len(screen_specs)} monitor(s).")
                    self.main.set_status("Select a region; the screenshot frame is ready")
                return

            # Compatibility path for Windows versions/drivers that do not allow
            # the selector window to be excluded from desktop capture.
            overlays = []
            taskbar_index = next((i for i, spec in enumerate(screen_specs)
                                  if spec.get("primary") is True), 0)
            for index, (spec, frame) in enumerate(zip(screen_specs, frames)):
                overlay = RegionCaptureOverlay(
                    spec, frame, taskbar_entry=(index == taskbar_index)
                )
                overlays.append(overlay)
            self._overlays = overlays
            self._live_capture_mode = False
            self._capture_preparing = False
            for overlay in overlays:
                overlay.captured.connect(self._on_region_selected)
                overlay.cancelled.connect(self._cancel_capture)
            for overlay in overlays:
                overlay.show()
            if overlays:
                overlays[0].raise_(); overlays[0].activateWindow(); overlays[0].setFocus()
            self.status.setText(f"Select text on any of {len(screen_specs)} monitor(s).")
            response_ms = (time.perf_counter() - self._capture_started_at) * 1000.0 if self._capture_started_at else -1
            kb._klog.info("OCR screenshot-first selectors shown: monitors=%d hotkey_to_selector_ms=%.1f ui_queue_ms=%.1f selector_build_ms=%.1f preview_sizes=%s native_crop_sources=True",
                          len(overlays), response_ms, ui_queue_ms,
                          (time.perf_counter() - callback_started) * 1000.0,
                          [frame.get("selector_preview_size") for frame in frames])
        except Exception:
            self._close_overlays()
            self._capture_active = False
            self._capture_preparing = False
            self.capture_btn.setEnabled(True)
            kb.log_exception("Could not open or update OCR region selectors")
            QMessageBox.warning(self, "Capture unavailable", "Could not open the OCR capture selector. See kanjilens_fusion.log.")

    def _screen_previews_failed_for_generation(self, error, generation):
        if generation != self._capture_generation:
            kb._klog.info("Discarding stale OCR capture error: worker_generation=%d current_generation=%d",
                          generation, self._capture_generation)
            return
        self._screen_previews_failed(error)

    def _screen_previews_failed(self, error):
        self._capture_generation += 1
        self._capture_preparing = False
        self._capture_active = False
        self._live_capture_mode = False
        self._busy = False
        self._close_overlays()
        self.capture_btn.setEnabled(True)
        self.status.setText("Could not prepare or recapture the display. Check Settings → Logs.")
        kb._klog.error("OCR monitor preview capture failed: %s", error)
        QMessageBox.warning(self, "Capture unavailable",
                            "Could not capture the displays. Ensure the installer completed and MSS screen-capture support is installed. Check kanjilens_fusion.log.")

    def _close_overlays(self):
        overlays, self._overlays = self._overlays, []
        for overlay in overlays:
            try:
                overlay.hide(); overlay.deleteLater()
            except Exception:
                pass

    def _cancel_capture(self):
        # Invalidate any in-flight desktop grab before another hotkey can start.
        self._capture_generation += 1
        self._capture_preparing = False
        self._capture_active = False
        self._live_capture_mode = False
        self._close_overlays()
        if not self._busy:
            self.capture_btn.setEnabled(True)
        self.status.setText("Capture cancelled.")

    def _on_region_selected(self, region):
        # Keep the selected rectangle, not the full monitor bitmap. Repeat-region
        # obtains a fresh frame next time and therefore avoids stale-screen data.
        self._last_region = {k: v for k, v in dict(region).items() if k != "source_image"}
        # Close selectors. The crop comes from the frame captured before overlays,
        # so it is not degraded or changed by focus switching or game presentation.
        self._close_overlays()
        self._live_capture_mode = False
        self._capture_preparing = False
        self._busy = True
        self.capture_btn.setEnabled(False)
        self.status.setText("Capturing the selected region in the background…")
        region = dict(region)
        # The source image is already in memory. Submit the tiny crop immediately;
        # there is no reason to wait another timer turn after the user releases.
        crop_requested_at = time.perf_counter()
        def crop_and_prepare(r=region, requested=crop_requested_at):
            return prepare_ocr_review_images(kb.ocr_capture_selected_region(r), requested)
        self.main.submit_task(
            f"ocr-region-crop-{time.time_ns()}", crop_and_prepare,
            self._region_cropped, self._region_capture_failed, lane="capture",
        )

    def _region_capture_failed(self, error):
        self._busy = False
        self._capture_active = False
        self.capture_btn.setEnabled(True)
        self.status.setText("Could not capture that region. Try again; see kanjilens_fusion.log for details.")
        self.main.set_ocr_status("ready" if kb._ocr_ready else "failed", "OCR engine is loaded." if kb._ocr_ready else "OCR engine is unavailable; see kanjilens_fusion.log.")
        kb._klog.error("OCR selected-region capture failed: %s", error)
        QMessageBox.warning(self, "Capture failed", "Could not capture the selected region. Ensure MSS is installed and retry.")

    def _ensure_result_studio(self):
        if self._result_studio is None:
            self._result_studio = OCRResultStudioWindow(self.main)
            self._result_studio.tabs.currentChanged.connect(self._studio_tab_changed)
        return self._result_studio

    def _studio_tab_changed(self, _index=-1):
        studio = self._result_studio
        self._result_dialog = studio.current_page() if studio is not None else None

    def _region_cropped(self, result, prestarted=None):
        image = result["image"]
        preview = result.get("preview")
        region_info = result.get("region") or {}
        capture_warning = bool(region_info.get("capture_warning"))
        capture_backend = str(region_info.get("capture_backend", "unknown capture backend"))
        self._last_image = None
        self._capture_active = False
        self._capture_preparing = False
        self._busy = False
        self.capture_btn.setEnabled(True)
        self.status.setText("OCR is running in the background; another capture can be started at any time.")
        self.main.set_ocr_status("scanning" if kb._ocr_ready else "loading", "OCR is processing each capture independently. Existing result tabs remain available.")
        if prestarted is None:
            # Older entry points (compatibility selector) start inference here.
            prestarted = self._begin_inference(image, float(result.get("native_snip_requested_at", 0.0) or 0.0))
        sequence = prestarted["sequence"]
        holder = prestarted["holder"]
        started = prestarted["started"]
        try:
            studio = self._ensure_result_studio()
            dialog = OCRResultDialog(
                self.main, image, [], studio.tabs, preview=preview,
                prepared_base_qimage=result.get("prepared_base_qimage"),
                prepared_overlay_qimage=result.get("prepared_overlay_qimage"),
            )
            dialog.resultChosen.connect(self._accept_result)
            dialog.closeRequested.connect(self._result_dialog_closed)
            self._ocr_sessions[sequence] = dialog
            self._result_dialog = dialog
            tab_label = f"OCR {sequence} · {image.width}×{image.height}"
            studio.add_result_page(dialog, tab_label)
        except Exception:
            holder["abandoned"] = True
            raise
        holder["dialog"] = dialog
        if capture_warning:
            scan_message = ("Warning: this display capture looks almost entirely black even after fallback capture. "
                            "OCR will still run, but may not recognize the game. For League of Legends, switch "
                            "Display Mode to Borderless or Windowed, then retry. See kanjilens_fusion.log for capture details.")
            self.main.set_status("Capture warning · the selected display appears almost black")
        else:
            scan_message = f"Captured at native resolution using {capture_backend}. OCR runs in the background; you can start another capture while this tab processes."
        dialog.set_scan_loading(True, scan_message)
        if hasattr(dialog, "top_status"):
            dialog.top_status.setText("Screenshot ready · OCR processing in background")
        self._scan_heartbeat.start()
        stage_started = float(result.get("capture_stage_started_at", 0.0) or 0.0)
        selection_to_review_ms = max(0.0, (time.perf_counter() - stage_started) * 1000.0) if stage_started else -1.0
        kb._klog.info(
            "OCR result tab opened while inference runs · sequence=%d tabs=%d size=%sx%s capture_backend=%s capture_warning=%s "
            "selection_to_review_ms=%.1f tab_build_ms_since_queue=%.1f",
            sequence, studio.tabs.count(), image.width, image.height, capture_backend, capture_warning, selection_to_review_ms,
            (time.perf_counter() - started) * 1000.0,
        )

    def _on_ocr_pass_ready(self, sequence, entry, pass_index):
        dialog = self._ocr_sessions.get(int(sequence))
        if dialog is None or getattr(dialog, "_session_closed", False):
            return
        try:
            dialog.append_scan_result(entry, pass_index)
        except Exception:
            kb.log_exception(f"Displaying streaming OCR pass {pass_index + 1} failed for session {sequence}")

    def _on_ocr_done(self, result, sequence, dialog):
        self._inference_sessions.discard(int(sequence))
        self._scan_started_by_session.pop(int(sequence), None)
        self._inference_running = bool(self._inference_sessions)
        self._scan_heartbeat_tick()
        self.capture_btn.setEnabled(not (self._capture_active or self._capture_preparing))
        if dialog is None or self._ocr_sessions.get(int(sequence)) is not dialog or getattr(dialog, "_session_closed", False):
            kb._klog.info("Discarded OCR result for closed/stale tab: sequence=%d", sequence)
            return
        passes = result.get("passes", [])
        dialog.finish_scan(passes, result.get("inference_elapsed", result.get("elapsed")))
        if passes:
            self.text.setPlainText(str(passes[0].get("text") or ""))
            self.reading.setText(str(passes[0].get("reading") or ""))
            self.status.setText(f"OCR tab {sequence} completed. Other tabs remain open.")
        else:
            dialog.activity_status.setText("OCR returned no text. Edit the image and retry, or try a larger selection.")
        load_elapsed = float(result.get("model_load_elapsed", 0.0) or 0.0)
        inference_elapsed = float(result.get("inference_elapsed", result.get("elapsed", 0.0)) or 0.0)
        if self._inference_running:
            status = f"OCR tab {sequence} complete · other scans remain queued/running"
            self.main.set_ocr_status("scanning", "Other OCR result tabs are still processing.")
        else:
            status = (f"First OCR result ready · model initialization/wait {load_elapsed:.1f}s · inference {inference_elapsed:.2f}s"
                      if load_elapsed > 1.0 else f"OCR result ready · inference {inference_elapsed:.2f}s")
            self.main.set_ocr_status("ready", "Japanese OCR engine is loaded and ready for another capture.")
        self.main.set_status(status)
        kb._klog.info(
            "OCR capture timings: sequence=%d model_load_or_wait=%.3fs inference=%.3fs total=%.3fs remaining_sessions=%d",
            sequence, load_elapsed, inference_elapsed, float(result.get("elapsed", 0.0) or 0.0), len(self._inference_sessions),
        )

    def _result_dialog_closed(self, dialog, _code=None):
        sequence = next((seq for seq, page in self._ocr_sessions.items() if page is dialog), None)
        if sequence is not None:
            self._ocr_sessions.pop(sequence, None)
            # Leave a submitted inference in the in-flight set. Its completion
            # callback removes it, so other background work does not assume OCR
            # is idle while the closed tab's worker is still consuming resources.
            self._scan_started_by_session.pop(sequence, None)
        dialog._session_closed = True
        if self._result_studio is not None:
            self._result_studio.close_page(dialog)
            self._result_dialog = self._result_studio.current_page()
        elif self._result_dialog is dialog:
            self._result_dialog = None
        self._inference_running = bool(self._inference_sessions)
        self._busy = False
        self._scan_heartbeat_tick()
        self.capture_btn.setEnabled(not (self._capture_active or self._capture_preparing))
        kb._klog.info("OCR result tab closed · sequence=%s remaining_tabs=%d remaining_scans=%d",
                      sequence if sequence is not None else "unknown",
                      self._result_studio.tabs.count() if self._result_studio is not None else 0,
                      len(self._inference_sessions))

    def _accept_result(self, text, reading, edited_image, pass_name):
        self.text.setPlainText(text)
        self.reading.setText(reading)
        self.main.history_page._needs_refresh = True
        self.main.submit_task(
            f"ocr-history-save-{time.time_ns()}", lambda jp=text, rd=reading: kb.db_add_ocr_history(jp, rd, ""),
            lambda _result: self._ocr_history_saved(), self._ocr_history_save_failed)
        self.status.setText("OCR result applied; saving text history in the background.")
        self.main.set_status("OCR result accepted")

    def _ocr_history_saved(self):
        self.main.history_page._needs_refresh = True
        if self.main.stack.currentWidget() is self.main.history_page:
            self.main.history_page.refresh()

    def _ocr_history_save_failed(self, error):
        kb._klog.warning("Saving accepted OCR text to history failed: %s", error)
        self.status.setText("Result applied, but text history could not be saved. See kanjilens_fusion.log.")

    def _on_ocr_error(self, error, sequence, dialog):
        self._inference_sessions.discard(int(sequence))
        self._scan_started_by_session.pop(int(sequence), None)
        self._inference_running = bool(self._inference_sessions)
        self._scan_heartbeat_tick()
        self.capture_btn.setEnabled(not (self._capture_active or self._capture_preparing))
        if dialog is None or self._ocr_sessions.get(int(sequence)) is not dialog or getattr(dialog, "_session_closed", False):
            kb._klog.info("Discarded error for closed/stale OCR tab: sequence=%d", sequence)
            return
        dialog.set_scan_failed(str(error))
        self.status.setText(f"OCR tab {sequence} failed. The screenshot remains available in its tab.")
        kb._klog.error("OCR inference failed for session=%d: %s", sequence, error)
        if self._inference_running:
            self.main.set_ocr_status("scanning", "Other OCR result tabs are still processing.")
        else:
            self.main.set_ocr_status("ready" if kb._ocr_ready else "failed",
                                     "OCR engine is loaded." if kb._ocr_ready else "OCR engine is unavailable; see kanjilens_fusion.log.")
        self.main.set_status(f"OCR tab {sequence} failed · screenshot retained in the open editor")

    def lookup_text(self):
        text = self.text.toPlainText().strip()
        if text:
            self.main.show_dictionary_query(text)

    def save_to_list(self):
        text = self.text.toPlainText().strip()
        if not text:
            QMessageBox.information(self, "No text", "Capture or enter text first.")
            return
        if not self.main._list_cache_ready:
            self.main.refresh_list_cache()
            self.main.set_status("Word lists are still loading. Please save again in a moment.")
            return
        lists = list(self.main._list_cache)
        names = [str(x["name"]) for x in lists]
        if not names:
            QMessageBox.warning(self, "No lists", "Create a word list first.")
            return
        name, ok = QInputDialog.getItem(self, "Save OCR text", "Word list:", names, 0, False)
        if not ok:
            return
        lid = int(next(x["id"] for x in lists if str(x["name"]) == name))
        reading = self.reading.text().strip()
        self.save_btn.setEnabled(False)
        self.main.submit_task(
            f"save-ocr-text-{time.time_ns()}",
            lambda dest=lid, jp=text, rd=reading: kb.db_save_word(dest, jp, rd, "Saved from screen OCR"),
            lambda saved, jp=text, n=name: self._ocr_word_saved(saved, jp, n),
            self._ocr_word_save_failed,
        )

    def _ocr_word_saved(self, saved, text, list_name):
        self.save_btn.setEnabled(True)
        if not saved:
            QMessageBox.information(self, "Already saved", f"{text} is already in {list_name}.")
            return
        self.main.lists_page._needs_refresh = True
        self.main.kick_auto_sentence_queue()
        self.main.set_status(f"Saved OCR text to {list_name}")

    def _ocr_word_save_failed(self, error):
        self.save_btn.setEnabled(True)
        kb._klog.error("Saving OCR text to a word list failed: %s", error)
        QMessageBox.warning(self, "Save failed", "See kanjilens_fusion.log.")

    def clear(self):
        self.text.clear(); self.reading.clear()
        self.status.setText("Ready for a new capture.")


class OCRHistoryPage(QWidget):
    def __init__(self, main):
        super().__init__()
        self.main = main
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(14)
        root.addWidget(make_heading("OCR History", "Text-only history of accepted Japanese and reading. Screenshots are not stored automatically."))
        self.table = QTableWidget(0, 3)
        self.table.setHorizontalHeaderLabels(["Captured", "Japanese text", "Reading"])
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._show_history_context_menu)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.verticalHeader().setVisible(False)
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        root.addWidget(self.table, 1)
        row = QHBoxLayout()
        self.count = QLabel("0 captures")
        self.count.setObjectName("subtleLabel")
        row.addWidget(self.count)
        row.addStretch(1)
        self.open_btn = make_button("Open in Dictionary")
        self.delete_btn = make_button("Delete selected")
        self.clear_btn = make_button("Clear all")
        self.refresh_btn = make_button("Refresh")
        row.addWidget(self.open_btn)
        row.addWidget(self.delete_btn)
        row.addWidget(self.clear_btn)
        row.addWidget(self.refresh_btn)
        root.addLayout(row)
        self.open_btn.clicked.connect(self.open_selected)
        self.delete_btn.clicked.connect(self.delete_selected)
        self.clear_btn.clicked.connect(self.clear_all)
        self.refresh_btn.clicked.connect(self.refresh)
        self.table.cellDoubleClicked.connect(lambda _r, _c: self.open_selected())
        self._refresh_seq = 0
        self._needs_refresh = True
        QTimer.singleShot(0, self.refresh)

    def _show_history_context_menu(self, pos):
        item = self.table.itemAt(pos)
        if item is not None and not item.isSelected():
            self.table.clearSelection(); self.table.selectRow(item.row())
        row = self.table.currentRow()
        if row < 0: return
        menu = QMenu(self)
        menu.addAction("Open Japanese text in Dictionary", self.open_selected)
        jp = self.table.item(row, 1).text() if self.table.item(row, 1) else ""
        reading = self.table.item(row, 2).text() if self.table.item(row, 2) else ""
        save_menu = menu.addMenu("Save Japanese text to list")
        for target in list(self.main._list_cache):
            lid, name = int(target["id"]), str(target["name"])
            save_menu.addAction(name, lambda w=jp, r=reading, dest=lid: self.main.add_raw_word_to_list(w, r, "Saved from OCR History", dest))
        if not self.main._list_cache_ready:
            self.main.refresh_list_cache()
        menu.addAction("Copy Japanese text", lambda: QApplication.clipboard().setText(jp))
        menu.addAction("Delete selected history record(s)", self.delete_selected)
        menu.exec(self.table.mapToGlobal(pos))

    def refresh(self):
        self._needs_refresh = True
        self._refresh_seq += 1
        seq = self._refresh_seq
        self.count.setText("Loading history…")
        self.main.submit_task(f"ocr-history-load-{seq}", lambda: kb.db_get_ocr_history(200),
                              lambda rows, q=seq: self._render_history(q, rows),
                              lambda error, q=seq: self._history_failed(q, error))

    def _render_history(self, seq, rows):
        if seq != self._refresh_seq:
            return
        self.table.setUpdatesEnabled(False)
        try:
            self.table.setRowCount(len(rows))
            for i, row in enumerate(rows):
                stamp = str(row["captured_at"] or "").replace("T", " ")[:19]
                for c, val in enumerate([stamp, row["raw_text"], row["reading"]]):
                    cell = QTableWidgetItem(str(val or ""))
                    if c == 0:
                        cell.setData(Qt.ItemDataRole.UserRole, int(row["id"]))
                    self.table.setItem(i, c, cell)
            self.count.setText(f"{len(rows)} capture{'s' if len(rows) != 1 else ''}")
            self._needs_refresh = False
        except Exception:
            kb.log_exception("OCR history render failed")
        finally:
            self.table.setUpdatesEnabled(True)

    def _history_failed(self, seq, _error):
        if seq == self._refresh_seq:
            self.count.setText("History unavailable · see kanjilens_fusion.log")
            self.main.set_status("Could not load OCR history; see kanjilens_fusion.log")

    def _selected(self):
        row = self.table.currentRow()
        if row < 0 or not self.table.item(row, 0):
            return None
        return (int(self.table.item(row, 0).data(Qt.ItemDataRole.UserRole)),
                self.table.item(row, 1).text(), self.table.item(row, 2).text())

    def open_selected(self):
        item = self._selected()
        if not item:
            return
        self.main.show_dictionary_query(item[1])

    def delete_selected(self):
        ids = []
        for index in self.table.selectionModel().selectedRows():
            cell = self.table.item(index.row(), 0)
            if cell is not None and cell.data(Qt.ItemDataRole.UserRole) is not None:
                ids.append(int(cell.data(Qt.ItemDataRole.UserRole)))
        if not ids:
            item = self._selected()
            if item: ids = [item[0]]
        if not ids: return
        if QMessageBox.question(self, "Delete OCR history", f"Delete {len(ids)} selected text record(s)?") != QMessageBox.StandardButton.Yes:
            return
        self.delete_btn.setEnabled(False)
        self.main.submit_task(
            f"ocr-history-delete-{time.time_ns()}",
            lambda selected=ids: [kb.db_delete_ocr_history(history_id) for history_id in selected],
            lambda _result, count=len(ids): self._history_deleted(count), self._history_delete_failed)

    def _history_deleted(self, count):
        self.delete_btn.setEnabled(True)
        self.refresh()
        self.main.set_status(f"Deleted {count} OCR history record(s)")

    def _history_delete_failed(self, error):
        self.delete_btn.setEnabled(True)
        kb._klog.error("Deleting OCR history record failed: %s", error)
        QMessageBox.warning(self, "Delete failed", "See kanjilens_fusion.log.")

    def clear_all(self):
        if QMessageBox.question(self, "Clear OCR history", "Delete all OCR history records? This cannot be undone.") != QMessageBox.StandardButton.Yes:
            return
        def clear_history():
            with kb._connection() as con:
                con.execute("DELETE FROM ocr_history")
        self.clear_btn.setEnabled(False)
        self.main.submit_task(
            f"ocr-history-clear-{time.time_ns()}", clear_history,
            self._history_cleared, self._history_clear_failed)

    def _history_cleared(self, _result):
        self.clear_btn.setEnabled(True)
        self.refresh()
        self.main.set_status("OCR history cleared")

    def _history_clear_failed(self, error):
        self.clear_btn.setEnabled(True)
        kb._klog.error("Clearing OCR history failed: %s", error)
        QMessageBox.warning(self, "Clear failed", "See kanjilens_fusion.log.")


class StudyDeckPage(QWidget):
    """Spaced-repetition review: due cards first, then a few new words a day.

    Keys (they depend on what is on screen, so the same few keys work with a mouse's side buttons):
      answer hidden : Space / Enter / 1-4 .... show the answer
      answer shown  : 1 Again, 2 Hard, 3 Good, 4 Easy;  Space / Enter = Good
      always        : 5 / Left / Backspace / Z / Ctrl+Z = undo the last answer;  Right / S = skip
    """
    GRADES = (("again", "Again", "red"), ("hard", "Hard", "gold"), ("good", "Good", "accent"), ("easy", "Easy", "blue"))
    REQUEUE_AFTER = {"again": 4, "hard": 8}      # cards still to come before a failed card returns this session
    KIND_TAG = {"due": ("DUE", "accent"), "new": ("NEW WORD", "blue"), "learn": ("RELEARNING", "gold"), "later": ("PRACTICE", "muted")}

    def __init__(self, main):
        super().__init__()
        self.main = main
        self._list_seq = 0
        self._deck_seq = 0
        self._queue = []            # cards still to answer; the current card is _queue[0]
        self._stats = {}            # counts from the last database load
        self._done = 0              # answers given since the queue was loaded
        self._undo = []             # one entry per answer, newest last
        self._session_due = {}      # word id -> next due time, for the "next review" line
        self._revealed = False
        self._extra_new = 0
        self._example_state = {}    # word id -> "pending" | "found" | "none"
        self._generating = False
        self._preferred_list_id = None
        self._last_html = ""
        self._last_key_at = 0.0
        self._button_texts = None
        self._study_shortcuts = []
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(14)
        root.addWidget(make_heading(
            "Study Deck", "Overdue words first, then a few new ones each day. Show the answer for the reading, meaning and an example sentence."))

        toolbar = card(name="surface")
        tl = QHBoxLayout(toolbar); tl.setContentsMargins(15, 12, 15, 12); tl.setSpacing(9)
        tl.addWidget(QLabel("WORD LIST"))
        self.list_combo = QComboBox(); self.list_combo.setMinimumWidth(190); tl.addWidget(self.list_combo, 1)
        tl.addWidget(QLabel("NEW PER DAY"))
        self.new_spin = QSpinBox(); self.new_spin.setRange(0, 200); self.new_spin.setKeyboardTracking(False)
        try:
            self.new_spin.setValue(int(kb.get_setting("study_new_per_day", 10)))
        except (TypeError, ValueError):
            self.new_spin.setValue(10)
        self.new_spin.setToolTip("How many never-studied words are added to the queue each day.")
        tl.addWidget(self.new_spin)
        self.more_btn = make_button("+10 new")
        self.more_btn.setToolTip("Add ten more new words to today's queue.")
        self.practice_chk = QCheckBox("Practice all")
        self.practice_chk.setToolTip("Also include every word that is not due yet, soonest first.")
        self.refresh_btn = make_button("↻")
        self.refresh_btn.setToolTip("Reload word lists and rebuild today's queue")
        self.generate_btn = make_button("✦ Ollama examples")
        self.generate_btn.setToolTip("Generate Japanese example sentences with Ollama for words that still have none (optional).")
        for widget in (self.more_btn, self.practice_chk, self.refresh_btn, self.generate_btn):
            tl.addWidget(widget)
        root.addWidget(toolbar)

        stats = QHBoxLayout()
        self.progress = QLabel("")
        self.progress.setTextFormat(Qt.TextFormat.RichText)
        self.generation_status = QLabel("")
        self.generation_status.setObjectName("subtleLabel")
        self.generation_status.setWordWrap(True)
        stats.addWidget(self.progress); stats.addStretch(1); stats.addWidget(self.generation_status, 2)
        root.addLayout(stats)

        surface = card(name="surface")
        sl = QVBoxLayout(surface); sl.setContentsMargins(26, 20, 26, 22); sl.setSpacing(8)
        self.card_title = QLabel("Choose a list to begin")
        self.card_title.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.card_title.setWordWrap(True)
        sl.addWidget(self.card_title)
        self.card_body = QTextBrowser()
        self.card_body.setOpenLinks(False)                       # word:// and kanji:// are ours, not documents to load
        self.card_body.anchorClicked.connect(self.main.open_text_link)
        self.card_body.setFocusPolicy(Qt.FocusPolicy.NoFocus)    # keeps the study keys working after a click
        self.card_body.setMinimumHeight(260)
        self.card_body.setStyleSheet("QTextBrowser { border:0; background:transparent; }")
        sl.addWidget(self.card_body, 1)
        root.addWidget(surface, 1)

        controls = QHBoxLayout(); controls.setSpacing(8)
        self.undo_btn = make_button("↶ Undo")
        self.skip_btn = make_button("Skip →")
        self.flip_btn = make_button("Show answer", True)
        self.rating_btns = {}
        rating_row = QWidget(); rl = QHBoxLayout(rating_row); rl.setContentsMargins(0, 0, 0, 0); rl.setSpacing(8)
        for key, label, color in self.GRADES:
            btn = make_button(label)
            btn.setMinimumHeight(52)
            tint = QColor(C[color]); tint = f"rgba({tint.red()},{tint.green()},{tint.blue()},46)"
            btn.setStyleSheet(f"QPushButton{{border:1px solid {C[color]};}} QPushButton:hover{{background:{tint};}}")
            btn.clicked.connect(lambda _=False, k=key: self.answer(k))
            self.rating_btns[key] = btn
            rl.addWidget(btn, 1)
        self.answer_stack = QStackedWidget()          # fixed-height slot: swapping pages never shifts the layout
        self.flip_btn.setMinimumHeight(52)
        self.answer_stack.addWidget(self.flip_btn)
        self.answer_stack.addWidget(rating_row)
        self.answer_stack.setFixedHeight(54)
        for btn in (self.undo_btn, self.skip_btn, self.flip_btn, self.generate_btn, self.more_btn, self.refresh_btn):
            btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        for btn in self.rating_btns.values():
            btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        controls.addWidget(self.undo_btn); controls.addWidget(self.skip_btn)
        controls.addWidget(self.answer_stack, 1)
        root.addLayout(controls)
        self.shortcut_hint = QLabel("")
        self.shortcut_hint.setObjectName("subtleLabel")
        self.shortcut_hint.setWordWrap(True)
        root.addWidget(self.shortcut_hint)
        self._install_study_shortcuts()

        self._spin_timer = QTimer(self); self._spin_timer.setSingleShot(True); self._spin_timer.setInterval(450)
        self._spin_timer.timeout.connect(self._new_limit_changed)
        self.list_combo.activated.connect(lambda _i: self.setFocus())
        self.list_combo.currentIndexChanged.connect(self._list_changed)
        self.new_spin.valueChanged.connect(lambda _v: self._spin_timer.start())
        self.new_spin.editingFinished.connect(self.setFocus)
        self.practice_chk.toggled.connect(lambda _on: (self.reload_deck(), self.setFocus()))
        self.more_btn.clicked.connect(self._more_new)
        self.refresh_btn.clicked.connect(self.refresh_lists)
        self.generate_btn.clicked.connect(self.generate_missing_examples)
        self.undo_btn.clicked.connect(self.undo_last)
        self.skip_btn.clicked.connect(self.skip_card)
        self.flip_btn.clicked.connect(self.show_answer)
        QTimer.singleShot(0, self.refresh_lists)

    # ---- lists ---------------------------------------------------------------------------------
    def select_list(self, list_id):
        self._preferred_list_id = int(list_id) if list_id is not None else None
        if self.list_combo.count():
            idx = self.list_combo.findData(self._preferred_list_id) if self._preferred_list_id is not None else -1
            if idx >= 0:
                self.list_combo.setCurrentIndex(idx)
                return
        self.refresh_lists()

    def current_list_id(self):
        data = self.list_combo.currentData()
        return int(data) if data is not None else None

    def refresh_lists(self):
        self._list_seq += 1; seq = self._list_seq
        self.refresh_btn.setEnabled(False)
        self.main.submit_task(f"study-lists-{seq}", kb.db_get_lists,
                              lambda rows, q=seq: self._lists_loaded(q, rows),
                              lambda _err, q=seq: self._lists_failed(q))

    def _lists_loaded(self, seq, rows):
        if seq != self._list_seq: return
        wanted = self._preferred_list_id
        old = self.current_list_id()
        if wanted is None: wanted = old
        self.list_combo.blockSignals(True)
        self.list_combo.clear()
        for row in rows: self.list_combo.addItem(str(row["name"]), int(row["id"]))
        idx = self.list_combo.findData(wanted) if wanted is not None else -1
        if idx < 0 and self.list_combo.count(): idx = 0
        self.list_combo.setCurrentIndex(idx)
        self.list_combo.setEnabled(bool(rows))
        self.list_combo.blockSignals(False)
        self.refresh_btn.setEnabled(True)
        self._preferred_list_id = self.current_list_id()
        self.main.set_list_cache(rows, preferred_id=self._preferred_list_id)
        self.reload_deck()

    def _lists_failed(self, seq):
        if seq == self._list_seq:
            self.refresh_btn.setEnabled(True)
            self.generation_status.setText("Could not load word lists. See kanjilens_fusion.log.")

    def _list_changed(self, *_):
        self._preferred_list_id = self.current_list_id()
        self._extra_new = 0
        self.reload_deck()

    def _new_limit_changed(self):
        self._extra_new = 0
        kb.set_setting("study_new_per_day", int(self.new_spin.value()))
        self.reload_deck()

    def _more_new(self):
        self._extra_new += 10
        self.reload_deck()
        self.setFocus()

    # ---- queue ---------------------------------------------------------------------------------
    def refresh_deck(self, *_):
        """Called by other pages after a word or sentence changed. A session in progress is never reset."""
        if self._done and self._queue:
            ids = [int(c["id"]) for c in self._queue]
            self._deck_seq += 1; seq = self._deck_seq
            self.main.submit_task(f"study-cards-{seq}", lambda: kb.db_get_study_cards(ids),
                                  lambda rows, q=seq: self._cards_refreshed(q, rows),
                                  lambda _err: None)
        else:
            self.reload_deck()

    def reload_deck(self, *_):
        """Rebuild today's queue from the database."""
        list_id = self.current_list_id()
        self._deck_seq += 1; seq = self._deck_seq
        if list_id is None:
            self._queue, self._stats = [], {}
            self._render_card(); return
        limit = int(self.new_spin.value()) + self._extra_new
        practice = self.practice_chk.isChecked()
        self.main.submit_task(f"study-deck-{seq}", lambda: kb.db_get_study_queue(list_id, limit, practice),
                              lambda data, q=seq, lid=list_id: self._queue_loaded(q, lid, data),
                              lambda _err, q=seq: self._deck_failed(q))

    def _queue_loaded(self, seq, list_id, data):
        if seq != self._deck_seq or list_id != self.current_list_id(): return
        previous_top = int(self._queue[0]["id"]) if self._queue else None
        self._queue = list(data["cards"])
        self._stats = data
        self._done = 0
        self._undo.clear()
        self._session_due.clear()
        if not self._queue or int(self._queue[0]["id"]) != previous_top:
            self._revealed = False
        self._render_card()

    def _cards_refreshed(self, seq, rows):
        """Merge new example sentences and edited text into the running session; order and answers stay."""
        if seq != self._deck_seq: return
        fresh = {int(r["id"]): r for r in rows}
        keep = []
        for card_ in self._queue:
            new = fresh.get(int(card_["id"]))
            if new is None:
                continue                                           # the word was deleted
            for field in ("japanese", "reading", "meaning", "notes", "examples"):
                card_[field] = new[field]
            keep.append(card_)
        self._queue = keep
        self._render_card()

    def _deck_failed(self, seq):
        if seq == self._deck_seq:
            self.progress.setText("Could not load cards")
            self.main.set_status("Study deck load failed; see kanjilens_fusion.log")

    # ---- answering -----------------------------------------------------------------------------
    def _gate(self):
        """Ignore a key or mouse-button double-fire within 120 ms."""
        now = time.monotonic()
        if now - self._last_key_at < 0.12:
            return False
        self._last_key_at = now
        return True

    def show_answer(self):
        if self._queue and not self._revealed:
            self._revealed = True
            self._render_card()

    def answer(self, rating):
        """Record an answer: update the card now, save it on the storage worker, show the next card."""
        if not self._queue or not self._revealed:
            return
        card_ = self._queue.pop(0)
        wid = int(card_["id"])
        before, kind = dict(card_["review"]), card_.get("kind", "due")
        new = kb.study_schedule(before, rating)
        stamp = datetime.now().isoformat(timespec="seconds")
        card_["review"] = {**before, **{k: new[k] for k in ("seen_count", "again_count", "good_count", "ease",
                                                           "interval_days", "due_at", "last_rating")},
                           "last_reviewed": stamp, "first_reviewed": before.get("first_reviewed") or stamp}
        requeued = rating in self.REQUEUE_AFTER and new["interval_days"] == 0
        if requeued:
            card_["kind"] = "learn"
            self._queue.insert(min(len(self._queue), self.REQUEUE_AFTER[rating]), card_)
        entry = {"card": card_, "before": before, "kind": kind, "requeued": requeued, "saved": False, "db_prev": None}
        self._undo.append(entry)
        del self._undo[:-30]
        self._done += 1
        self._session_due[wid] = new["due_at"]

        def save():
            result = kb.db_record_review(wid, rating)
            entry["db_prev"], entry["saved"] = result["previous"], True
            return result
        self.main.submit_task(f"review-{rating}-{wid}-{time.time_ns()}", save, None,
                              lambda error: kb._klog.error("Could not save %s review rating: %s", rating, error))
        self._revealed = False
        self._render_card()

    def undo_last(self):
        if not self._undo:
            return
        entry = self._undo.pop()
        card_ = entry["card"]
        wid = int(card_["id"])
        self._queue = [c for c in self._queue if c is not card_]   # drop the copy queued for later this session
        card_["review"], card_["kind"] = entry["before"], entry["kind"]
        self._queue.insert(0, card_)
        self._done = max(0, self._done - 1)
        self._session_due.pop(wid, None)

        def restore():
            if entry["saved"]:                                     # runs after the save: same single storage worker
                kb.db_restore_review(wid, entry["db_prev"])
        self.main.submit_task(f"review-undo-{wid}-{time.time_ns()}", restore, None,
                              lambda error: kb._klog.error("Could not undo review: %s", error))
        self._revealed = True                                      # you already saw this one: re-grade straight away
        self._render_card()

    def skip_card(self):
        if len(self._queue) > 1:
            self._queue.append(self._queue.pop(0))
            self._revealed = False
            self._render_card()

    # ---- keys ----------------------------------------------------------------------------------
    def _install_study_shortcuts(self):
        # These only fire while this page (or a child) has focus, so other pages keep their own keys.
        bindings = [
            (("Space", "Return", "Enter"), self._key_main),
            (("1",), lambda: self._key_grade("again")), (("2",), lambda: self._key_grade("hard")),
            (("3",), lambda: self._key_grade("good")), (("4",), lambda: self._key_grade("easy")),
            (("5", "Left", "Backspace", "Z", "Ctrl+Z"), self._key_undo),
            (("Right", "S"), self._key_skip),
        ]
        for sequences, callback in bindings:
            for sequence in sequences:
                shortcut = QShortcut(QKeySequence(sequence), self)
                shortcut.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
                shortcut.setAutoRepeat(False)                      # a held key must not answer every card
                shortcut.activated.connect(callback)
                self._study_shortcuts.append(shortcut)

    def _key_main(self):
        if self._gate():
            self.answer("good") if self._revealed else self.show_answer()

    def _key_grade(self, rating):
        if self._gate():
            self.answer(rating) if self._revealed else self.show_answer()

    def _key_undo(self):
        if self._gate():
            self.undo_last()

    def _key_skip(self):
        if self._gate():
            self.skip_card()

    def showEvent(self, event):
        super().showEvent(event)
        if self.focusWidget() is None:
            self.setFocus(Qt.FocusReason.ShortcutFocusReason)

    # ---- examples ------------------------------------------------------------------------------
    @staticmethod
    def _best_example(card_):
        head = str(card_.get("japanese") or "")
        rank = {"ollama": 0, "manual": 1}
        found = sorted(card_.get("examples") or [], key=lambda ex: (
            head not in str(ex.get("japanese") or ""), rank.get(str(ex.get("source") or "").lower(), 2), int(ex.get("id") or 0)))
        return found[0] if found else None

    def _ensure_examples(self):
        """Look up a local sentence for the current and next two cards that have none (Tatoeba, no Ollama needed)."""
        for card_ in self._queue[:3]:
            wid = int(card_["id"])
            if card_.get("examples") or wid in self._example_state:
                continue
            self._example_state[wid] = "pending"
            head = str(card_.get("japanese") or "")
            self.main.submit_task(f"study-example-{wid}-{time.time_ns()}", lambda w=wid, h=head: kb.db_study_example(w, h),
                                  lambda found, c=card_: self._example_found(c, found),
                                  lambda _err, c=card_: self._example_found(c, None))

    def _example_found(self, card_, found):
        wid = int(card_["id"])
        self._example_state[wid] = "found" if found else "none"
        if found:
            card_["examples"] = [found]
        if self._queue and self._queue[0] is card_:
            self._render_card()

    # ---- drawing -------------------------------------------------------------------------------
    @staticmethod
    def _escape(value):
        return str(value or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")

    def _set_html(self, html):
        if html != self._last_html:                                # never repaint identical content: no flicker
            self._last_html = html
            self.card_body.setHtml(html)

    def _update_counts(self):
        counts = {"due": 0, "new": 0, "learn": 0, "later": 0}
        for c in self._queue:
            counts[c.get("kind", "due")] = counts.get(c.get("kind", "due"), 0) + 1
        parts = [f"<span style='color:{C['accent']}'>Due {counts['due']}</span>",
                 f"<span style='color:{C['blue']}'>New {counts['new']}</span>",
                 f"<span style='color:{C['gold']}'>Relearning {counts['learn']}</span>"]
        if counts["later"]:
            parts.append(f"<span style='color:{C['muted']}'>Practice {counts['later']}</span>")
        parts.append(f"<span style='color:{C['muted']}'>Done {self._done}</span>")
        text = " &nbsp;·&nbsp; ".join(parts)
        if self.progress.text() != text:
            self.progress.setText(text)

    def _next_due_text(self):
        times = list(self._session_due.values())
        if self._stats.get("next_due"):
            times.append(self._stats["next_due"])
        if not times:
            return ""
        try:
            seconds = (datetime.fromisoformat(min(times)) - datetime.now()).total_seconds()
        except ValueError:
            return ""
        if seconds <= 60:
            return "Next review: now."
        return f"Next review in {kb.study_interval_label(seconds)}."

    def _set_card_tag(self, text, color):
        self.card_title.setText(text)
        self.card_title.setStyleSheet(f"font-size:13px;font-weight:700;letter-spacing:3px;color:{C[color]};padding:2px;")

    def _render_empty(self):
        self._set_card_tag("", "muted")
        self.skip_btn.setEnabled(False)
        self.answer_stack.setCurrentIndex(0)
        self.flip_btn.setEnabled(False)
        self.more_btn.setEnabled(False)
        total = int(self._stats.get("due", 0)) + int(self._stats.get("later", 0)) + int(self._stats.get("new_total", 0))
        waiting = int(self._stats.get("new_total", 0)) - int(self._stats.get("new", 0))
        if self.current_list_id() is None:
            head, lines = "Choose a list to begin", []
        elif not self._stats:
            head, lines = "Loading…", []
        elif total == 0:
            head, lines = "No vocabulary in this list yet", ["Save words from the Dictionary or OCR, then come back."]
        else:
            head = "Session complete" if self._done else "Nothing due right now"
            lines = [f"You answered {self._done} card(s) this session."] if self._done else []
            nxt = self._next_due_text()
            if nxt:
                lines.append(nxt)
            if waiting > 0:
                lines.append(f"{waiting} new word(s) are waiting for tomorrow. Press “+10 new” to study more now, or tick Practice all.")
                self.more_btn.setEnabled(True)
        body = "".join(f"<div style='color:{C['muted']};font-size:15px;margin:6px 0'>{self._escape(t)}</div>" for t in lines)
        self._set_html(f"<div style='text-align:center;padding-top:34px'><div style='font-size:26px;font-weight:700;color:{C['accent']};margin-bottom:14px'>{self._escape(head)}</div>{body}</div>")
        self._set_hint("Z / Left / 5 = undo the last answer" if self._undo else "")

    def _set_hint(self, text):
        if self.shortcut_hint.text() != text:
            self.shortcut_hint.setText(text)

    def _render_card(self):
        self._update_counts()
        self.undo_btn.setEnabled(bool(self._undo))
        if not self._queue:
            self._render_empty()
            return
        card_ = self._queue[0]
        waiting = int(self._stats.get("new_total", 0)) - int(self._stats.get("new", 0))
        self.more_btn.setEnabled(waiting > 0)
        self.skip_btn.setEnabled(len(self._queue) > 1)
        self.flip_btn.setEnabled(True)
        tag, color = self.KIND_TAG.get(card_.get("kind", "due"), self.KIND_TAG["due"])
        self._set_card_tag(tag, color)
        self._ensure_examples()
        self.answer_stack.setCurrentIndex(1 if self._revealed else 0)
        if self._revealed:
            preview = kb.study_preview(card_["review"])
            texts = tuple(f"{label}\n{preview[key]}" for key, label, _c in self.GRADES)
            if texts != self._button_texts:
                self._button_texts = texts
                for (key, _l, _c), text in zip(self.GRADES, texts):
                    self.rating_btns[key].setText(text)
            self._set_hint("1 Again  ·  2 Hard  ·  3 Good  ·  4 Easy  ·  Space = Good  ·  Z / Left / 5 undo  ·  Right / S skip")
            self._set_html(self._back_html(card_))
        else:
            self._set_hint("Space / Enter / 1-4 show the answer  ·  Z / Left / 5 undo  ·  Right / S skip")
            self._set_html(self._front_html(card_))

    def _front_html(self, card_):
        head = self._escape(card_.get("japanese")) or "—"
        size = 84 if len(head) <= 5 else 62 if len(head) <= 9 else 44 if len(head) <= 16 else 32
        return (f"<div style='text-align:center;font-family:Yu Gothic UI, Meiryo;font-size:{size}px;line-height:1.4;padding:70px 12px 24px'>{head}</div>"
                f"<div style='text-align:center;color:{C['muted']};font-size:16px'>Say the reading and meaning, then show the answer.</div>")

    def _back_html(self, card_):
        word = str(card_.get("japanese") or "")
        reading, meaning = self._escape(card_.get("reading")), self._escape(card_.get("meaning")) or "Meaning not entered"
        notes = self._escape(card_.get("notes"))
        parts = [f"<div style='text-align:center;font-family:Yu Gothic UI, Meiryo;font-size:46px;padding:2px'>"
                 f"<a href='{word_href(word)}' style='color:{C['fg']};text-decoration:none'>{self._escape(word)}</a></div>"]
        if reading:
            parts.append(f"<div style='text-align:center;color:{C['gold']};font-size:26px;margin:4px 0 12px'>{reading}</div>")
        parts.append(f"<div style='text-align:center;font-size:21px;line-height:1.6'>{meaning}</div>"
                     f"<hr style='border:0;border-top:1px solid {C['line']};margin:18px 0 14px'>"
                     f"<div style='color:{C['blue']};font-size:12px;font-weight:700;letter-spacing:3px;margin-bottom:8px'>EXAMPLE "
                     f"<span style='color:{C['quiet']};font-weight:400;letter-spacing:0'>&nbsp;· click any word for details</span></div>")
        examples = sorted(card_.get("examples") or [], key=lambda ex: ex is not self._best_example(card_))
        if examples:
            for i, ex in enumerate(examples[:3]):
                sentence = self._sentence_with_target(str(ex.get("japanese") or ""), word)
                size, gap = (30, 8) if i == 0 else (21, 14)
                parts.append(f"<div style='font-family:Yu Gothic UI, Meiryo;font-size:{size}px;line-height:1.7;margin-top:{gap}px'>{sentence}</div>")
                if ex.get("reading") and i == 0:
                    parts.append(f"<div style='color:{C['gold']};font-size:16px;margin-top:4px'>{self._escape(ex.get('reading'))}</div>")
                if ex.get("english"):
                    parts.append(f"<div style='color:{C['muted']};font-size:{17 if i == 0 else 14}px;margin-top:4px'>{self._escape(ex.get('english'))}</div>")
        elif self._example_state.get(int(card_["id"])) == "pending":
            parts.append(f"<div style='color:{C['muted']};font-size:16px'>Looking for an example sentence…</div>")
        else:
            parts.append(f"<div style='color:{C['muted']};font-size:16px'>No example sentence found for this word yet. "
                         "Add one in Word Lists, or use ✦ Ollama examples.</div>")
        if notes:
            parts.append(f"<div style='margin-top:14px;color:{C['muted']};font-size:14px'><b>NOTES</b><br>{notes}</div>")
        return "".join(parts)

    @staticmethod
    def _target_span(sentence, headword):
        """(start, length) of the study word in the sentence: the exact word, or its longest
        inflected piece (食べる -> 食べ in 食べました), never a lone common kana."""
        headword = str(headword or "").strip()
        if not sentence or not headword:
            return None
        start = sentence.find(headword)
        if start >= 0:
            return start, len(headword)
        for width in range(min(len(headword), 6), 1, -1):
            for offset in range(len(headword) - width + 1):
                pos = sentence.find(headword[offset:offset + width])
                if pos >= 0:
                    return pos, width
        return None

    @classmethod
    def _sentence_with_target(cls, sentence, headword):
        """The sentence as HTML: every word is a link, the study word is highlighted."""
        sentence = str(sentence or "")
        style = (f"background:{C['accent_dark']};color:{C['accent']};font-weight:800;"
                 f"border-bottom:3px solid {C['accent']};padding:1px 3px;border-radius:3px")
        return linkify_japanese(sentence, cls._target_span(sentence, headword), style)

    # ---- optional Ollama batch -----------------------------------------------------------------
    def generate_missing_examples(self):
        list_id = self.current_list_id()
        if list_id is None or self._generating:
            return
        self._generating = True
        self.generate_btn.setEnabled(False)
        self.generation_status.setText("Adding missing words to the shared sentence queue…")

        def work():
            return kb.db_enqueue_missing_example_jobs(list_id, limit=500, retry_failed=True)

        self.main.submit_task(f"study-enqueue-examples-{list_id}-{time.time_ns()}", work,
                              self._generation_done, self._generation_failed)

    def _generation_done(self, queued_count):
        self._generating = False
        self.generate_btn.setEnabled(True)
        if not queued_count:
            self.generation_status.setText("No missing examples were found for this list.")
        else:
            self.generation_status.setText(
                f"Queued {queued_count} missing word(s). The shared worker generates one sentence at a time and yields to OCR.")
            self.main.kick_auto_sentence_queue(delay_ms=250, force=True)
        self.refresh_deck()

    def _generation_failed(self, error):
        self._generating = False; self.generate_btn.setEnabled(True)
        self.generation_status.setText("Ollama example generation failed. Check that Ollama is running and the model is configured; see kanjilens_fusion.log.")
        kb._klog.error("Ollama example generation failed:\n%s", error)


class AIToolsPage(QWidget):
    """Persistent, non-modal Ollama chat and AnkiConnect workspace."""
    def __init__(self, main):
        super().__init__()
        self.main = main
        self._chat_messages = [{
            "role": "system",
            "content": ("You are a careful Japanese-language tutor. Explain Japanese readings, "
                        "grammar and nuance clearly. Distinguish certainty from uncertainty; "
                        "do not invent readings or dictionary meanings.")
        }]
        self._chat_busy = False
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(13)
        root.addWidget(make_heading("AI & Anki", "A persistent local Ollama chat, OCR context handoff, and direct AnkiConnect export."))
        split = QSplitter(Qt.Orientation.Horizontal)
        split.setChildrenCollapsible(False)

        chat = card(name="surface")
        cl = QVBoxLayout(chat)
        cl.setContentsMargins(15, 14, 15, 15)
        header = QHBoxLayout()
        header.addWidget(QLabel("OLLAMA CHAT"))
        header.addStretch(1)
        self.model_combo = QComboBox()
        self.model_combo.setMinimumWidth(180)
        self.model_combo.setToolTip("Select an Ollama model already installed on this computer.")
        self.model_refresh = make_button("Refresh models")
        header.addWidget(self.model_combo)
        header.addWidget(self.model_refresh)
        cl.addLayout(header)
        self.chat_view = QTextBrowser()
        self.chat_view.setOpenExternalLinks(False)
        self.chat_view.setPlaceholderText("Your Japanese study conversation will appear here.")
        self.chat_view.setMinimumHeight(300)
        cl.addWidget(self.chat_view, 1)
        self.chat_input = QPlainTextEdit()
        self.chat_input.setPlaceholderText("Ask about a Japanese word, sentence, grammar point, or nuance…")
        self.chat_input.setMaximumHeight(92)
        cl.addWidget(self.chat_input)
        chat_actions = QHBoxLayout()
        self.insert_ocr_btn = make_button("Insert latest OCR")
        self.clear_chat_btn = make_button("Clear chat")
        self.chat_status = QLabel("Ollama connects locally at 127.0.0.1:11434")
        self.chat_status.setObjectName("subtleLabel")
        self.send_chat_btn = make_button("Send", True)
        chat_actions.addWidget(self.insert_ocr_btn)
        chat_actions.addWidget(self.clear_chat_btn)
        chat_actions.addWidget(self.chat_status, 1)
        chat_actions.addWidget(self.send_chat_btn)
        cl.addLayout(chat_actions)

        anki = card(name="surface")
        al = QVBoxLayout(anki)
        al.setContentsMargins(15, 14, 15, 15)
        al.addWidget(QLabel("ANKICONNECT"))
        note = QLabel("Send a Japanese word or phrase directly to the selected Anki deck. This uses Anki's Basic note type (Front / Back) and does not alter existing cards.")
        note.setWordWrap(True)
        note.setObjectName("subtleLabel")
        al.addWidget(note)
        deck_row = QHBoxLayout()
        self.deck_combo = QComboBox()
        self.deck_combo.setMinimumHeight(38)
        self.deck_refresh = make_button("↻")
        deck_row.addWidget(self.deck_combo, 1)
        deck_row.addWidget(self.deck_refresh)
        al.addLayout(deck_row)
        al.addWidget(QLabel("JAPANESE"))
        self.anki_japanese = QLineEdit()
        self.anki_japanese.setPlaceholderText("日本語")
        al.addWidget(self.anki_japanese)
        al.addWidget(QLabel("READING"))
        self.anki_reading = QLineEdit()
        self.anki_reading.setPlaceholderText("にほんご")
        al.addWidget(self.anki_reading)
        al.addWidget(QLabel("MEANING / BACK"))
        self.anki_meaning = QPlainTextEdit()
        self.anki_meaning.setPlaceholderText("Japanese meaning or explanation")
        self.anki_meaning.setMaximumHeight(95)
        al.addWidget(self.anki_meaning)
        self.use_entry_btn = make_button("Use selected dictionary entry")
        self.send_anki_btn = make_button("Send to Anki", True)
        al.addWidget(self.use_entry_btn)
        al.addWidget(self.send_anki_btn)
        self.anki_status = QLabel("Anki must be running with AnkiConnect installed.")
        self.anki_status.setObjectName("subtleLabel")
        self.anki_status.setWordWrap(True)
        al.addWidget(self.anki_status)
        al.addSpacing(10)
        al.addWidget(QLabel("WORD LIST EXPORT"))
        self.export_list_combo = QComboBox()
        al.addWidget(self.export_list_combo)
        self.export_queue_btn = make_button("Export list to Anki queue")
        al.addWidget(self.export_queue_btn)
        queue_note = QLabel("Creates / updates anki_queue.json in the app folder for a portable vocabulary export.")
        queue_note.setObjectName("subtleLabel")
        queue_note.setWordWrap(True)
        al.addWidget(queue_note)
        al.addStretch(1)

        split.addWidget(chat)
        split.addWidget(anki)
        split.setSizes([680, 410])
        root.addWidget(split, 1)
        self.model_refresh.clicked.connect(self.refresh_models)
        self.deck_refresh.clicked.connect(self.refresh_decks)
        self.send_chat_btn.clicked.connect(self.send_chat)
        self.chat_input.installEventFilter(self)
        self.insert_ocr_btn.clicked.connect(self.insert_latest_ocr)
        self.clear_chat_btn.clicked.connect(self.clear_chat)
        self.use_entry_btn.clicked.connect(self.use_current_entry)
        self.send_anki_btn.clicked.connect(self.send_to_anki)
        self.export_queue_btn.clicked.connect(self.export_queue)
        self.chat_view.append("<b>KanjiLens Fusion assistant</b><br>Ask a question about Japanese, or insert your most recent OCR capture.")

    def refresh_integrations(self):
        self.refresh_models()
        self.refresh_decks()
        rows = list(self.main._list_cache)
        preferred = self.main.default_list_id()
        self.export_list_combo.blockSignals(True)
        self.export_list_combo.clear()
        for row in rows:
            self.export_list_combo.addItem(str(row["name"]), int(row["id"]))
        idx = self.export_list_combo.findData(preferred) if preferred is not None else -1
        if idx >= 0:
            self.export_list_combo.setCurrentIndex(idx)
        self.export_list_combo.blockSignals(False)
        if not self.main._list_cache_ready:
            self.main.refresh_list_cache()

    def refresh_models(self):
        self.chat_status.setText("Checking local Ollama models…")
        self.main.submit_task(
            f"ollama-model-list-{time.time_ns()}", kb.ollama_get_models,
            self._models_ready, lambda error: self.chat_status.setText("Ollama is not available; start Ollama and retry."))

    def _models_ready(self, models):
        saved = str(kb._CURRENT_SETTINGS.get("ollama_model") or "")
        self.model_combo.blockSignals(True)
        self.model_combo.clear()
        for model in models or []:
            self.model_combo.addItem(str(model))
        if saved:
            index = self.model_combo.findText(saved)
            if index >= 0:
                self.model_combo.setCurrentIndex(index)
        self.model_combo.blockSignals(False)
        chosen = str(self.model_combo.currentText() or "").strip()
        changed = bool(chosen and chosen != saved)
        self.chat_status.setText(f"{len(models or [])} local model(s) available" if models else "Ollama is unavailable or no valid models are installed.")
        if chosen:
            kb.ollama_set_model(chosen)
            if changed:
                self.chat_status.setText(f"Model setting corrected to {chosen}; retrying failed sentence jobs…")
                self.main.submit_task(
                    f"ollama-requeue-failed-{time.time_ns()}",
                    kb.db_requeue_failed_example_jobs,
                    self._failed_sentence_jobs_requeued,
                    lambda error: kb._klog.warning("Could not requeue failed AI sentence jobs: %s", error),
                    lane="storage",
                )
            else:
                self.main._auto_sentence_paused = False
                self.main._auto_sentence_consecutive_failures = 0
                self.main.kick_auto_sentence_queue(delay_ms=350)

    def _failed_sentence_jobs_requeued(self, count):
        self.main._auto_sentence_paused = False
        self.main._auto_sentence_consecutive_failures = 0
        if count:
            self.chat_status.setText(f"Corrected model selected; {count} failed sentence job(s) queued for retry.")
        else:
            self.chat_status.setText("Ollama model is ready.")
        self.main.kick_auto_sentence_queue(delay_ms=350)

    def refresh_decks(self):
        self.anki_status.setText("Checking AnkiConnect…")
        self.main.submit_task(
            f"anki-decks-{time.time_ns()}", kb.anki_get_decks,
            self._decks_ready, self._decks_failed)

    def _decks_ready(self, decks):
        self.deck_combo.clear()
        self.deck_combo.addItems([str(x) for x in decks or []])
        self.anki_status.setText(f"AnkiConnect ready · {len(decks or [])} deck(s) found" if decks else "No Anki decks were returned.")

    def _decks_failed(self, error):
        self.anki_status.setText("AnkiConnect unavailable. Open Anki and check the AnkiConnect add-on.")
        kb._klog.info("Anki deck refresh failed: %s", error)

    def insert_latest_ocr(self):
        self.insert_ocr_btn.setEnabled(False)
        self.chat_status.setText("Loading the latest OCR text…")
        self.main.submit_task(
            f"ai-latest-ocr-{time.time_ns()}", lambda: kb.db_get_ocr_history(limit=1),
            self._latest_ocr_loaded, self._latest_ocr_failed)

    def _latest_ocr_loaded(self, rows):
        self.insert_ocr_btn.setEnabled(True)
        if not rows:
            QMessageBox.information(self, "No OCR history", "Capture some text first; its recognized text will be available here.")
            return
        text = str(rows[0]["raw_text"] or "").strip()
        if text:
            current = self.chat_input.toPlainText().strip()
            prefix = f"[Latest OCR] {text}\n\nPlease explain this Japanese word or sentence, including readings and grammar."
            self.chat_input.setPlainText((current + "\n\n" + prefix).strip() if current else prefix)
            self.chat_input.setFocus()
            self.chat_status.setText("Latest OCR text inserted.")

    def _latest_ocr_failed(self, error):
        self.insert_ocr_btn.setEnabled(True)
        kb._klog.warning("Inserting latest OCR into Ollama chat failed: %s", error)
        self.chat_status.setText("Could not load the latest OCR text; see the app log.")

    def clear_chat(self):
        self._chat_messages = self._chat_messages[:1]
        self.chat_view.clear()
        self.chat_view.append("<b>KanjiLens Fusion assistant</b><br>Conversation cleared.")

    def send_chat(self):
        if self._chat_busy:
            return
        message = self.chat_input.toPlainText().strip()
        if not message:
            return
        self.chat_input.clear()
        self._chat_messages.append({"role": "user", "content": message})
        self.chat_view.append("<div style='margin-top:10px'><b>You</b><br>" + DictionaryPage._escape(message).replace("\n", "<br>") + "</div>")
        self.chat_view.verticalScrollBar().setValue(self.chat_view.verticalScrollBar().maximum())
        self._chat_busy = True
        self.send_chat_btn.setEnabled(False)
        self.chat_status.setText("Ollama is responding…")
        messages = [dict(item) for item in self._chat_messages]
        model = self.model_combo.currentText().strip()
        self.main.submit_task(
            f"ai-chat-{time.time_ns()}", lambda: kb.ollama_chat(messages, model),
            self._chat_done, self._chat_failed)

    def _chat_done(self, response):
        self._chat_busy = False
        self.send_chat_btn.setEnabled(True)
        self._chat_messages.append({"role": "assistant", "content": str(response)})
        self.chat_view.append("<div style='margin-top:10px'><b>Assistant</b><br>" + DictionaryPage._escape(response).replace("\n", "<br>") + "</div>")
        self.chat_view.verticalScrollBar().setValue(self.chat_view.verticalScrollBar().maximum())
        self.chat_status.setText("Ready")

    def _chat_failed(self, error):
        self._chat_busy = False
        self.send_chat_btn.setEnabled(True)
        self.chat_status.setText("Ollama request failed; check the local service and model.")
        self.chat_view.append("<span style='color:#f08b8b'>" + DictionaryPage._escape(str(error)) + "</span>")
        kb._klog.warning("Ollama chat failed: %s", error)

    def use_current_entry(self):
        entry = self.main.current_entry
        if not entry:
            QMessageBox.information(self, "No dictionary entry", "Select a dictionary result first.")
            return
        self.anki_japanese.setText(entry_headword(entry))
        self.anki_reading.setText(entry_reading(entry))
        self.anki_meaning.setPlainText(entry_meaning(entry, 10))
        self.anki_status.setText("Dictionary entry copied into the Anki fields.")

    def send_to_anki(self):
        deck = self.deck_combo.currentText().strip()
        japanese = self.anki_japanese.text().strip()
        reading = self.anki_reading.text().strip()
        meaning = self.anki_meaning.toPlainText().strip()
        if not deck:
            QMessageBox.information(self, "No Anki deck", "Refresh Anki decks and select a destination deck.")
            return
        if not japanese:
            QMessageBox.information(self, "Japanese text required", "Enter Japanese text or use a selected dictionary entry.")
            return
        self.send_anki_btn.setEnabled(False)
        self.anki_status.setText("Sending note to Anki…")
        self.main.submit_task(
            f"anki-add-note-{time.time_ns()}",
            lambda: kb.anki_add_basic_note(deck, japanese, reading, meaning),
            lambda note_id: self._anki_sent(note_id, japanese),
            self._anki_send_failed)

    def _anki_sent(self, note_id, japanese):
        self.send_anki_btn.setEnabled(True)
        self.anki_status.setText(f"Added {japanese} to Anki · note ID {note_id}")

    def _anki_send_failed(self, error):
        self.send_anki_btn.setEnabled(True)
        self.anki_status.setText("Anki note was not added. Check AnkiConnect and the selected deck.")
        kb._klog.warning("Anki note export failed: %s", error)

    def export_queue(self):
        list_id = self.export_list_combo.currentData()
        if list_id is None:
            QMessageBox.information(self, "No word list", "Create or select a word list first.")
            return
        self.export_queue_btn.setEnabled(False)
        self.anki_status.setText("Preparing portable Anki queue…")
        self.main.submit_task(
            f"anki-queue-{time.time_ns()}", lambda: kb.db_export_anki_queue(int(list_id)),
            self._queue_ready, lambda error: self._queue_failed(error))

    def _queue_ready(self, result):
        self.export_queue_btn.setEnabled(True)
        count, path = result
        self.anki_status.setText(f"Added {count} new word(s) to {path}")

    def _queue_failed(self, error):
        self.export_queue_btn.setEnabled(True)
        self.anki_status.setText("Could not export the word list. See the app log.")
        kb._klog.warning("Anki queue export failed: %s", error)

    def eventFilter(self, watched, event):
        if watched is self.chat_input and event.type() == QEvent.Type.KeyPress:
            if event.key() in (Qt.Key.Key_Return, Qt.Key.Key_Enter) and not (event.modifiers() & Qt.KeyboardModifier.ShiftModifier):
                self.send_chat()
                return True
        return super().eventFilter(watched, event)


class PotPlayerPage(QWidget):
    def __init__(self, main):
        super().__init__()
        self.main = main
        self._busy = False
        root = QVBoxLayout(self)
        root.setContentsMargins(22, 18, 22, 20)
        root.setSpacing(14)
        root.addWidget(make_heading("PotPlayer Bridge", "A local web dictionary for PotPlayer subtitles, with phrase lookup, one-click saving, and a persistent activity log."))
        state = card(name="surface")
        sl = QVBoxLayout(state)
        sl.setContentsMargins(18, 16, 18, 16)
        row = QHBoxLayout()
        self.status_dot = QLabel("●")
        self.status_dot.setObjectName("statusDot")
        self.state_title = QLabel("Checking local bridge…")
        self.state_title.setObjectName("sectionTitle")
        row.addWidget(self.status_dot)
        row.addWidget(self.state_title)
        row.addStretch(1)
        self.refresh_btn = make_button("Refresh status")
        self.start_btn = make_button("Start / Restart bridge", True)
        row.addWidget(self.refresh_btn)
        row.addWidget(self.start_btn)
        sl.addLayout(row)
        self.url_label = QLabel(f"{self.main.service.base_url}/potplayer/?subtitle=%%SS")
        self.url_label.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
        self.url_label.setObjectName("monoLabel")
        sl.addWidget(self.url_label)
        btnrow = QHBoxLayout()
        self.open_btn = make_button("Open bridge page")
        self.copy_btn = make_button("Copy URL")
        btnrow.addWidget(self.open_btn)
        btnrow.addWidget(self.copy_btn)
        btnrow.addStretch(1)
        sl.addLayout(btnrow)
        root.addWidget(state)

        info = card(name="surface")
        il = QVBoxLayout(info)
        il.setContentsMargins(18, 16, 18, 16)
        label = QLabel("HOW TO CONNECT")
        label.setObjectName("eyebrow")
        il.addWidget(label)
        instructions = QLabel(
            "1. In PotPlayer, open Preferences (F5) → Subtitles → Word Searching → Add. Set the Path to: "
            f"{self.main.service.base_url}/potplayer/?subtitle=%%SS\n"
            "2. %%SS passes the complete current subtitle. Do not use %s here: %s passes only the clicked word. "
            "KanjiLens tokenizes the full subtitle once, then you choose a detected term in its log.\n"
            "3. The lookup page lets you edit the subtitle and press Enter to append a fresh tokenization, remove logged terms, "
            "look up definitions, and add the chosen dictionary entry to a selected KanjiLens word list.\n"
            "4. The bridge is bound to 127.0.0.1 only; local word lists and dictionary data stay on this computer."
        )
        instructions.setWordWrap(True)
        instructions.setObjectName("instructions")
        il.addWidget(instructions)
        root.addWidget(info)

        logcard = card(name="surface")
        ll = QVBoxLayout(logcard)
        ll.setContentsMargins(16, 14, 16, 14)
        h = QHBoxLayout()
        h.addWidget(QLabel("RECENT LOOKUPS"))
        h.addStretch(1)
        self.recent_count = QLabel("0 events")
        self.recent_count.setObjectName("subtleLabel")
        h.addWidget(self.recent_count)
        self.reload_recent_btn = make_button("Reload")
        h.addWidget(self.reload_recent_btn)
        ll.addLayout(h)
        self.table = QTableWidget(0, 4)
        self.table.setHorizontalHeaderLabels(["Time", "Japanese", "Reading", "Meaning"])
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._show_recent_context_menu)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.verticalHeader().setVisible(False)
        self.table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        self.table.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        self.table.setMaximumHeight(260)
        ll.addWidget(self.table)
        root.addWidget(logcard, 1)

        self.refresh_btn.clicked.connect(self.refresh_status)
        self.start_btn.clicked.connect(self.start_service)
        self.open_btn.clicked.connect(self.open_dictionary)
        self.copy_btn.clicked.connect(self.copy_url)
        self.reload_recent_btn.clicked.connect(self.refresh_recent)
        self._timer = QTimer(self)
        self._timer.setInterval(30000)
        self._timer.timeout.connect(self.refresh_status)
        # MainWindow starts polling and loads recent events only while this page is visible.

    def _show_recent_context_menu(self, pos):
        item = self.table.itemAt(pos)
        if item is not None and not item.isSelected():
            self.table.clearSelection(); self.table.selectRow(item.row())
        row = self.table.currentRow()
        if row < 0: return
        jp = self.table.item(row, 1).text() if self.table.item(row, 1) else ""
        reading = self.table.item(row, 2).text() if self.table.item(row, 2) else ""
        menu = QMenu(self)
        menu.addAction("Open Japanese in Dictionary", lambda: self.main.show_dictionary_query(jp))
        menu.addAction(f"Save to {self.main.list_name_for_id(self.main.default_list_id())}",
                       lambda w=jp, r=reading, m=(self.table.item(row, 3).text() if self.table.item(row, 3) else ""): self.main.add_raw_word_to_list(w, r, m))
        menu.addAction("Copy Japanese", lambda: QApplication.clipboard().setText(jp))
        menu.addAction("Copy reading", lambda: QApplication.clipboard().setText(reading))
        menu.exec(self.table.mapToGlobal(pos))

    def start_service(self):
        ok = self.main.service.start()
        if ok:
            self.main.set_status("PotPlayer bridge is running")
        else:
            self.main.set_status(f"PotPlayer bridge failed to start: {self.main.service.last_error}")
        self.refresh_status()

    def refresh_status(self):
        # The desktop owns this server; checking its local thread state avoids
        # self-HTTP requests, timeout exceptions and repeated failed pool jobs.
        service = self.main.service
        if service.running:
            self._health_ok({"host": service.host, "port": service.port,
                             "dictionary_available": bool(kb._CURRENT_SETTINGS.get("online_dictionary", True))})
        else:
            self._health_failed(service.last_error or "Local bridge thread is not running")

    def _health_ok(self, data):
        self._busy = False
        self.status_dot.setStyleSheet(f"color:{C['green']};font-size:18px")
        self.state_title.setText(f"Bridge online · {data.get('host')}:{data.get('port')}")
        if not data.get("dictionary_available"):
            self.main.set_status("Bridge is online. Online dictionary lookup is disabled; saved words and cache remain available.")

    def _health_failed(self, error):
        self._busy = False
        self.status_dot.setStyleSheet(f"color:{C['red']};font-size:18px")
        detail = str(error or self.main.service.last_error or "Local bridge thread is not running")
        self.state_title.setText("Bridge offline · " + detail[:110])

    def refresh_recent(self):
        if getattr(self, "_recent_busy", False):
            return
        self._recent_busy = True
        def work():
            return self.main.service.recent_rows(40)
        self.main.submit_task(f"pot-recent-{time.time_ns()}", work, self._recent_ok, self._recent_failed)

    def _recent_ok(self, rows):
        self._recent_busy = False
        self.table.setRowCount(len(rows))
        for i, row in enumerate(rows):
            stamp = str(row.get("occurred_at", "")).replace("T", " ")[-8:]
            for j, value in enumerate([stamp, row.get("japanese", ""), row.get("reading", ""), row.get("meaning", "")]):
                self.table.setItem(i, j, QTableWidgetItem(str(value or "")))
        self.recent_count.setText(f"{len(rows)} recent events")

    def _recent_failed(self, _error):
        self._recent_busy = False

    def open_dictionary(self):
        if not self.main.service.running:
            self.start_service()
        QDesktopServices.openUrl(QUrl(self.main.service.base_url + "/potplayer/?subtitle=" + quote("今日は鎌を使って畑の草を刈る。")))

    def copy_url(self):
        QApplication.clipboard().setText(self.main.service.base_url + "/potplayer/?subtitle=%%SS")
        self.main.set_status("PotPlayer full-subtitle URL copied · use %%SS in Word Searching")


class HotkeyCaptureButton(QPushButton):
    """A button that, when clicked, waits for the next key press and reports
    it as a normalized combo string ('ctrl+print_screen') via combo_captured.

    Reads Qt's own key/modifier enums directly rather than going through
    QKeySequenceEdit's text round-trip (QKeySequence.toString()/fromString()),
    which this app has no way to exercise against a real Qt build before
    shipping - this keeps the whole mapping in one place this code controls.
    """
    combo_captured = Signal(str)

    _KEY_NAMES = {
        Qt.Key.Key_Print: "print_screen", Qt.Key.Key_Pause: "pause",
        Qt.Key.Key_ScrollLock: "scroll_lock", Qt.Key.Key_Insert: "insert",
        Qt.Key.Key_Delete: "delete", Qt.Key.Key_Home: "home", Qt.Key.Key_End: "end",
        Qt.Key.Key_PageUp: "page_up", Qt.Key.Key_PageDown: "page_down",
        Qt.Key.Key_Escape: "esc", Qt.Key.Key_Tab: "tab", Qt.Key.Key_Space: "space",
        Qt.Key.Key_F1: "f1", Qt.Key.Key_F2: "f2", Qt.Key.Key_F3: "f3", Qt.Key.Key_F4: "f4",
        Qt.Key.Key_F5: "f5", Qt.Key.Key_F6: "f6", Qt.Key.Key_F7: "f7", Qt.Key.Key_F8: "f8",
        Qt.Key.Key_F9: "f9", Qt.Key.Key_F10: "f10", Qt.Key.Key_F11: "f11", Qt.Key.Key_F12: "f12",
    }
    _IDLE_TEXT = "Click, then press a key…"

    def __init__(self, initial_combo="", parent=None):
        super().__init__(describe_hotkey_combo(initial_combo) if initial_combo else self._IDLE_TEXT, parent)
        self._listening = False
        self._current_combo = initial_combo or ""
        self.setToolTip("Click this button, then press the key combination you want.")
        self.clicked.connect(self._begin_listen)

    def _begin_listen(self):
        self._listening = True
        self.setText("Press a key… (Esc cancels)")
        self.setFocus(Qt.FocusReason.OtherFocusReason)

    def set_combo_text(self, combo):
        self._current_combo = combo or ""
        self.setText(describe_hotkey_combo(combo) if combo else self._IDLE_TEXT)

    def keyPressEvent(self, event):
        if not self._listening:
            super().keyPressEvent(event)
            return
        key = event.key()
        if key in (Qt.Key.Key_Control, Qt.Key.Key_Shift, Qt.Key.Key_Alt, Qt.Key.Key_Meta):
            return  # modifiers alone; keep waiting for the real key
        if key == Qt.Key.Key_Escape and event.modifiers() == Qt.KeyboardModifier.NoModifier:
            self._listening = False
            self.set_combo_text(getattr(self, "_current_combo", ""))
            return
        mods = event.modifiers()
        parts = []
        if mods & Qt.KeyboardModifier.ControlModifier: parts.append("ctrl")
        if mods & Qt.KeyboardModifier.ShiftModifier: parts.append("shift")
        if mods & Qt.KeyboardModifier.AltModifier: parts.append("alt")
        if mods & Qt.KeyboardModifier.MetaModifier: parts.append("win")
        name = self._KEY_NAMES.get(key)
        if name is None:
            text = event.text().strip()
            if text and text.isalnum() and len(text) == 1:
                name = text.lower()
        self._listening = False
        if name is None:
            self.setText("Unsupported key - click to try again")
            return
        parts.append(name)
        combo = "+".join(parts)
        self.set_combo_text(combo)
        self.combo_captured.emit(combo)

    def focusOutEvent(self, event):
        if self._listening:
            self._listening = False
            self.set_combo_text(getattr(self, "_current_combo", ""))
        super().focusOutEvent(event)


class _FitContent(QWidget):
    """Scroll-area content with a width cap. Qt sizes a scroll area's content from its
    height-for-width at the *viewport* width, ignoring this cap, so wrapped text ends up
    squeezed. The owning _FitScrollArea fixes the content's minimum height at the real width."""

    def __init__(self, max_width=1080):
        super().__init__()
        self.setMaximumWidth(max_width)
        self.fit_callback = None

    def event(self, event):
        result = super().event(event)
        if event.type() == QEvent.Type.LayoutRequest and self.fit_callback is not None:
            QTimer.singleShot(0, self.fit_callback)
        return result


class _FitScrollArea(QScrollArea):
    def setWidget(self, widget):
        super().setWidget(widget)
        if isinstance(widget, _FitContent):
            widget.fit_callback = self.fit_content

    def fit_content(self):
        content = self.widget()
        layout = content.layout() if content is not None else None
        if layout is None:
            return
        width = max(240, min(self.viewport().width(), content.maximumWidth()))
        needed = layout.totalHeightForWidth(width)
        if needed > 0 and content.minimumHeight() != needed:
            content.setMinimumHeight(needed)

    def resizeEvent(self, event):
        self.fit_content()
        super().resizeEvent(event)
        self.fit_content()


class SettingsPage(QWidget):
    TEXT_SIZE_CHOICES = (("Compact", 90), ("Standard", 100), ("Large", 115), ("Extra large", 130), ("Huge", 150))

    # -- small layout helpers -------------------------------------------------
    @staticmethod
    def _hairline():
        line = QFrame()
        line.setObjectName("hairline")
        line.setFrameShape(QFrame.Shape.NoFrame)
        line.setFixedHeight(1)
        return line

    def _section(self, title, note=""):
        frame = card(name="surface")
        lay = QVBoxLayout(frame)
        lay.setContentsMargins(22, 18, 22, 20)
        lay.setSpacing(10)
        heading = QLabel(title)
        heading.setObjectName("sectionTitle")
        lay.addWidget(heading)
        if note:
            sub_label = QLabel(note)
            sub_label.setObjectName("subtleLabel")
            sub_label.setWordWrap(True)
            lay.addWidget(sub_label)
        return frame, lay

    @staticmethod
    def _row(title, hint, control, control_stretch=False):
        """A label on the left (with an optional hint under it) and the control on the right."""
        row = QHBoxLayout()
        row.setContentsMargins(0, 6, 0, 6)
        row.setSpacing(24)
        text = QVBoxLayout()
        text.setSpacing(3)
        name = QLabel(title)
        name.setObjectName("settingTitle")
        name.setWordWrap(True)
        text.addWidget(name)
        if hint:
            hint_label = QLabel(hint)
            hint_label.setObjectName("subtleLabel")
            hint_label.setWordWrap(True)
            text.addWidget(hint_label)
        row.addLayout(text, 3 if control_stretch else 1)
        if control_stretch:
            row.addWidget(control, 2)
        else:
            row.addWidget(control, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        return row

    def __init__(self, main):
        super().__init__()
        self.main = main
        outer = QVBoxLayout(self)
        outer.setContentsMargins(22, 18, 22, 0)
        outer.setSpacing(0)
        head_row = QHBoxLayout()
        head_row.addWidget(make_heading("Settings", f"KanjiLens Fusion {APP_VERSION} · changes are saved automatically"), 1)
        self.saved_label = QLabel("")
        self.saved_label.setObjectName("savedBadge")
        self.saved_label.hide()
        head_row.addWidget(self.saved_label, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop)
        outer.addLayout(head_row)
        self._saved_timer = QTimer(self)
        self._saved_timer.setSingleShot(True)
        self._saved_timer.setInterval(2600)
        self._saved_timer.timeout.connect(self.saved_label.hide)

        scroll = _FitScrollArea()
        scroll.setObjectName("settingsScroll")
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        scroll.setAlignment(Qt.AlignmentFlag.AlignHCenter | Qt.AlignmentFlag.AlignTop)
        content = _FitContent(1180)
        content.setObjectName("settingsContent")
        body = QVBoxLayout(content)
        body.setContentsMargins(8, 2, 16, 26)
        body.setSpacing(16)
        scroll.setWidget(content)
        outer.addWidget(scroll, 1)
        self.scroll_area = scroll

        # ---- Dictionary -------------------------------------------------------
        dict_card, dl = self._section("Dictionary", "How words are shown. Text size applies to the result list, the definition, examples and kanji details.")
        self.text_size_combo = QComboBox()
        self.text_size_combo.setMinimumWidth(210)
        self.text_size_combo.setMinimumHeight(38)
        for label, percent in self.TEXT_SIZE_CHOICES:
            self.text_size_combo.addItem(f"{label} · {percent}%", percent)
        dl.addLayout(self._row("Text size", "The A− / A＋ buttons next to the search box change the same setting.", self.text_size_combo))
        self.size_preview_box = QFrame()
        self.size_preview_box.setObjectName("sizePreviewBox")
        preview_lay = QVBoxLayout(self.size_preview_box)
        preview_lay.setContentsMargins(20, 12, 20, 14)
        self.size_preview = QLabel("")
        self.size_preview.setObjectName("sizePreview")
        self.size_preview.setWordWrap(False)   # a fixed three-line sample: no height-for-width surprises
        self.size_preview.setTextFormat(Qt.TextFormat.RichText)
        preview_lay.addWidget(self.size_preview)
        dl.addWidget(self.size_preview_box)
        dl.addWidget(self._hairline())
        self.show_kanji_toggle = ToggleSwitch(bool(kb.get_setting("dict_show_kanji_breakdown", True)))
        dl.addLayout(self._row("Show kanji details under a definition",
                               "Readings and meanings of each character, kept small and grey so the definition stays the focus.",
                               self.show_kanji_toggle))
        dl.addWidget(self._hairline())
        self.online_dictionary = ToggleSwitch(bool(kb._CURRENT_SETTINGS.get("online_dictionary", True)))
        self.online_dictionary.setToolTip("Search text is sent to Jisho.org when this option is enabled.")
        dl.addLayout(self._row("Use Jisho.org when nothing fresh is cached",
                               "Search text is sent to Jisho.org. Turn this off to stay fully offline; your lists and cached results still work.",
                               self.online_dictionary))
        body.addWidget(dict_card)

        # ---- OCR ----------------------------------------------------------------
        ocr_card, ol = self._section("OCR", "Screen text recognition speed and behaviour.")
        self.ocr_device_combo = QComboBox()
        self.ocr_device_combo.setMinimumWidth(250)
        self.ocr_device_combo.setMinimumHeight(38)
        self.ocr_device_combo.addItem("Automatic (GPU when available)", "auto")
        self.ocr_device_combo.addItem("CPU only", "cpu")
        ol.addLayout(self._row("Run OCR on", "Takes effect the next time KanjiLens starts. Pick CPU only if a game needs every bit of the GPU.", self.ocr_device_combo))
        ol.addWidget(self._hairline())
        self.keep_warm_toggle = ToggleSwitch(bool(kb.get_setting("ocr_keep_warm", True)))
        ol.addLayout(self._row("Keep OCR ready while idle",
                               "Runs a tiny scan every few minutes so the first capture after a break is as quick as the next one.",
                               self.keep_warm_toggle))
        self.ocr_runtime_label = QLabel("OCR runtime: checking…")
        self.ocr_runtime_label.setObjectName("subtleLabel")
        ol.addWidget(self.ocr_runtime_label)
        body.addWidget(ocr_card)

        # ---- Hotkeys ------------------------------------------------------------
        hotkey_card, hl = self._section(
            "Global hotkeys",
            "These work from any window, so choose combinations no other app uses. Click a button, then press the new keys. Changes apply immediately.")
        self.hotkey_capture_btn = HotkeyCaptureButton(kb.get_hotkey("capture", HOTKEY_DEFAULTS["capture"]))
        self.hotkey_search_btn = HotkeyCaptureButton(kb.get_hotkey("search", HOTKEY_DEFAULTS["search"]))
        for button in (self.hotkey_capture_btn, self.hotkey_search_btn):
            button.setMinimumWidth(250)
            button.setMinimumHeight(38)
        hl.addLayout(self._row("Capture a region", "Dims the screen so you can drag a box around the text.", self.hotkey_capture_btn))
        hl.addWidget(self._hairline())
        hl.addLayout(self._row("Open dictionary search",
                               "Brings KanjiLens to the front with the cursor in the search box, ready to type. Nothing is pasted from the clipboard.",
                               self.hotkey_search_btn))
        hotkey_foot = QHBoxLayout()
        self.hotkey_status = QLabel("")
        self.hotkey_status.setWordWrap(True)
        self.hotkey_status.setObjectName("subtleLabel")
        self.hotkey_reset_btn = make_button("Reset to defaults")
        hotkey_foot.addWidget(self.hotkey_status, 1)
        hotkey_foot.addWidget(self.hotkey_reset_btn)
        hl.addLayout(hotkey_foot)
        body.addWidget(hotkey_card)

        # ---- Draw pad -------------------------------------------------------------
        draw_card, wl = self._section("Handwriting pad")
        self.draw_open_btn = make_button("Open Draw pad")
        wl.addLayout(self._row("Draw a kanji to look it up",
                               "Draw it, tap the right candidate, and it is typed into the search box. Shortcut: Ctrl+Shift+D.",
                               self.draw_open_btn))
        self.draw_status = QLabel("")
        self.draw_status.setObjectName("subtleLabel")
        self.draw_status.setWordWrap(True)
        wl.addWidget(self.draw_status)
        body.addWidget(draw_card)

        # ---- AI / examples ----------------------------------------------------------
        ai_card, al = self._section("AI example sentences (optional)",
                                    "Needs Ollama running on this PC with an installed model. Everything else in KanjiLens works without it.")
        self.model_input = QLineEdit(str(kb._CURRENT_SETTINGS.get("ollama_model") or ""))
        self.model_input.setPlaceholderText("e.g. gemma4:12b")
        self.model_input.setMinimumHeight(38)
        al.addLayout(self._row("Ollama model", "Press Enter or click away to save.", self.model_input, control_stretch=True))
        al.addWidget(self._hairline())
        self.auto_examples = ToggleSwitch(bool(kb._CURRENT_SETTINGS.get("auto_generate_word_examples", True)))
        self.auto_examples.setToolTip("Generation runs one word at a time in the background. OCR capture and OCR inference take priority.")
        al.addLayout(self._row("Write an example sentence when a word is saved",
                               "Runs one word at a time in the background; OCR always has priority.",
                               self.auto_examples))
        body.addWidget(ai_card)

        # ---- Diagnostics --------------------------------------------------------------
        diag_card, gl = self._section("Health check", "What this PC is running and where the files are.")
        self.diag_grid = QGridLayout()
        self.diag_grid.setContentsMargins(0, 4, 0, 4)
        self.diag_grid.setHorizontalSpacing(26)
        self.diag_grid.setVerticalSpacing(9)
        self.diag_grid.setColumnMinimumWidth(0, 190)
        self.diag_grid.setColumnStretch(1, 1)
        loading = QLabel("Checking…")
        loading.setObjectName("subtleLabel")
        self.diag_grid.addWidget(loading, 0, 0)
        gl.addLayout(self.diag_grid)
        self._diag_checks = []
        btnrow = QHBoxLayout()
        self.refresh_btn = make_button("Refresh", True)
        self.copy_diag_btn = make_button("Copy report")
        self.open_log_btn = make_button("Open log file")
        self.open_folder_btn = make_button("Open app folder")
        for button in (self.refresh_btn, self.copy_diag_btn, self.open_log_btn, self.open_folder_btn):
            btnrow.addWidget(button)
        btnrow.addStretch(1)
        gl.addSpacing(4)
        gl.addLayout(btnrow)
        body.addWidget(diag_card)

        # ---- Private online diagnostics (unchanged behaviour) ----------------------------
        cloud_card, cl = self._section(
            "Private online diagnostics",
            "Logs stay on this PC unless you choose to upload them. An upload contains the newest sanitized log text "
            "(recognized OCR text and drawing candidates may remain), but never screenshots, the vocabulary database, "
            "settings file, dictionary databases or model weights. Each read-only link expires after 14 days. "
            "Cloudflare may process normal connection metadata such as your IP address and request time; the app "
            "does not add your IP address to the stored log bundle.")
        cloud_buttons = QHBoxLayout()
        self.cloud_import_btn = make_button("Connect private log storage", True)
        self.cloud_upload_btn = make_button("Upload sanitized diagnostics")
        cloud_buttons.addWidget(self.cloud_import_btn)
        cloud_buttons.addWidget(self.cloud_upload_btn)
        cloud_buttons.addStretch(1)
        cl.addLayout(cloud_buttons)
        self.cloud_status = QLabel("")
        self.cloud_status.setWordWrap(True)
        self.cloud_status.setObjectName("subtleLabel")
        cl.addWidget(self.cloud_status)
        body.addWidget(cloud_card)

        # ---- About your data -------------------------------------------------------------------
        data_card, bl = self._section(
            "Your data",
            "Saved vocabulary, personal notes, example sentences, review schedule, lookup cache, text-only OCR history and PotPlayer "
            "activity are stored in the app database on this PC. OCR screenshots are kept in memory and are not written to disk "
            "automatically. Ollama example generation requires Ollama to be running locally with an installed model.")
        body.addWidget(data_card)
        body.addStretch(1)

        self._sync_controls()
        # Autosave: every control writes its setting the moment it changes.
        self.text_size_combo.activated.connect(self._text_size_chosen)
        self.show_kanji_toggle.toggled.connect(self._show_kanji_toggled)
        self.online_dictionary.toggled.connect(lambda _v: self.save_online_dictionary())
        self.ocr_device_combo.activated.connect(self._ocr_device_chosen)
        self.keep_warm_toggle.toggled.connect(self._keep_warm_toggled)
        self.model_input.editingFinished.connect(self._model_edited)
        self.auto_examples.toggled.connect(lambda _v: self.save_auto_examples())
        self.draw_open_btn.clicked.connect(lambda _checked=False: self.main.show_draw_pad())
        self.refresh_btn.clicked.connect(self.refresh)
        self.copy_diag_btn.clicked.connect(self.copy_report)
        self.open_log_btn.clicked.connect(self.open_log)
        self.open_folder_btn.clicked.connect(self.open_folder)
        self.cloud_import_btn.clicked.connect(self.import_cloud_setup)
        self.cloud_upload_btn.clicked.connect(self.upload_cloud_diagnostics)
        self.hotkey_capture_btn.combo_captured.connect(lambda combo: self.save_hotkey("capture", combo))
        self.hotkey_search_btn.combo_captured.connect(lambda combo: self.save_hotkey("search", combo))
        self.hotkey_reset_btn.clicked.connect(self.reset_hotkeys)
        QTimer.singleShot(0, self.refresh)

    # -- autosave plumbing --------------------------------------------------------------
    def _flash_saved(self, text="Saved"):
        self.saved_label.setText(f"✓ {text}")
        self.saved_label.show()
        self._saved_timer.start()

    def _sync_controls(self):
        """Show the stored values without triggering autosave (the Dictionary page's
        A−/A＋ buttons can change the text size while this page is hidden)."""
        percent = int(round(kb.dictionary_text_scale() * 100))
        values = [self.text_size_combo.itemData(i) for i in range(self.text_size_combo.count())]
        nearest = min(range(len(values)), key=lambda i: abs(values[i] - percent))
        for widget, setter in (
            (self.text_size_combo, lambda: self.text_size_combo.setCurrentIndex(nearest)),
            (self.show_kanji_toggle, lambda: self.show_kanji_toggle.setChecked(bool(kb.get_setting("dict_show_kanji_breakdown", True)))),
            (self.online_dictionary, lambda: self.online_dictionary.setChecked(bool(kb._CURRENT_SETTINGS.get("online_dictionary", True)))),
            (self.ocr_device_combo, lambda: self.ocr_device_combo.setCurrentIndex(
                max(0, self.ocr_device_combo.findData(str(kb.get_setting("ocr_device", "auto")).lower())))),
            (self.keep_warm_toggle, lambda: self.keep_warm_toggle.setChecked(bool(kb.get_setting("ocr_keep_warm", True)))),
            (self.auto_examples, lambda: self.auto_examples.setChecked(bool(kb._CURRENT_SETTINGS.get("auto_generate_word_examples", True)))),
        ):
            with QSignalBlocker(widget):
                setter()
        self._update_size_preview(values[nearest])

    def _update_size_preview(self, percent):
        scale = max(0.8, min(1.8, float(percent) / 100.0))
        self.size_preview.setText(
            f"<span style='color:{C['accent']};font-size:{int(round(12 * scale))}px;font-weight:700;letter-spacing:2px'>DEFINITION</span><br>"
            f"<span style='color:#ffffff;font-size:{int(round(25 * scale))}px;font-weight:600'>a burst of loud laughter</span><br>"
            f"<span style='color:{C['muted']};font-size:{int(round(15 * scale))}px'>哄笑 · こうしょう · noun, suru verb</span>")
        self.size_preview.adjustSize()
        self.size_preview.updateGeometry()
        self.size_preview_box.updateGeometry()

    def _text_size_chosen(self, _index=0):
        percent = int(self.text_size_combo.currentData() or 100)
        self._update_size_preview(percent)
        try:
            self.main.dict_page.set_text_scale(percent)
        except Exception:
            kb.set_setting("dictionary_text_scale", percent)
        self._flash_saved("Text size saved")

    def _show_kanji_toggled(self, checked):
        kb.set_setting("dict_show_kanji_breakdown", bool(checked))
        try:
            self.main.dict_page.refresh_detail()
        except Exception:
            pass
        self._flash_saved()

    def _ocr_device_chosen(self, _index=0):
        kb.set_setting("ocr_device", str(self.ocr_device_combo.currentData() or "auto"))
        self._flash_saved("Saved · applies after restart")

    def _keep_warm_toggled(self, checked):
        kb.set_setting("ocr_keep_warm", bool(checked))
        self._flash_saved()

    def _model_edited(self):
        text = self.model_input.text().strip()
        if text != str(kb._CURRENT_SETTINGS.get("ollama_model") or ""):
            self.save_model()

    def copy_report(self):
        lines = [f"KanjiLens Fusion {APP_VERSION}"] + [f"{key}: {value}" for key, value, _level in self._diag_checks]
        QApplication.clipboard().setText("\n".join(lines))
        self._flash_saved("Report copied")

    def _refresh_cloud_status(self):
        configured = diagnostics.cloud_configured()
        self.cloud_upload_btn.setEnabled(configured)
        self.cloud_status.setText(
            "Private diagnostics storage is connected. Upload is manual; no background log sharing is enabled."
            if configured else
            "Not connected. Deploy the included private Cloudflare Worker once, then import KanjiLens_Private_Diagnostics_Setup.json from your Documents folder."
        )

    def import_cloud_setup(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Import private diagnostics setup", str(BASE_DIR), "KanjiLens cloud setup (*.json);;JSON files (*.json)"
        )
        if not path:
            return
        try:
            endpoint = diagnostics.import_setup_file(path)
            # The setup file contains the upload-only credential in plaintext.
            # After DPAPI protection succeeds in settings, remove that copy.
            try:
                Path(path).unlink(missing_ok=True)
                removed = True
            except OSError:
                removed = False
            self._refresh_cloud_status()
            detail = "The setup file was deleted after import." if removed else "Please delete the setup file manually; it contains the upload credential."
            QMessageBox.information(
                self, "Private diagnostics connected",
                f"Connected to:\n{endpoint}\n\nThe upload credential is now protected using Windows DPAPI for this Windows account.\n{detail}"
            )
            kb._klog.info("Private diagnostics setup imported · setup_file_deleted=%s", removed)
        except Exception as exc:
            kb._klog.warning("Private diagnostics setup import failed · %s", exc, exc_info=True)
            QMessageBox.warning(self, "Could not connect diagnostics", str(exc))

    def upload_cloud_diagnostics(self):
        if not diagnostics.cloud_configured():
            self._refresh_cloud_status()
            QMessageBox.information(self, "Private diagnostics not connected", "Connect your private Cloudflare diagnostics storage first.")
            return
        answer = QMessageBox.question(
            self, "Upload sanitized diagnostics?",
            "This uploads the newest 1.5 MB of the app log after basic secret, email and Windows-username redaction. "
            "Recognized OCR text and drawing candidate characters may remain. Screenshots, OCR images, your vocabulary database, "
            "dictionary files, settings and model weights are excluded.\n\nAnyone with the generated link can read that uploaded log until it expires in 14 days. "
            "Cloudflare may process connection metadata such as your IP address and request time as the hosting provider; "
            "the app does not add your IP address to the uploaded log. Do you want to upload now?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if answer != QMessageBox.StandardButton.Yes:
            return
        self.cloud_upload_btn.setEnabled(False)
        self.cloud_status.setText("Uploading sanitized diagnostics…")
        self.main.submit_task(
            f"private-diagnostics-upload-{time.time_ns()}",
            lambda: diagnostics.upload_diagnostics(LOG_PATH, app_version=APP_VERSION),
            self._cloud_upload_ready,
            self._cloud_upload_failed,
            lane="storage",
        )

    def _cloud_upload_ready(self, result):
        url = str(result.get("share_url") or "")
        try:
            QApplication.clipboard().setText(url)
        except Exception:
            pass
        self.cloud_upload_btn.setEnabled(True)
        self.cloud_status.setText(f"Upload complete · {result.get('bytes', 0):,} bytes · expires {result.get('expires_at', 'in 14 days')} · link copied to clipboard.")
        QMessageBox.information(
            self, "Diagnostic link created",
            "Your private diagnostic link has been copied to the clipboard. It expires after 14 days.\n\n" + url
        )
        kb._klog.info("Private diagnostic upload completed and share URL copied to clipboard")

    def _cloud_upload_failed(self, error):
        self.cloud_upload_btn.setEnabled(True)
        self.cloud_status.setText("Upload failed. Local logging is unaffected; see the local log for details.")
        kb._klog.warning("Private diagnostic upload failed · %s", error)
        QMessageBox.warning(self, "Diagnostic upload failed", str(error))

    def refresh(self):
        self._refresh_cloud_status()
        self._sync_controls()
        # This used to gather everything below synchronously, right here on
        # the UI thread. A live log caught it directly: a page-switch to
        # Settings logged its own refresh taking 3917.6ms, and the UI-lag
        # watchdog caught the exact same stall as a 4310.6ms event-loop gap
        # at the same moment - with every tracked worker lane at 0, since
        # this code never went through the worker-pool system at all. The
        # likely single biggest cost is importlib.util.find_spec("manga_ocr"):
        # a real filesystem search across sys.path for a package whose
        # install (torch included) is hundreds of files antivirus real-time
        # scanning can re-inspect on first touch per process - consistent
        # with the ~60s torch import time seen elsewhere in the same logs.
        # Every one of these checks is read-only and side-effect-free, so
        # the whole block moves to a background task; only the two-line
        # HTML-building/setHtml step stays on the UI thread.
        self.main.submit_task(
            f"settings-diagnostics-{time.time_ns()}",
            self._gather_diagnostics,
            self._diagnostics_ready,
            self._diagnostics_failed,
            lane="storage",
        )

    def _gather_diagnostics(self):
        import importlib.util
        draw_ready = bool(kb.handwriting_model_ready() or kb.kanjivg_available())
        ocr_installed = bool(importlib.util.find_spec("manga_ocr"))
        ocr_runtime = kb.ocr_runtime_summary()
        bridge_running = bool(self.main.service.running)
        return [
            ("KanjiLens", f"Fusion {APP_VERSION}", "info"),
            ("Python", platform.python_version(), "info"),
            ("PySide6", self._module_ver("PySide6"), "info"),
            ("Flask", self._module_ver("flask"), "info"),
            ("Manga OCR", "Installed" if ocr_installed else "Not installed", "ok" if ocr_installed else "warn"),
            ("OCR runs on", ocr_runtime, "warn" if ocr_runtime.startswith(("PyTorch not", "CPU")) else "ok"),
            ("Dictionary", ("Jitendex + Jisho + Wiktionary English-gloss supplement" if (BASE_DIR / "wiktionary_ja.db").exists() else "Jitendex + Jisho; Wiktionary supplement installs in the background"), "ok"),
            ("Example sentences", "Local Tatoeba dataset detected" if (BASE_DIR / "tatoeba.db").exists() else "Not installed (optional)", "info"),
            ("Draw pad", "KanjiVG stroke matcher (stroke-order tolerant) + KanjiDNN neural classifier" if draw_ready else "Needs kanjivg.db (stroke matcher); the neural model downloads on first Draw use", "ok" if draw_ready else "warn"),
            ("Online diagnostics", "Private Cloudflare storage connected · manual upload only" if diagnostics.cloud_configured() else "Not configured · local logging only", "info"),
            ("User database", str(BASE_DIR / "kanjilens_fusion.db"), "info"),
            ("Log file", str(LOG_PATH), "info"),
            ("PotPlayer bridge", "Running" if bridge_running else (self.main.service.last_error or "Checking / stopped"), "ok" if bridge_running else "info"),
            ("Worker lanes", f"storage {self.main.storage_pool.maxThreadCount()} · interactive {self.main.pool.maxThreadCount()} · model 1 · OCR 1", "info"),
        ]

    def _diagnostics_ready(self, checks):
        checks = [tuple(item) + ("info",) if len(item) == 2 else tuple(item) for item in checks]
        self._diag_checks = checks
        while self.diag_grid.count():
            item = self.diag_grid.takeAt(0)
            widget = item.widget()
            if widget is not None:
                widget.deleteLater()
        level_color = {"ok": C["green"], "warn": C["gold"], "bad": C["red"], "info": C["fg"]}
        for row, (key, value, level) in enumerate(checks):
            key_label = QLabel(str(key))
            key_label.setObjectName("diagKey")
            key_label.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
            value_label = QLabel(str(value))
            value_label.setObjectName("diagValue")
            value_label.setWordWrap(True)
            value_label.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
            value_label.setStyleSheet(f"color: {level_color.get(level, C['fg'])};")
            self.diag_grid.addWidget(key_label, row, 0, Qt.AlignmentFlag.AlignTop)
            self.diag_grid.addWidget(value_label, row, 1)
        by_key = {k: (v, lv) for k, v, lv in checks}
        self.ocr_runtime_label.setText("OCR is running on: " + by_key.get("OCR runs on", ("not loaded yet", ""))[0])
        draw_text = by_key.get("Draw pad", ("", ""))[0]
        self.draw_status.setText("Status: " + draw_text if draw_text else "")

    def _diagnostics_failed(self, error):
        kb.log_exception("Settings diagnostics refresh failed")
        while self.diag_grid.count():
            item = self.diag_grid.takeAt(0)
            widget = item.widget()
            if widget is not None:
                widget.deleteLater()
        failed = QLabel("Could not load diagnostics; see kanjilens_fusion.log.")
        failed.setObjectName("subtleLabel")
        self.diag_grid.addWidget(failed, 0, 0, 1, 2)

    @staticmethod
    def _module_ver(name):
        try:
            mod = __import__(name)
            return str(getattr(mod, "__version__", "Available"))
        except Exception:
            return "Not available"

    @staticmethod
    def _escape(s):
        return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    def save_online_dictionary(self):
        try:
            kb.set_online_dictionary(self.online_dictionary.isChecked())
            self.main.set_status("Online dictionary preference saved")
            self._flash_saved()
        except Exception:
            kb.log_exception("Saving online dictionary preference failed")
            QMessageBox.warning(self, "Save failed", "See kanjilens_fusion.log.")

    def save_model(self):
        model = self.model_input.text().strip()
        try:
            kb.ollama_set_model(model or None)
            self.main._auto_sentence_paused = False
            self.main._auto_sentence_consecutive_failures = 0
            self.main.submit_task(
                f"ollama-requeue-failed-{time.time_ns()}", kb.db_requeue_failed_example_jobs,
                lambda count: (self.main.kick_auto_sentence_queue(delay_ms=250),
                               self.main.set_status(f"Ollama model saved · {count} failed sentence job(s) queued for retry")),
                lambda error: self.main.set_status("Ollama model saved, but failed jobs could not be requeued; see the log."),
                lane="storage",
            )
            self.main.set_status("Ollama model setting saved; checking installed model and retrying failed examples")
            self._flash_saved("Model saved")
        except Exception:
            kb.log_exception("Saving Ollama model setting failed")
            QMessageBox.warning(self, "Save failed", "See kanjilens_fusion.log.")

    def save_auto_examples(self):
        try:
            kb.set_auto_example_generation(self.auto_examples.isChecked())
            if self.auto_examples.isChecked():
                self.main._auto_sentence_paused = False
                self.main._auto_sentence_consecutive_failures = 0
                self.main.kick_auto_sentence_queue(delay_ms=250)
                self.main.set_status("Automatic sentence generation enabled")
            else:
                self.main.set_status("Automatic sentence generation disabled; existing sentences are preserved")
            self._flash_saved()
        except Exception:
            kb.log_exception("Saving automatic sentence generation preference failed")
            QMessageBox.warning(self, "Save failed", "See kanjilens_fusion.log.")

    def save_hotkey(self, action, combo):
        other_action = "search" if action == "capture" else "capture"
        this_btn = self.hotkey_capture_btn if action == "capture" else self.hotkey_search_btn
        name = HOTKEY_ACTION_NAMES.get(action, action)
        other_name = HOTKEY_ACTION_NAMES.get(other_action, other_action)
        try:
            parse_hotkey_combo(combo)  # raises ValueError on anything this app can't register
        except ValueError as exc:
            this_btn.set_combo_text(kb.get_hotkey(action, HOTKEY_DEFAULTS[action]))
            self.hotkey_status.setText(f"Not saved: {exc}")
            return
        other_combo = kb.get_hotkey(other_action, HOTKEY_DEFAULTS[other_action])
        if normalize_hotkey_combo(combo) == normalize_hotkey_combo(other_combo):
            this_btn.set_combo_text(kb.get_hotkey(action, HOTKEY_DEFAULTS[action]))
            self.hotkey_status.setText(
                f"Not saved: {describe_hotkey_combo(combo)} is already used for {other_name}. Pick a different key.")
            return
        try:
            kb.set_hotkey(action, combo)
            self.main.reload_hotkeys()
            self.hotkey_status.setText(f"Saved - {name} is now {describe_hotkey_combo(combo)}.")
            self._flash_saved("Hotkey saved")
        except Exception:
            kb.log_exception(f"Saving {action} hotkey failed")
            this_btn.set_combo_text(kb.get_hotkey(action, HOTKEY_DEFAULTS[action]))
            self.hotkey_status.setText(f"Could not save the {name} hotkey; see kanjilens_fusion.log.")

    def reset_hotkeys(self):
        try:
            kb.set_hotkey("capture", HOTKEY_DEFAULTS["capture"])
            kb.set_hotkey("search", HOTKEY_DEFAULTS["search"])
            self.hotkey_capture_btn.set_combo_text(HOTKEY_DEFAULTS["capture"])
            self.hotkey_search_btn.set_combo_text(HOTKEY_DEFAULTS["search"])
            self.main.reload_hotkeys()
            self.hotkey_status.setText("Hotkeys reset to defaults.")
        except Exception:
            kb.log_exception("Resetting hotkeys to defaults failed")
            self.hotkey_status.setText("Could not reset hotkeys; see kanjilens_fusion.log.")

    def open_log(self):
        try:
            if not LOG_PATH.exists():
                LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
                LOG_PATH.touch()
            QDesktopServices.openUrl(QUrl.fromLocalFile(str(LOG_PATH)))
        except Exception:
            kb.log_exception("Could not open log file")
            QMessageBox.warning(self, "Log unavailable", f"Log file path:\n{LOG_PATH}")

    def open_folder(self):
        QDesktopServices.openUrl(QUrl.fromLocalFile(str(BASE_DIR)))


def _is_ollama_connection_error(error):
    """True when a sentence-generation failure means Ollama itself is unreachable
    (connection refused/timed out, DNS failure, etc.) rather than one word
    producing a bad reply. ollama_query() funnels transport-level exceptions
    through a message that always starts with 'Ollama error:'; the rest are
    common requests/urllib3 phrasings kept as a fallback in case a future
    change raises the underlying exception directly instead."""
    text = str(error or "")
    markers = ("Ollama error:", "ConnectionError", "Connection refused", "Connection aborted",
               "Max retries exceeded", "Failed to establish a new connection",
               "Name or service not known", "timed out")
    return any(marker in text for marker in markers)


def _is_empty_ollama_response(error):
    """True when Ollama answered but produced nothing usable - a reply worth
    one quick retry, as opposed to malformed JSON or an unreachable server."""
    text = str(error or "").casefold()
    return "ollama" in text and "empty" in text


class MainWindow(QMainWindow):
    SIDEBAR_FULL_W = 232
    SIDEBAR_RAIL_W = 68

    def __init__(self):
        super().__init__()
        # 1.5.3 made text larger; lift an old "Compact/Standard" dictionary size to "Large" once.
        if not kb.get_setting("text_size_raised_1_5_3", False):
            try:
                if float(kb.get_setting("dictionary_text_scale", 100)) < 115:
                    kb.set_setting("dictionary_text_scale", 115)
            except (TypeError, ValueError):
                kb.set_setting("dictionary_text_scale", 115)
            kb.set_setting("text_size_raised_1_5_3", True)
        self.setWindowTitle(f"{APP_NAME} {APP_VERSION}")
        self.setWindowIcon(make_icon())
        # Avoid querying QScreen during construction. Windows display getters
        # occasionally blocked the GUI thread on this machine; use the lightweight
        # system metrics only for the initial main-window size. Per-monitor capture
        # geometry is separately snapshotted once by OCRPage.
        try:
            screen_width = int(ctypes.windll.user32.GetSystemMetrics(0))
            screen_height = int(ctypes.windll.user32.GetSystemMetrics(1))
            if screen_width < 800 or screen_height < 600:
                raise RuntimeError("Windows returned invalid screen metrics")
        except Exception:
            screen_width, screen_height = 1440, 900
        target_width = max(860, min(1320, screen_width - 36))
        target_height = max(600, min(850, screen_height - 72))
        self.resize(target_width, target_height)
        self.setMinimumSize(min(1020, target_width), min(680, target_height))
        self.current_entry = None
        self._task_callbacks = {}
        self._workers = {}
        self._capture_threads = {}
        self._database_is_ready = False
        self._runtime_foreground = False
        self.draw_pad = None
        self._draw_pad_placed = False
        self._draw_note_state = {"strokes": "idle", "neural": "idle"}
        self._list_target_combos = []
        self._list_cache = []
        self._list_cache_ready = False
        self._list_cache_refreshing = False
        self._list_cache_preferred_id = None
        self._auto_sentence_busy = False
        self._auto_sentence_paused = False
        self._auto_sentence_force_queue = False
        self._auto_sentence_started_at = 0.0
        # Only repeated, consecutive failures pause the whole queue. One odd
        # response (malformed JSON, a headword Ollama echoed back slightly
        # differently, a transient empty reply) must not stall every other
        # word still waiting for a sentence.
        self._auto_sentence_consecutive_failures = 0
        self._auto_sentence_timer = QTimer(self)
        self._auto_sentence_timer.setSingleShot(True)
        self._auto_sentence_timer.timeout.connect(self._start_next_auto_sentence)
        self._auto_sentence_poll_timer = QTimer(self)
        self._auto_sentence_poll_timer.setInterval(15000)
        self._auto_sentence_poll_timer.timeout.connect(self._poll_auto_sentence_queue)

        # A single scheduler now owns every worker pool. SQLite is serialized
        # through one lane; quick lookups, LLM calls and OCR cannot consume it.
        self.task_hub = TaskHub(self, kb._klog)
        self.task_hub.succeeded.connect(self._task_succeeded)
        self.task_hub.failed.connect(self._task_failed)
        self.pool = self.task_hub.interactive_pool
        self.storage_pool = self.task_hub.storage_pool
        self.heavy_pool = self.task_hub.model_pool
        self.ocr_pool = self.task_hub.ocr_pool
        self.service = PotPlayerService()
        self.history_page = None
        self.ocr_page = None

        central = QWidget()
        central.setObjectName("appRoot")
        layout = QHBoxLayout(central)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(0)
        self.setCentralWidget(central)

        self.sidebar = QWidget()
        self.sidebar.setObjectName("sidebar")
        self.sidebar.setFixedWidth(self.SIDEBAR_FULL_W)
        side = QVBoxLayout(self.sidebar)
        self._sidebar_layout = side
        side.setContentsMargins(15, 20, 15, 16)
        side.setSpacing(7)
        brand = QHBoxLayout()
        mark = QLabel("漢")
        mark.setObjectName("brandMark")
        mark.setFixedSize(44, 44)
        mark.setAlignment(Qt.AlignmentFlag.AlignCenter)
        titlebox = QVBoxLayout()
        name = QLabel("KanjiLens Fusion")
        name.setObjectName("brandName")
        version = QLabel(f"FUSION · {APP_VERSION}")
        version.setObjectName("brandVersion")
        titlebox.addWidget(name)
        titlebox.addWidget(version)
        self._brand_text = QWidget()
        self._brand_text.setLayout(titlebox)
        self._brand_text.setStyleSheet("background: transparent;")
        titlebox.setContentsMargins(0, 0, 0, 0)
        brand.addWidget(mark)
        brand.addWidget(self._brand_text, 1)
        side.addLayout(brand)
        side.addSpacing(18)
        navrow = QHBoxLayout()
        navrow.setContentsMargins(0, 0, 0, 3)
        self._nav_label = QLabel("WORKSPACE")
        self._nav_label.setObjectName("eyebrow")
        self._nav_label.setContentsMargins(9, 0, 0, 0)
        self.sidebar_toggle = QToolButton()
        self.sidebar_toggle.setObjectName("sidebarToggle")
        self.sidebar_toggle.setCursor(Qt.CursorShape.PointingHandCursor)
        self.sidebar_toggle.setFixedSize(32, 28)
        self.sidebar_toggle.clicked.connect(lambda _checked=False: self.toggle_sidebar())
        navrow.addWidget(self._nav_label, 1)
        navrow.addWidget(self.sidebar_toggle)
        side.addLayout(navrow)

        self.nav_buttons = {}
        self._nav_meta = {}
        navdata = [
            ("dict", "⌕", "Dictionary"), ("lists", "▤", "Word Lists"),
            ("study", "▣", "Study Deck"), ("ai", "✦", "AI & Anki"),
            ("history", "◷", "OCR History"), ("pot", "↗", "PotPlayer Bridge"),
            ("draw", "✎", "Draw pad"),
            ("settings", "⚙", "Settings & Logs"),
        ]
        for key, glyph, label in navdata:
            btn = QToolButton()
            btn.setObjectName("navButton")
            # "&" would otherwise be read as a keyboard-mnemonic marker ("AI _Anki").
            btn.setText(f"{glyph}    {label}".replace("&", "&&"))
            btn.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonTextOnly)
            btn.setCheckable(True)
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
            btn.setMinimumHeight(43)
            btn.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
            btn.clicked.connect(lambda checked=False, k=key: self.switch_page(k))
            self.nav_buttons[key] = btn
            self._nav_meta[key] = (glyph, label)
            side.addWidget(btn)
        side.addStretch(1)
        layout.addWidget(self.sidebar)

        mainframe = QWidget()
        mainframe.setObjectName("mainFrame")
        ml = QVBoxLayout(mainframe)
        ml.setContentsMargins(0, 0, 0, 0)
        ml.setSpacing(0)
        topbar = QWidget()
        topbar.setObjectName("topbar")
        top = QHBoxLayout(topbar)
        top.setContentsMargins(26, 13, 24, 13)
        top.setSpacing(10)
        self.top_title = QLabel("Dictionary")
        self.top_title.setObjectName("topTitle")
        self.top_subtitle = QLabel("Japanese lookup workspace")
        self.top_subtitle.setObjectName("subtleLabel")
        top.addWidget(self.top_title)
        top.addWidget(self.top_subtitle)
        top.addStretch(1)
        self.ocr_status_badge = QLabel("○ OCR: STARTING")
        self.ocr_status_badge.setObjectName("ocrStatusBadge")
        self.ocr_status_badge.setProperty("state", "idle")
        top.addWidget(self.ocr_status_badge)
        self.capture_ocr_btn = make_button("⌗ Capture OCR", True)
        self.capture_ocr_btn.setToolTip("Capture Japanese text from any monitor · Print Screen")
        self.dictionary_btn = make_button("⌕ Dictionary")
        self.dictionary_btn.setToolTip("Open the dictionary search, ready to type · Ctrl+Shift+X")
        top.addWidget(self.capture_ocr_btn)
        top.addWidget(self.dictionary_btn)
        ml.addWidget(topbar)
        self.stack = QStackedWidget()
        self.stack.setObjectName("pageStack")
        ml.addWidget(self.stack, 1)
        self.status_label = QLabel("Starting KanjiLens…")
        self.status_label.setObjectName("statusBarLabel")
        self.status_label.setContentsMargins(25, 6, 20, 7)
        ml.addWidget(self.status_label)
        layout.addWidget(mainframe, 1)

        self.dict_page = DictionaryPage(self)
        self.lists_page = WordListsPage(self)
        self.study_page = StudyDeckPage(self)
        self.ai_page = AIToolsPage(self)
        self.ocr_page = OCRPage(self)
        self.history_page = OCRHistoryPage(self)
        self.pot_page = PotPlayerPage(self)
        self.settings_page = SettingsPage(self)
        self.pages = {
            "dict": self.dict_page, "lists": self.lists_page, "study": self.study_page,
            "ai": self.ai_page, "history": self.history_page, "pot": self.pot_page,
            "settings": self.settings_page,
        }
        for page in self.pages.values():
            self.stack.addWidget(page)
            # The top bar already names the page; a second big heading only costs vertical space.
            for box in page.findChildren(QWidget, "pageHeadingBox"):
                box.hide()
        self._sidebar_collapsed = False
        self.set_sidebar_collapsed(bool(kb.get_setting("sidebar_collapsed", False)), save=False)
        self._sidebar_shortcut = QShortcut(QKeySequence("Ctrl+B"), self)
        self._sidebar_shortcut.activated.connect(self.toggle_sidebar)
        # OCRPage is now a hidden controller only: capture is available through
        # the global shortcut and top-bar button, never as a workspace tab.
        self.ocr_page.hide()
        self.capture_ocr_btn.clicked.connect(self.ocr_page.begin_capture)
        self.dictionary_btn.clicked.connect(lambda _checked=False: self.open_dictionary_search("button"))
        self.refresh_all_target_combos()
        self._draw_pad_shortcut = QShortcut(QKeySequence("Ctrl+Shift+D"), self)
        self._draw_pad_shortcut.activated.connect(lambda: self.toggle_draw_pad())
        self.switch_page("dict")

        self._setup_tray()
        self._about_to_quit = False
        self._setup_hotkeys()
        self.refresh_hotkey_labels()
        kb.register_watchdog(lambda cb: QTimer.singleShot(2000, cb), active=False)
        kb._klog.info("KanjiLens Fusion UI initialized, Python=%s, Qt=%s, base=%s",
                      platform.python_version(), QApplication.instance().applicationVersion(), BASE_DIR)
        kb._klog.info("Runtime lanes: capture=separate Windows process; storage=1 interactive=2 model=1 OCR=1; global hotkeys, Win32 selector and DXGI/MSS capture are outside the Qt process; Manga OCR model background-warms after UI show; settings writes=coalesced")
        kb._klog.info("Optional datasets: kanjidic=%s, tatoeba=%s, wiktionary_fallback=%s; online_dictionary=%s; OCR screenshots auto-save disabled",
                      (BASE_DIR / "kanjidic.db").exists(), (BASE_DIR / "tatoeba.db").exists(),
                      kb.wiktionary_available(), kb._CURRENT_SETTINGS.get("online_dictionary", True))
        self.set_status("Opening workspace · preparing the local database in the background")
        QApplication.instance().aboutToQuit.connect(self.cleanup)
        # Database initialization is the first job in the dedicated storage lane.
        # The main window is shown immediately; all later database jobs queue behind it.
        self.submit_task("database-init", kb.init_db, self._database_ready, self._database_failed, lane="storage")

    def _refresh_runtime_visibility(self):
        active = self.isVisible() and not self.isMinimized()
        changed = active != self._runtime_foreground
        self._runtime_foreground = active
        if changed:
            kb.set_watchdog_active(active)
        if active:
            if self._database_is_ready and not self._auto_sentence_poll_timer.isActive():
                self._auto_sentence_poll_timer.start()
                self.kick_auto_sentence_queue(delay_ms=5000)
            if changed:
                kb._klog.info("Application foreground runtime resumed; storage/lookup/OCR lanes remain available")
        else:
            self._auto_sentence_poll_timer.stop()
            self._auto_sentence_timer.stop()
            if changed:
                kb._klog.info("Application minimized/hidden; watchdog and new background sentence jobs paused")

    def showEvent(self, event):
        super().showEvent(event)
        QTimer.singleShot(0, self._refresh_runtime_visibility)

    def hideEvent(self, event):
        super().hideEvent(event)
        QTimer.singleShot(0, self._refresh_runtime_visibility)

    def changeEvent(self, event):
        super().changeEvent(event)
        if event.type() == QEvent.Type.WindowStateChange:
            QTimer.singleShot(0, self._refresh_runtime_visibility)

    def set_ocr_status(self, state, detail=""):
        labels = {
            "idle": "○ OCR: STARTING",
            "starting": "● OCR: STARTING",
            "loading": "◌ OCR: LOADING",
            "ready": "● OCR: READY",
            "failed": "● OCR: FAILED",
            "scanning": "◌ OCR: SCANNING",
        }
        badge = getattr(self, "ocr_status_badge", None)
        if badge is None:
            return
        state = state if state in labels else "loading"
        badge.setText(labels[state])
        badge.setProperty("state", state)
        badge.setToolTip(detail or labels[state].replace("● ", "").replace("◌ ", ""))
        badge.style().unpolish(badge)
        badge.style().polish(badge)
        badge.update()

    def _startup_service(self):
        ok = self.service.start()
        if not ok:
            kb._klog.error("PotPlayer service did not start: %s", self.service.last_error)

    def submit_task(self, task_id, fn, on_success=None, on_error=None, lane=None):
        """Submit work to the application's bounded runtime lanes.

        Every callback is delivered on the Qt thread by TaskHub. Tasks are
        identified by stable prefixes so storage, OCR and model workloads never
        occupy the short-interaction pool.
        """
        if task_id in self._task_callbacks:
            task_id = f"{task_id}-{time.time_ns()}"
        selected_lane = str(lane or TaskHub.lane_for(task_id))
        self._task_callbacks[task_id] = (on_success, on_error)
        self._workers[task_id] = selected_lane
        priority = 2 if task_id.startswith("dictionary-search-") else 0
        try:
            self.task_hub.submit(task_id, fn, lane=selected_lane, priority=priority)
        except Exception:
            self._workers.pop(task_id, None)
            self._task_callbacks.pop(task_id, None)
            self._task_failed(task_id, traceback.format_exc())
        return task_id

    def _database_ready(self, _result=None):
        self._database_is_ready = True
        kb._klog.info("User database initialized on the storage worker")
        # Janome's dictionary takes about a second to load: do it once, in the background, after
        # start-up has settled, so the first clickable sentence already splits into words.
        QTimer.singleShot(4000, lambda: threading.Thread(target=kb.warm_tokenizer, name="tokenizer-warmup", daemon=True).start())
        self._startup_service()
        self.refresh_list_cache()
        # Validate the saved model before the optional sentence queue begins.
        # 1.2.1 logs showed a stale Qt combo placeholder ('Number:1') reaching
        # Ollama. Resolve it from /api/tags during startup, never on the UI thread.
        self.submit_task(
            f"ollama-model-list-startup-{time.time_ns()}", kb.ollama_get_models,
            self._startup_ollama_models_ready,
            lambda error: kb._klog.info("Startup Ollama model discovery unavailable: %s", error),
            lane="model",
        )
        # A short quiet-start interval keeps OCR and the first user interactions
        # ahead of optional LLM backfill after launching the desktop.
        if str(kb._CURRENT_SETTINGS.get("ollama_model") or "").strip():
            QTimer.singleShot(30000, lambda: self.kick_auto_sentence_queue(delay_ms=0))
        if self.stack.currentWidget() is self.lists_page:
            self.lists_page.refresh_if_needed()
        elif self.stack.currentWidget() is self.study_page:
            self.study_page.refresh_deck()
        self.set_status("Ready · database online · native frozen-frame selector is warming; OCR initializes in the background")
        self._refresh_runtime_visibility()

    def _startup_ollama_models_ready(self, models):
        valid = [str(model).strip() for model in (models or []) if str(model).strip()]
        if not valid:
            kb._klog.info("Startup Ollama check found no installed models; AI sentence jobs remain pending")
            return
        current = str(kb._CURRENT_SETTINGS.get("ollama_model") or "").strip()
        resolved = None
        if current in valid:
            resolved = current
        elif current and not kb.ollama_model_is_placeholder(current):
            base = current.split(":", 1)[0].casefold()
            matches = [name for name in valid if name.split(":", 1)[0].casefold() == base]
            if len(matches) == 1:
                resolved = matches[0]
        if not resolved:
            resolved = valid[0]
            kb._klog.warning("Startup corrected saved Ollama model setting · previous=%r selected=%r",
                             current or "(none)", resolved)
            kb.ollama_set_model(resolved)
        else:
            kb.ollama_set_model(resolved)
        self._startup_ollama_model = resolved
        try:
            self.settings_page.model_input.setText(resolved)
        except Exception:
            pass
        kb._klog.info("Startup Ollama model ready · selected=%s installed=%d", resolved, len(valid))
        # A prior failed row should retry automatically once a real model is known.
        self.submit_task(
            f"ollama-requeue-startup-{time.time_ns()}", kb.db_requeue_failed_example_jobs,
            self._startup_ollama_jobs_requeued,
            lambda error: kb._klog.warning("Could not requeue failed AI examples at startup: %s", error),
            lane="storage",
        )

    def _startup_ollama_jobs_requeued(self, count):
        kb._klog.info("Startup Ollama validation complete · failed_jobs_requeued=%d", int(count or 0))
        if count:
            self.set_status(f"Ollama ready · {count} previously failed example job(s) queued for retry")
        self.kick_auto_sentence_queue(delay_ms=30000)

    def _database_failed(self, error):
        self._database_is_ready = False
        kb._klog.error("User database initialization failed:\n%s", error)
        self.set_status("Database initialization failed · see kanjilens_fusion.log")


    def _ocr_has_priority(self):
        """Do not let automatic Ollama work overlap any active OCR interaction."""
        ocr = getattr(self, "ocr_page", None)
        if ocr is None:
            return False
        for attr in ("_capture_active", "_capture_preparing", "_busy",
                     "_inference_running", "_rescan_busy", "_model_warmup_started"):
            if bool(getattr(ocr, attr, False)):
                return True
        # Result tabs can be switched while another tab runs an edited-image
        # rescan. Check every open page rather than only the currently selected
        # compatibility alias, so optional Ollama work never overlaps OCR.
        for dialog in list(getattr(ocr, "_ocr_sessions", {}).values()):
            if bool(getattr(dialog, "_rescan_busy", False)):
                return True
        dialog = getattr(ocr, "_result_dialog", None)
        try:
            if dialog is not None and dialog.isVisible():
                return True
        except RuntimeError:
            pass
        return False

    def kick_auto_sentence_queue(self, delay_ms=900, force=False):
        """Schedule one low-priority Ollama sentence job when OCR is idle."""
        if force:
            self._auto_sentence_force_queue = True
            self._auto_sentence_paused = False
            self._auto_sentence_consecutive_failures = 0
        if not (bool(kb._CURRENT_SETTINGS.get("auto_generate_word_examples", True)) or
                self._auto_sentence_force_queue):
            return
        if not str(kb._CURRENT_SETTINGS.get("ollama_model") or "").strip():
            # Keep pending jobs durable. Do not repeatedly invoke Ollama's model
            # discovery/connection timeout when the user has not configured it.
            return
        if self._auto_sentence_paused or self._auto_sentence_busy:
            return
        if not self._auto_sentence_timer.isActive():
            self._auto_sentence_timer.start(max(0, int(delay_ms)))

    def _poll_auto_sentence_queue(self):
        # Keep local kanji drawing responsive: do not start new Ollama work while
        # the Draw pad is open.
        if self._draw_pad_active():
            return
        if (not self._database_is_ready or not self._runtime_foreground or
                self._auto_sentence_busy or self._auto_sentence_paused or
                not bool(kb._CURRENT_SETTINGS.get("auto_generate_word_examples", True)) or
                not str(kb._CURRENT_SETTINGS.get("ollama_model") or "").strip()):
            return
        if self._ocr_has_priority():
            return
        task_id = f"auto-sentence-poll-{int(time.monotonic() // 5)}"
        if task_id in self._task_callbacks:
            return
        self.submit_task(task_id, kb.db_has_pending_example_jobs,
                         lambda pending: self.kick_auto_sentence_queue(250) if pending else None,
                         lambda _error: None)

    def _start_next_auto_sentence(self):
        if not self._database_is_ready or not self._runtime_foreground:
            return
        if self._draw_pad_active():
            return
        if self._auto_sentence_busy or self._auto_sentence_paused:
            return
        if not (bool(kb._CURRENT_SETTINGS.get("auto_generate_word_examples", True)) or
                self._auto_sentence_force_queue):
            return
        if self._ocr_has_priority():
            self._auto_sentence_timer.start(1800)
            return

        # Phase 1: claim one row through the serialized database lane. The model
        # lane must never perform SQLite reads or writes.
        self._auto_sentence_busy = True
        self._auto_sentence_started_at = time.perf_counter()
        self.submit_task(
            f"auto-sentence-claim-{time.time_ns()}",
            kb.db_claim_next_example_job,
            self._auto_sentence_claimed,
            self._auto_sentence_claim_failed,
            lane="storage",
        )

    def _auto_sentence_claimed(self, word):
        if not word:
            self._auto_sentence_busy = False
            self._auto_sentence_force_queue = False
            kb._klog.debug("Automatic sentence queue is empty")
            return
        claimed = {
            "word_id": int(word["id"]),
            "japanese": str(word.get("japanese") or ""),
        }
        kb._klog.info("Automatic sentence claimed: word_id=%d headword=%r model=%r",
                      claimed["word_id"], claimed["japanese"],
                      kb._CURRENT_SETTINGS.get("ollama_model") or "(not selected)")

        # Phase 2: only the local model request runs in the model lane.
        def generate():
            # A single-word request has no ambiguity about which saved word
            # the reply belongs to, so ollama_generate_examples now accepts
            # whatever one item comes back instead of discarding it over a
            # headword string that doesn't match character-for-character.
            # The one failure mode worth a single inline retry is a genuinely
            # empty reply (the model answered but said nothing usable) -
            # that is often transient. A dead/unreachable Ollama is not
            # retried here; it bubbles up so the queue can pause immediately
            # instead of hammering a server that is not responding.
            for attempt in range(2):
                try:
                    generated = kb.ollama_generate_examples([word], examples_per_word=1)
                    examples = generated.get(claimed["japanese"], [])
                    if not examples:
                        raise RuntimeError("Ollama returned no usable sentence for " + claimed["japanese"])
                    example = examples[0]
                    if not str(example.get("japanese") or "").strip():
                        raise RuntimeError("Ollama returned an empty Japanese example sentence.")
                    return example
                except Exception as exc:
                    if (attempt == 0 and _is_empty_ollama_response(exc)
                            and not _is_ollama_connection_error(exc)):
                        kb._klog.info("Automatic sentence generation got an empty reply for %r; retrying once",
                                      claimed["japanese"])
                        continue
                    raise

        self.submit_task(
            f"auto-sentence-generate-{claimed['word_id']}-{time.time_ns()}",
            generate,
            lambda example, state=claimed: self._auto_sentence_generated(example, state),
            lambda error, state=claimed: self._auto_sentence_record_failure(error, state),
            lane="model",
        )

    def _auto_sentence_generated(self, example, claimed):
        # Phase 3: commit the generated sentence and queue state on the storage
        # lane, never from the model worker or Qt event thread.
        def save():
            word_id = int(claimed["word_id"])
            kb.db_add_word_example(
                word_id, example.get("japanese", ""),
                example.get("reading", ""), example.get("english", ""), "Ollama",
            )
            kb.db_set_example_job_status(word_id, "ready", "")
            saved_examples = kb.db_get_word_examples(word_id)
            saved = next((item for item in saved_examples
                          if item.get("japanese") == example.get("japanese")), example)
            elapsed = time.perf_counter() - self._auto_sentence_started_at
            kb._klog.info("Automatic sentence saved: word_id=%d headword=%r elapsed=%.2fs model=%r",
                          word_id, claimed["japanese"], elapsed,
                          kb._CURRENT_SETTINGS.get("ollama_model") or "(not selected)")
            return {"word_id": word_id, "example": saved}

        self.submit_task(
            f"auto-sentence-save-{claimed['word_id']}-{time.time_ns()}",
            save,
            lambda result, state=claimed: self._auto_sentence_finished(result, state),
            lambda error, state=claimed: self._auto_sentence_record_failure(error, state),
            lane="storage",
        )

    def _auto_sentence_claim_failed(self, error):
        self._auto_sentence_busy = False
        self._auto_sentence_paused = True
        self._auto_sentence_force_queue = False
        kb._klog.error("Could not claim automatic sentence job:\n%s", error)
        self.set_status("Automatic sentence queue paused · database error; see kanjilens_fusion.log")

    def _auto_sentence_record_failure(self, error, claimed):
        # A failed request must leave a durable 'failed' state. This write is a
        # separate storage task so it cannot hold the model lane or the GUI.
        word_id = int(claimed.get("word_id") or 0)
        if not word_id:
            self._auto_sentence_failed(error, claimed)
            return
        detail = str(error or "Ollama sentence generation failed")[-1000:]
        self.submit_task(
            f"auto-sentence-failed-{word_id}-{time.time_ns()}",
            lambda wid=word_id, message=detail: kb.db_set_example_job_status(wid, "failed", message),
            lambda _saved, state=claimed, message=error: self._auto_sentence_failed(message, state),
            lambda save_error, state=claimed, message=error: self._auto_sentence_failed(
                f"{message}\nAdditionally failed to persist job status: {save_error}", state),
            lane="storage",
        )

    def _auto_sentence_finished(self, result, claimed):
        self._auto_sentence_busy = False
        if result:
            self._auto_sentence_consecutive_failures = 0
            word_id = int(result["word_id"])
            self.lists_page.update_sentence_cell(word_id, example=result.get("example"))
            self.set_status(f"AI example sentence ready for {claimed.get('japanese') or 'saved word'}")
            if self.stack.currentWidget() is self.study_page:
                self.study_page.refresh_deck()
            # Drip-feed one item at a time, giving capture and user input time
            # to take priority between model requests.
            self.kick_auto_sentence_queue(delay_ms=1200)
        else:
            self._auto_sentence_force_queue = False
            kb._klog.debug("Automatic sentence queue is empty")

    def _auto_sentence_failed(self, error, claimed):
        self._auto_sentence_busy = False
        word_id = claimed.get("word_id")
        if word_id:
            word_id = int(word_id)
            error_lines = [line.strip() for line in str(error).splitlines() if line.strip()]
            short_error = error_lines[-1] if error_lines else "Ollama sentence generation failed."
            self.lists_page.update_sentence_cell(word_id, status="failed", error=short_error)

        # This one word is marked "failed" and stays available for manual
        # retry regardless of what happens below. The question is only
        # whether the REST of the queue should keep going.
        if _is_ollama_connection_error(error):
            # Ollama itself looks unreachable (connection refused/timed out,
            # or a similar transport failure) rather than one word producing
            # a bad reply. Retrying word-by-word against a dead server just
            # wastes time and fills the log, so stop immediately.
            self._auto_sentence_paused = True
            self._auto_sentence_force_queue = False
            self._auto_sentence_consecutive_failures = 0
            kb._klog.error("Automatic sentence generation paused · Ollama appears unreachable (word_id=%s headword=%r):\n%s",
                           word_id, claimed.get("japanese"), error)
            self.set_status("Automatic sentence generation paused · Ollama is unreachable; check it's running, then retry")
            return

        self._auto_sentence_consecutive_failures += 1
        kb._klog.error("Automatic sentence generation failed for word_id=%s headword=%r (consecutive failure %d/3):\n%s",
                       word_id, claimed.get("japanese"), self._auto_sentence_consecutive_failures, error)
        if self._auto_sentence_consecutive_failures >= 3:
            # Three bad replies in a row looks systemic (wrong model, broken
            # prompt template, etc.), not one oddly-worded word. Pause so the
            # user can look at it instead of burning through the whole list.
            self._auto_sentence_paused = True
            self._auto_sentence_force_queue = False
            self.set_status("Automatic sentence generation paused · 3 sentence requests failed in a row; check Ollama/model settings, then retry")
        else:
            self.set_status(
                f"Skipped a word Ollama couldn't turn into a sentence ({self._auto_sentence_consecutive_failures}/3) · "
                "continuing with the rest of the queue…")
            self.kick_auto_sentence_queue(delay_ms=1500)

    def retry_auto_sentence(self, word_id):
        word_id = int(word_id)
        def retry():
            if kb.db_get_word_examples(word_id):
                return False
            kb.db_set_example_job_status(word_id, "pending", "")
            return True
        self.submit_task(
            f"retry-auto-sentence-{word_id}-{time.time_ns()}", retry,
            lambda queued, wid=word_id: self._retry_auto_sentence_done(wid, queued),
            lambda error: self.set_status("Could not retry sentence generation; see kanjilens_fusion.log"))

    def _retry_auto_sentence_done(self, word_id, queued):
        if not queued:
            QMessageBox.information(self, "Sentence already exists", "This word already has an example sentence. Add another manually or delete the existing one first.")
            return
        self.lists_page.update_sentence_cell(int(word_id), status="pending")
        self.kick_auto_sentence_queue(delay_ms=200, force=True)
        self.set_status("AI sentence queued for retry")

    @Slot(str, object)
    def _task_succeeded(self, task_id, result):
        callbacks = self._task_callbacks.pop(task_id, (None, None))
        self._capture_threads.pop(task_id, None)
        self._workers.pop(task_id, None)
        callback = callbacks[0]
        if callback:
            try:
                callback(result)
            except Exception:
                kb.log_exception(f"UI result callback for {task_id} failed")
                self.set_status("Result display failed; see kanjilens_fusion.log")

    @Slot(str, str)
    def _task_failed(self, task_id, error):
        callbacks = self._task_callbacks.pop(task_id, (None, None))
        self._capture_threads.pop(task_id, None)
        self._workers.pop(task_id, None)
        kb._klog.error("Background task %s failed:\n%s", task_id, error)
        callback = callbacks[1]
        if callback:
            try:
                callback(error)
            except Exception:
                kb.log_exception(f"UI error callback for {task_id} failed")
        self.set_status(f"A background operation failed · see {LOG_PATH.name}")

    def set_status(self, message):
        self.status_label.setText(str(message))

    def _choose_cached_list_id(self, preferred_id=None):
        ids = [int(row["id"]) for row in self._list_cache]
        target = preferred_id if preferred_id in ids else kb.get_last_used_list_id()
        if target not in ids:
            target = next((int(row["id"]) for row in self._list_cache
                           if str(row["name"]).casefold() == "favourites"),
                          ids[0] if ids else None)
        return target

    def default_list_id(self):
        # This must remain an in-memory read: it is called from UI actions.
        return self._choose_cached_list_id(self._list_cache_preferred_id)

    def list_name_for_id(self, list_id):
        try:
            wanted = int(list_id)
        except (TypeError, ValueError):
            return "a word list"
        return next((str(row["name"]) for row in self._list_cache if int(row["id"]) == wanted),
                    "a word list")

    def refresh_list_cache(self, preferred_id=None):
        if preferred_id is not None:
            try:
                self._list_cache_preferred_id = int(preferred_id)
            except (TypeError, ValueError):
                self._list_cache_preferred_id = None
        if self._list_cache_refreshing:
            return
        self._list_cache_refreshing = True
        task_id = f"list-cache-{time.time_ns()}"
        self.submit_task(task_id, kb.db_get_lists,
                         lambda rows, preferred=self._list_cache_preferred_id: self._on_list_cache_ready(rows, preferred),
                         self._list_cache_failed)

    def _on_list_cache_ready(self, rows, preferred_id=None):
        self._list_cache_refreshing = False
        self._list_cache = [dict(row) for row in (rows or [])]
        self._list_cache_ready = True
        if preferred_id is not None:
            self._list_cache_preferred_id = preferred_id
        self.refresh_all_target_combos(preferred_id=preferred_id, rows=self._list_cache)

    def _list_cache_failed(self, error):
        self._list_cache_refreshing = False
        kb._klog.warning("Background word-list cache refresh failed: %s", error)

    def set_list_cache(self, rows, preferred_id=None):
        """Publish rows already loaded by a page worker; never issue synchronous SQL."""
        self._list_cache = [dict(row) for row in (rows or [])]
        self._list_cache_ready = True
        if preferred_id is not None:
            self._list_cache_preferred_id = preferred_id
        self.refresh_all_target_combos(preferred_id=preferred_id, rows=self._list_cache)

    def _list_target_combo_is_live(self, combo):
        if combo is None:
            return False
        try:
            import shiboken6
            if not shiboken6.isValid(combo):
                return False
            # isValid() is the primary guard; a harmless Qt call also catches
            # wrappers whose C++ object was deleted between queued callbacks.
            combo.count()
            return True
        except ImportError:
            try:
                combo.count()
                return True
            except (RuntimeError, ReferenceError):
                return False
        except (RuntimeError, ReferenceError):
            return False

    def _live_list_target_combos(self):
        live = []
        for combo in tuple(self._list_target_combos):
            if self._list_target_combo_is_live(combo):
                live.append(combo)
        self._list_target_combos = live
        return live

    def _forget_list_target_combo(self, combo):
        # QObject.destroyed fires before PySide's wrapper is fully discarded.
        # Remove by identity only; do not call methods on the dying widget.
        self._list_target_combos = [item for item in self._list_target_combos if item is not combo]

    def register_list_target_combo(self, combo):
        if not self._list_target_combo_is_live(combo):
            return
        if all(existing is not combo for existing in self._live_list_target_combos()):
            self._list_target_combos.append(combo)
            combo.currentIndexChanged.connect(lambda _idx, c=combo: self._list_target_changed(c))
            combo.destroyed.connect(lambda *_args, c=combo: self._forget_list_target_combo(c))
        self._fill_target_combo(combo)

    def _fill_target_combo(self, combo, rows=None, preferred_id=None):
        if not self._list_target_combo_is_live(combo):
            self._forget_list_target_combo(combo)
            return
        rows = list(rows if rows is not None else self._list_cache)
        ids = [int(row["id"]) for row in rows]
        target = preferred_id if preferred_id in ids else kb.get_last_used_list_id()
        if target not in ids:
            target = next((int(row["id"]) for row in rows if str(row["name"]).casefold() == "favourites"),
                          ids[0] if ids else None)
        try:
            combo.blockSignals(True)
            combo.clear()
            for row in rows:
                combo.addItem(str(row["name"]), int(row["id"]))
            index = combo.findData(target) if target is not None else -1
            combo.setCurrentIndex(index if index >= 0 else (0 if combo.count() else -1))
            combo.setEnabled(combo.count() > 0)
        except (RuntimeError, ReferenceError):
            self._forget_list_target_combo(combo)
            return
        finally:
            try:
                if self._list_target_combo_is_live(combo):
                    combo.blockSignals(False)
            except (RuntimeError, ReferenceError):
                self._forget_list_target_combo(combo)
        if target is not None and kb.get_last_used_list_id() != target:
            kb.set_last_used_list_id(target)

    def refresh_all_target_combos(self, preferred_id=None, rows=None):
        try:
            if rows is not None:
                self._list_cache = [dict(row) for row in rows]
                self._list_cache_ready = True
            cached_rows = list(self._list_cache)
            ids = {int(row["id"]) for row in cached_rows}
            target = preferred_id if preferred_id in ids else self._choose_cached_list_id()
            if target is not None:
                self._list_cache_preferred_id = int(target)
                if kb.get_last_used_list_id() != target:
                    kb.set_last_used_list_id(target)
            for combo in self._live_list_target_combos():
                self._fill_target_combo(combo, cached_rows, target)
        except Exception:
            kb.log_exception("Refreshing cached word-list destination selectors failed")

    def _list_target_changed(self, source_combo):
        if not self._list_target_combo_is_live(source_combo):
            self._forget_list_target_combo(source_combo)
            return
        try:
            list_id = source_combo.currentData()
            if list_id is None:
                return
            list_id = int(list_id)
            kb.set_last_used_list_id(list_id)
            # Every save dropdown follows the latest choice immediately.
            for combo in self._live_list_target_combos():
                if combo is source_combo:
                    continue
                try:
                    idx = combo.findData(list_id)
                    if idx >= 0 and combo.currentIndex() != idx:
                        combo.blockSignals(True)
                        combo.setCurrentIndex(idx)
                        combo.blockSignals(False)
                except (RuntimeError, ReferenceError):
                    self._forget_list_target_combo(combo)
        except Exception:
            kb.log_exception("Remembering the default word-list destination failed")

    def remember_list_target(self, list_id, source_combo=None):
        try:
            list_id = int(list_id)
            kb.set_last_used_list_id(list_id)
            for combo in self._live_list_target_combos():
                if combo is source_combo:
                    continue
                try:
                    idx = combo.findData(list_id)
                    if idx >= 0 and combo.currentIndex() != idx:
                        combo.blockSignals(True)
                        combo.setCurrentIndex(idx)
                        combo.blockSignals(False)
                except (RuntimeError, ReferenceError):
                    self._forget_list_target_combo(combo)
        except Exception:
            kb.log_exception("Remembering the word-list destination failed")

    def toggle_sidebar(self):
        self.set_sidebar_collapsed(not self._sidebar_collapsed)

    def set_sidebar_collapsed(self, collapsed, save=True):
        """Fold the Workspace panel into an icon rail so the page gets the full width (Ctrl+B)."""
        collapsed = bool(collapsed)
        self.setUpdatesEnabled(False)
        try:
            self._sidebar_collapsed = collapsed
            self.sidebar.setFixedWidth(self.SIDEBAR_RAIL_W if collapsed else self.SIDEBAR_FULL_W)
            self._sidebar_layout.setContentsMargins(*((10, 20, 10, 16) if collapsed else (15, 20, 15, 16)))
            self._brand_text.setVisible(not collapsed)
            self._nav_label.setVisible(not collapsed)
            self.sidebar_toggle.setText("»" if collapsed else "«")
            self.sidebar_toggle.setToolTip("Show the sidebar (Ctrl+B)" if collapsed else "Fold the sidebar (Ctrl+B)")
            for key, btn in self.nav_buttons.items():
                glyph, label = self._nav_meta[key]
                btn.setProperty("compact", collapsed)
                btn.setText(glyph if collapsed else f"{glyph}    {label}".replace("&", "&&"))
                btn.setToolTip(label if collapsed else "")
                btn.style().unpolish(btn)
                btn.style().polish(btn)
        finally:
            self.setUpdatesEnabled(True)
        if save:
            kb.set_setting("sidebar_collapsed", collapsed)

    def switch_page(self, key):
        switch_started = time.perf_counter()
        if key == "ocr":
            if self.ocr_page is not None:
                QTimer.singleShot(0, self.ocr_page.begin_capture)
            return
        if key == "draw":
            # The Draw feature is a pop-up pad, not a workspace page. Opening it
            # from the sidebar also brings the dictionary (its default target) up.
            if not self._draw_pad_active():
                self.switch_page("dict")
            self.toggle_draw_pad()
            return
        page = self.pages.get(key)
        if page is None:
            return
        self.stack.setCurrentWidget(page)
        stack_ms = (time.perf_counter() - switch_started) * 1000.0
        titles = {
            "dict": ("Dictionary", "Japanese lookup workspace"),
            "lists": ("Word Lists", "Vocabulary, notes and multi-selection"),
            "study": ("Study Deck", "AI-generated examples and Anki-style review"),
            "ai": ("AI & Anki", "Local Japanese-language assistant and AnkiConnect export"),
            "history": ("OCR History", "Recognized text only · screenshots are not saved"),
            "pot": ("PotPlayer Bridge", "Local dictionary and logging endpoint"),
            "settings": ("Settings & Logs", "Diagnostics and app health"),
        }
        self.top_title.setText(titles[key][0])
        self.top_subtitle.setText(titles[key][1])
        for k, button in self.nav_buttons.items():
            if k != "draw":
                button.setChecked(k == key)
        kb._klog.debug("UI page switch stage · page=%s stack_set_ms=%.1f", key, stack_ms)
        def refresh_visible_page():
            refresh_started = time.perf_counter()
            kb._klog.debug("UI page refresh started · page=%s", key)
            try:
                if key == "lists":
                    self.lists_page.refresh_if_needed()
                elif key == "history" and getattr(self.history_page, "_needs_refresh", True):
                    self.history_page.refresh()
                elif key == "study":
                    self.study_page.refresh_deck()
                elif key == "ai":
                    self.ai_page.refresh_integrations()
                elif key == "settings":
                    self.settings_page.refresh()
                elif key == "pot":
                    self.pot_page._timer.start()
                    self.pot_page.refresh_status()
                    self.pot_page.refresh_recent()
                else:
                    self.pot_page._timer.stop()
            finally:
                elapsed_ms = (time.perf_counter() - refresh_started) * 1000.0
                kb._klog.info("UI page refresh dispatched · page=%s elapsed=%.1fms", key, elapsed_ms)
        QTimer.singleShot(0, refresh_visible_page)

    # ------------------------------------------------------------------
    # Draw pad: handwriting input pop-up (types into the dictionary box)
    # ------------------------------------------------------------------
    def _draw_pad_active(self):
        pad = getattr(self, "draw_pad", None)
        try:
            return bool(pad is not None and pad.isVisible())
        except RuntimeError:
            return False

    def _ensure_draw_pad(self):
        if self.draw_pad is None:
            self.draw_pad = DrawPadWindow(
                recognizer=lambda strokes, limit: kb.kanjivg_recognize(strokes, limit=limit),
                parent=self,
                colors=C,
                default_target=lambda: self.dict_page.search_input,
                on_search=self._draw_pad_search,
                on_first_show=self._prepare_draw_recognizers,
            )
            self.draw_pad.character_inserted.connect(self._draw_pad_inserted)
            self.draw_pad.visibility_changed.connect(self._draw_pad_visibility_changed)
        return self.draw_pad

    def toggle_draw_pad(self):
        pad = self._ensure_draw_pad()
        if pad.isVisible():
            pad.hide()
        else:
            self.show_draw_pad()

    def show_draw_pad(self):
        pad = self._ensure_draw_pad()
        if not self._draw_pad_placed:
            self._draw_pad_placed = True
            self._place_draw_pad(pad)
        pad.show()          # WA_ShowWithoutActivating: the dictionary box keeps keyboard focus
        pad.raise_()

    def _place_draw_pad(self, pad):
        """Restore the last position, or dock near the lower right of the main window."""
        saved = kb._CURRENT_SETTINGS.get("draw_pad_geometry")
        try:
            if isinstance(saved, (list, tuple)) and len(saved) == 4:
                x, y, w, h = (int(v) for v in saved)
                user32 = ctypes.windll.user32
                left, top = user32.GetSystemMetrics(76), user32.GetSystemMetrics(77)
                width, height = user32.GetSystemMetrics(78), user32.GetSystemMetrics(79)
                if (w >= 400 and h >= 260 and x + 120 > left and y + 60 > top
                        and x < left + width - 120 and y < top + height - 60):
                    pad.setGeometry(x, y, w, h)
                    return
        except Exception:
            pass
        try:
            frame = self.frameGeometry()
            pad.move(max(0, frame.right() - pad.width() - 28), max(0, frame.bottom() - pad.height() - 48))
        except Exception:
            pass

    def _draw_pad_visibility_changed(self, visible):
        button = self.nav_buttons.get("draw")
        if button is not None:
            button.setChecked(bool(visible))
        if visible:
            self._auto_sentence_timer.stop()
            kb._klog.info("Draw pad opened; automatic Ollama sentence queue paused while it is open")
            return
        try:
            geometry = self.draw_pad.geometry()
            kb._CURRENT_SETTINGS["draw_pad_geometry"] = [geometry.x(), geometry.y(), geometry.width(), geometry.height()]
            kb.save_settings(kb._CURRENT_SETTINGS)
        except Exception:
            kb._klog.debug("Could not remember the Draw pad position", exc_info=True)
        if self._runtime_foreground:
            if self._database_is_ready and not self._auto_sentence_poll_timer.isActive():
                self._auto_sentence_poll_timer.start()
            self.kick_auto_sentence_queue(delay_ms=8000)

    def _draw_pad_inserted(self, target, character):
        if target is self.dict_page.search_input and self.stack.currentWidget() is not self.dict_page:
            self.switch_page("dict")

    def _draw_pad_search(self):
        if self.stack.currentWidget() is not self.dict_page:
            self.switch_page("dict")
        self.dict_page.search()

    def _update_draw_note(self):
        pad = self.draw_pad
        if pad is None:
            return
        strokes, neural = self._draw_note_state["strokes"], self._draw_note_state["neural"]
        parts = []
        if strokes == "loading":
            parts.append("loading stroke matcher…")
        elif strokes == "missing":
            parts.append("stroke matcher unavailable (kanjivg.db missing)")
        if neural == "loading":
            parts.append("neural model loading…")
        elif neural == "failed":
            parts.append("neural model unavailable (offline?), using strokes only")
        pad.set_model_note(" · ".join(parts))

    def _prepare_draw_recognizers(self):
        """Warm both recognizers the first time the pad opens (off the UI thread)."""
        if not kb.stroke_matcher_ready():
            self._draw_note_state["strokes"] = "loading"

            def strokes_done(result):
                kb._klog.info("Draw pad · %s", result)
                self._draw_note_state["strokes"] = "ready" if kb.stroke_matcher_ready() else "missing"
                self._update_draw_note()

            def strokes_failed(error):
                kb._klog.warning("Draw pad stroke matcher warm-up failed · %s", error)
                self._draw_note_state["strokes"] = "missing"
                self._update_draw_note()

            self.submit_task(f"kanji-stroke-matcher-prewarm-{time.time_ns()}", kb.stroke_matcher_prewarm,
                             strokes_done, strokes_failed, lane="interactive")
        if not kb.handwriting_model_ready():
            self._draw_note_state["neural"] = "loading"

            def neural_done(result):
                kb._klog.info("Draw pad · neural model initialized · %s", result)
                self._draw_note_state["neural"] = "ready"
                self._update_draw_note()

            def neural_failed(error):
                kb._klog.warning("Draw pad · neural model initialization failed · %s", error)
                self._draw_note_state["neural"] = "failed"
                self._update_draw_note()

            self.submit_task(f"kanji-handwriting-model-prepare-{time.time_ns()}", kb.prepare_handwriting_model,
                             neural_done, neural_failed, lane="model")
        self._update_draw_note()

    def _save_word_async(self, word, reading, meaning, list_id, source_label=""):
        word = str(word or "").strip()
        if not word:
            return
        list_id = int(list_id)
        list_name = self.list_name_for_id(list_id)
        self.submit_task(
            f"save-word-{time.time_ns()}",
            lambda lid=list_id, jp=word, rd=reading, m=meaning: kb.db_save_word(lid, jp, rd, m),
            lambda saved, jp=word, name=list_name, lid=list_id: self._save_word_finished(saved, jp, name, lid),
            lambda error, jp=word, label=source_label: self._save_word_failed(error, jp, label),
        )

    def _save_word_finished(self, saved, word, list_name, list_id):
        if not saved:
            self.set_status(f"{word} is already in {list_name}")
            return
        self.lists_page._needs_refresh = True
        if self.lists_page.current_list_id() == int(list_id):
            self.lists_page.refresh_words()
        self.kick_auto_sentence_queue()
        self.set_status(f"Saved {word} to {list_name}")

    def _save_word_failed(self, error, word, source_label=""):
        kb._klog.error("Saving word %r from %s failed: %s", word, source_label or "the app", error)
        self.set_status(f"Could not save {word}; see kanjilens_fusion.log")

    def add_entry_to_selected_list(self, entry, list_id=None):
        list_id = int(list_id) if list_id is not None else self.default_list_id()
        if list_id is None:
            QMessageBox.information(self, "Create a list", "Create a word list before saving vocabulary.")
            self.switch_page("lists")
            return
        word = entry_headword(entry)
        reading = entry_reading(entry)
        meaning = entry_meaning(entry, 10)
        if not word:
            return
        self.remember_list_target(list_id)
        self._save_word_async(word, reading, meaning, list_id, "Dictionary")

    def add_raw_word_to_list(self, word, reading="", meaning="", list_id=None):
        word = str(word or "").strip()
        list_id = int(list_id) if list_id is not None else self.default_list_id()
        if not word or list_id is None:
            return
        self.remember_list_target(list_id)
        self._save_word_async(word, reading, meaning, list_id, "OCR/PotPlayer")

    def open_text_link(self, url):
        """One handler for every clickable word or kanji in the app (dictionary, OCR review,
        Study Deck, detail windows): kanji:// opens Kanji details, word:// opens Word details."""
        try:
            parsed = url if isinstance(url, QUrl) else QUrl(str(url))
            scheme = parsed.scheme().lower()
            if scheme in ("http", "https"):
                QDesktopServices.openUrl(parsed)
                return
            query = QUrlQuery(parsed)
            if scheme == "kanji":
                literal = query.queryItemValue("literal").strip()
                if literal:
                    self.show_kanji_details(literal[0])
            elif scheme == "word":
                lookup = query.queryItemValue("q").strip()
                if lookup:
                    self.show_word_details(lookup, query.queryItemValue("s").strip())
        except Exception:
            kb.log_exception("Opening a word or kanji link failed")

    def show_word_details(self, lookup, surface=""):
        """A small window for one word: definition, example sentences and its kanji, all clickable."""
        lookup = str(lookup or "").strip()
        if not lookup:
            return
        dialog = QDialog(self)
        dialog.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
        dialog.setWindowTitle(f"Word details · {lookup}")
        dialog.setMinimumSize(560, 520)
        dialog.resize(680, 700)
        alive = {"open": True}
        dialog.destroyed.connect(lambda *_: alive.update(open=False))
        lay = QVBoxLayout(dialog)
        browser = QTextBrowser()
        browser.setOpenLinks(False)
        browser.anchorClicked.connect(self.open_text_link)
        scale = kb.dictionary_text_scale()

        def note(message):
            browser.setHtml(f"<div style='color:{C['muted']};font-size:{max(9, int(17 * scale))}px;padding:24px 6px'>{message}</div>")
        note(f"Looking up <b>{_html_escape(lookup)}</b>…")
        lay.addWidget(browser, 1)
        actions = QHBoxLayout()
        search = make_button("Search in Dictionary", True)
        save = make_button("＋ Save to list")
        save.setEnabled(False)
        close = make_button("Close")
        actions.addWidget(search); actions.addWidget(save); actions.addStretch(1); actions.addWidget(close)
        lay.addLayout(actions)
        search.clicked.connect(lambda: (dialog.close(), self.show_dictionary_query(lookup)))
        close.clicked.connect(dialog.close)
        dialog.show()
        found = {}

        def work():
            entries = kb.jm_search(lookup, limit=12)
            entry = next((e for e in entries if lookup in (entry_headword(e), entry_reading(e))), entries[0] if entries else None)
            if not entry:
                return None, None
            head = entry_headword(entry)
            return entry, {"breakdown": kb.kanji_breakdown(head), "examples": kb.tatoeba_search(head, limit=3)}

        def done(result):
            entry, data = result
            if not alive["open"]:
                return
            if not entry:
                note(f"No dictionary entry was found for <b>{_html_escape(lookup)}</b>. "
                     "Use <b>Search in Dictionary</b> to try another spelling.")
                return
            found["entry"] = entry
            save.setEnabled(True)
            save.clicked.connect(lambda: self.add_entry_to_selected_list(entry, self.dict_page.save_list_combo.currentData()))
            html = entry_detail_html(entry, data, scale)
            if surface and surface != lookup:
                html = f"<div style='color:{C['quiet']};font-size:{max(9, int(14 * scale))}px'>Dictionary form of <b>{_html_escape(surface)}</b></div>" + html
            browser.setHtml(html)

        self.submit_task(f"dictionary-search-word-{time.time_ns()}", work, done,
                         lambda _err: note("Word lookup failed. See kanjilens_fusion.log.") if alive["open"] else None)

    def show_dictionary_query(self, query):
        self.switch_page("dict")
        self.dict_page.search_for(query)

    def show_kanji_details(self, literal):
        literal = str(literal or "").strip()[:1]
        if not literal:
            return
        dialog = QDialog(self)
        dialog.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
        dialog.setWindowTitle(f"Kanji details · {literal}")
        dialog.setMinimumSize(560, 520)
        dialog.resize(660, 720)
        alive = {"open": True}
        dialog.destroyed.connect(lambda *_: alive.update(open=False))
        scale = kb.dictionary_text_scale()

        def px(base):
            return max(9, int(round(base * scale)))
        jp = "font-family:Yu Gothic UI,Meiryo,sans-serif;"
        lay = QVBoxLayout(dialog)
        head = QLabel(literal)
        head.setAlignment(Qt.AlignmentFlag.AlignCenter)
        head.setStyleSheet(f"font-family:{JP_FONT_CSS};font-size:80px;font-weight:700;color:{C['accent']};padding:6px;")
        lay.addWidget(head)
        detail = QTextBrowser()
        detail.setOpenLinks(False)
        detail.anchorClicked.connect(self.open_text_link)

        def note(message):
            detail.setHtml(f"<div style='color:{C['muted']};font-size:{px(16)}px'>{message}</div>")
        note("Loading individual kanji details…<br>Readings, meaning, stroke count, school grade and JLPT information will appear here when available.")
        lay.addWidget(detail, 1)
        actions = QHBoxLayout()
        lookup = make_button("Search this character", True)
        close = make_button("Close")
        actions.addWidget(lookup); actions.addStretch(1); actions.addWidget(close)
        lay.addLayout(actions)
        lookup.clicked.connect(lambda: (dialog.close(), self.show_dictionary_query(literal)))
        close.clicked.connect(dialog.close)
        dialog.show()

        def work():
            return kb.kanji_lookup(literal), kb.common_words_with_kanji(literal, 12)

        def done(result):
            info, words = result
            if not alive["open"]:
                return
            if not info:
                note(f"No metadata was found for {literal}. Enable online dictionary lookup or check your connection. "
                     "The app will continue to work with saved vocabulary offline.")
                return
            esc = _html_escape
            label = f"font-size:{px(12)}px;color:{C['muted']};font-weight:700;letter-spacing:1px"

            def cell(title, value, size, width, family=""):
                return (f"<td width='{width}%' valign='top' style='padding:0 {px(12)}px {px(16)}px 0'><span style='{label}'>{esc(title)}</span><br>"
                        f"<span style='{family}font-size:{size}px;color:{C['fg']};font-weight:600'>{esc(value)}</span></td>")

            def row(*cells):
                return "<table cellspacing='0' cellpadding='0' width='100%'><tr>" + "".join(cells) + "</tr></table>"
            on = "、".join(info.get("on_readings") or []) or "—"
            kun = "、".join(info.get("kun_readings") or []) or "—"
            meanings = "; ".join(info.get("meanings") or []) or "Meaning unavailable"
            jlpt = info.get("jlpt")
            extras = [(t, info[k]) for t, k in (("HEISIG KEYWORD", "heisig_en"), ("NEWSPAPER RANK", "freq_mainichi_shinbun")) if info.get(k)]
            body = (row(f"<td style='padding:0 0 {px(16)}px 0'><span style='{label}'>MEANINGS</span><br>"
                        f"<span style='font-size:{px(23)}px;color:#ffffff;font-weight:600'>{esc(meanings)}</span></td>")
                    + row(cell("ON'YOMI · KATAKANA", on, px(23), 35, jp), cell("KUN'YOMI · HIRAGANA", kun, px(23), 65, jp))
                    + row(cell("STROKES", info.get("stroke_count") or "—", px(20), 34),
                          cell("SCHOOL GRADE", info.get("grade") if info.get("grade") is not None else "—", px(20), 33),
                          cell("JLPT (LEGACY)", "—" if jlpt is None else jlpt, px(20), 33)))
            if extras:
                body += row(*(cell(t, v, px(20), 100 // len(extras)) for t, v in extras))
            if words:
                body += (f"<hr style='border:0;border-top:1px solid {C['line']};margin:{px(6)}px 0 {px(10)}px'>"
                         f"<div style='{label};color:{C['blue']}'>RELATED VOCABULARY "
                         f"<span style='color:{C['quiet']};font-weight:400;letter-spacing:0'>&nbsp;· click a word for details</span></div>")
                for w in words[:12]:
                    term, reading = str(w.get("term") or ""), str(w.get("reading") or "")
                    line = (f"<a href='{word_href(term)}' style='{jp}font-size:{px(30)}px;color:{C['blue']};text-decoration:none'>{esc(term)}</a>")
                    if reading and reading != term:
                        line += f" &nbsp;<span style='{jp}font-size:{px(18)}px;color:{C['gold']}'>{esc(reading)}</span>"
                    body += (f"<div style='margin:{px(12)}px 0 0'>{line}<br>"
                             f"<span style='font-size:{px(17)}px;color:#cddceb'>{esc(w.get('gloss') or '')}</span></div>")
            detail.setHtml(body)

        self.submit_task(f"kanji-detail-{literal}-{time.time_ns()}", work, done,
                         lambda _err: note("<span style='color:#f08b8b'>Kanji detail lookup failed. See kanjilens_fusion.log.</span>") if alive["open"] else None)

    def _current_hotkey_combos(self):
        """The capture/search combos to register right now: whatever the
        user set in Settings, falling back to HOTKEY_DEFAULTS for either one
        that was never configured."""
        return {
            "capture": kb.get_hotkey("capture", HOTKEY_DEFAULTS["capture"]),
            "search": kb.get_hotkey("search", HOTKEY_DEFAULTS["search"]),
        }

    def _native_capture_allowed(self):
        """Thread-safe gate: read only plain OCRPage state, never touch a widget."""
        page = getattr(self, "ocr_page", None)
        if page is None:
            return False
        return not bool(page._capture_active or page._capture_preparing)

    def _setup_hotkeys(self):
        self._hotkeys = None
        self._native_hotkeys = None
        self._capture_extension = None
        self._hotkey_fallback_actions = set()
        self._hotkey_bridge = HotkeyBridge(self)
        self._hotkey_bridge.activated.connect(self._on_hotkey)
        self._hotkey_bridge.native_snip_ready.connect(self.ocr_page._native_snip_ready)
        self._hotkey_bridge.native_snip_failed.connect(self.ocr_page._native_snip_failed)
        self._hotkey_bridge.native_snip_cancelled.connect(self.ocr_page._native_snip_cancelled)
        self._hotkey_bridge.legacy_capture_requested.connect(self.ocr_page._begin_capture_custom)
        self._hotkey_bridge.capture_rejected.connect(self.ocr_page._native_capture_rejected)
        combos = self._current_hotkey_combos()
        self._configured_hotkey_combos = dict(combos)
        if os.name == "nt":
            try:
                extension = CaptureExtensionProcess(self._hotkey_bridge, combos, self)
                self._capture_extension = extension
                # Keep this compatibility attribute: OCRPage calls request_native_snip,
                # finish_native_snip and reads snip_active through it.
                self._native_hotkeys = extension
                extension.ready.connect(self._capture_extension_ready)
                extension.disconnected.connect(self._capture_extension_disconnected)
                if extension.start():
                    kb._klog.info(
                        "Out-of-process capture extension starting · hotkeys=%s ipc=authenticated named pipe",
                        {key: describe_hotkey_combo(value) for key, value in combos.items()},
                    )
                else:
                    self._install_pynput_hotkey_fallback(set(combos))
                    QTimer.singleShot(250, self.ocr_page.prewarm_capture_backend)
            except Exception:
                kb._klog.error("Capture extension setup failed; enabling emergency hotkey fallback", exc_info=True)
                self._install_pynput_hotkey_fallback(set(combos))
                QTimer.singleShot(250, self.ocr_page.prewarm_capture_backend)
        else:
            self._install_pynput_hotkey_fallback(set(combos))

    def _capture_extension_ready(self, status):
        if getattr(self, "_cleaned", False):
            return
        status = dict(status or {})
        failed_actions = set(status.get("failed_actions") or [])
        if not status.get("ok"):
            failed_actions.update(self._configured_hotkey_combos)
            kb._klog.error("Capture extension unavailable · %s", status.get("error") or "unknown startup error")
            QTimer.singleShot(250, self.ocr_page.prewarm_capture_backend)
        else:
            kb._klog.info(
                "Capture extension ready · pid=%s registered=%s fallback_required=%s",
                status.get("pid"), status.get("registered_actions"), sorted(failed_actions),
            )
        if failed_actions:
            self._install_pynput_hotkey_fallback(failed_actions)
        self.refresh_hotkey_labels()

    def _capture_extension_disconnected(self, reason):
        if getattr(self, "_cleaned", False):
            return
        kb._klog.error("Capture extension stopped unexpectedly · %s", reason)
        self._install_pynput_hotkey_fallback(set(self._configured_hotkey_combos))
        QTimer.singleShot(250, self.ocr_page.prewarm_capture_backend)

    def _install_pynput_hotkey_fallback(self, actions):
        actions = set(actions or [])
        if actions.issubset(self._hotkey_fallback_actions):
            return
        actions |= self._hotkey_fallback_actions
        try:
            if self._hotkeys is not None:
                self._hotkeys.stop()
        except Exception:
            kb._klog.debug("Could not replace previous fallback hotkey listener", exc_info=True)
        self._hotkeys = None
        self._hotkey_fallback_actions = set()
        if not actions:
            return
        try:
            from pynput.keyboard import GlobalHotKeys
            mapping = {}
            for action in sorted(actions):
                combo = self._configured_hotkey_combos.get(action, "")
                try:
                    _mods, _vk, pynput_combo = parse_hotkey_combo(combo)
                except ValueError as exc:
                    kb._klog.warning("Could not register %s hotkey through fallback listener: %s", action, exc)
                    continue
                if action == "capture":
                    def capture_fallback(manager=self._native_hotkeys, bridge=self._hotkey_bridge):
                        requested = time.perf_counter()
                        if manager is not None and manager.request_native_snip(requested):
                            return
                        bridge.legacy_capture_requested.emit(requested)
                    mapping[pynput_combo] = capture_fallback
                else:
                    mapping[pynput_combo] = (
                        lambda a=action, bridge=self._hotkey_bridge:
                        bridge.activated.emit(a, time.perf_counter())
                    )
            if mapping:
                self._hotkeys = GlobalHotKeys(mapping)
                self._hotkeys.daemon = True
                self._hotkeys.start()
                self._hotkey_fallback_actions = set(actions)
                kb._klog.warning(
                    "Emergency pynput global-hotkey fallback registered · actions=%s",
                    sorted(actions),
                )
        except Exception:
            kb.log_exception("Global keyboard hotkey fallback could not be registered")

    def reload_hotkeys(self):
        """Stop whichever listener(s) are running and re-register from the
        current Settings values. Used when the user changes a binding, so it
        takes effect immediately instead of needing an app restart."""
        try:
            if getattr(self, "_native_hotkeys", None) is not None:
                self._native_hotkeys.stop()
        except Exception:
            kb.log_exception("Could not stop the native hotkey listener before reloading")
        try:
            if getattr(self, "_hotkeys", None) is not None:
                self._hotkeys.stop()
        except Exception:
            kb.log_exception("Could not stop the pynput hotkey listener before reloading")
        self._setup_hotkeys()
        self.refresh_hotkey_labels()
        kb._klog.info("Global hotkeys reloaded · capture=%s search=%s",
                      kb.get_hotkey("capture", HOTKEY_DEFAULTS["capture"]),
                      kb.get_hotkey("search", HOTKEY_DEFAULTS["search"]))

    def refresh_hotkey_labels(self):
        """Keep every on-screen mention of the hotkeys in sync with whatever
        is actually configured, instead of a hardcoded 'Print Screen' that
        would go stale the moment someone changes it in Settings."""
        capture = describe_hotkey_combo(kb.get_hotkey("capture", HOTKEY_DEFAULTS["capture"]))
        search = describe_hotkey_combo(kb.get_hotkey("search", HOTKEY_DEFAULTS["search"]))
        self.capture_ocr_btn.setToolTip(f"Capture Japanese text from any monitor · {capture}")
        self.dictionary_btn.setToolTip(f"Open the dictionary search, ready to type · {search}")
        if getattr(self, "ocr_page", None) is not None:
            self.ocr_page.refresh_hotkey_labels(capture, search)

    @Slot(str, float)
    def _on_hotkey(self, action, received_at=0.0):
        queue_ms = max(0.0, (time.perf_counter() - float(received_at or time.perf_counter())) * 1000.0)
        kb._klog.info("Global OCR hotkey delivered · action=%s qt_queue_ms=%.2f", action, queue_ms)
        if action == "capture":
            self.ocr_page.begin_capture(received_at)
        elif action == "search":
            self.open_dictionary_search("hotkey")
        # "quit" is intentionally not a global hotkey (see NativeGlobalHotkeys'
        # docstring) - use the tray menu's Quit action instead.

    def _setup_tray(self):
        self._tray = None
        if not QSystemTrayIcon.isSystemTrayAvailable():
            kb.debug_log("System tray not available; close button exits the app")
            return
        try:
            self._tray = QSystemTrayIcon(make_icon(), self)
            self._tray.setToolTip("KanjiLens Fusion")
            menu = QMenu(self)
            open_action = QAction("Open KanjiLens", self)
            open_action.triggered.connect(lambda checked=False: self._restore_from_tray("tray-menu-open"))
            quit_action = QAction("Quit", self)
            quit_action.triggered.connect(self._quit_app)
            menu.addAction(open_action)
            menu.addSeparator()
            menu.addAction(quit_action)
            self._tray.setContextMenu(menu)
            self._tray.activated.connect(self._tray_activated)
            self._tray.show()
        except Exception:
            self._tray = None
            kb.log_exception("System tray setup failed")

    def _tray_activated(self, reason):
        if reason in (QSystemTrayIcon.ActivationReason.Trigger,
                      QSystemTrayIcon.ActivationReason.DoubleClick):
            self._restore_from_tray("tray-icon-activated")

    def open_dictionary_search(self, trigger="button"):
        """Bring KanjiLens to the front on the Dictionary page with the caret in the
        search box. Nothing is pasted: whatever was there is selected, so typing
        replaces it."""
        started = time.perf_counter()
        try:
            if self.isMinimized():
                self.setWindowState(self.windowState() & ~Qt.WindowState.WindowMinimized)
            if not self.isVisible():
                self.show()
            if self.stack.currentWidget() is not self.dict_page:
                self.switch_page("dict")
            focused = self.isActiveWindow()
            if not focused:
                self.raise_()
                self.activateWindow()
                focused = force_window_foreground(self)
            self._focus_dictionary_box()
            if not focused:
                # Windows completes a focus change a moment later; claim it once more if needed.
                QTimer.singleShot(80, self._focus_dictionary_box_again)
            kb._klog.info("Dictionary search opened · trigger=%s foreground=%s ms=%.1f",
                          trigger, focused, (time.perf_counter() - started) * 1000.0)
        except Exception:
            kb.log_exception("Opening the dictionary search failed")

    def _focus_dictionary_box(self):
        box = self.dict_page.search_input
        box.setFocus(Qt.FocusReason.ShortcutFocusReason)
        box.selectAll()

    def _focus_dictionary_box_again(self):
        if self._about_to_quit_safe():
            return
        if not self.isActiveWindow():
            force_window_foreground(self)
        box = self.dict_page.search_input
        if not box.hasFocus():
            box.setFocus(Qt.FocusReason.ShortcutFocusReason)
            box.selectAll()

    def _about_to_quit_safe(self):
        return bool(getattr(self, "_about_to_quit", False) or getattr(self, "_cleaned", False))

    def _restore_from_tray(self, trigger="unknown"):
        # Every path that can pop the window back up funnels through here
        # with an explicit reason, specifically so an unexplained restore
        # (one that isn't the user clicking the tray icon or menu) shows up
        # in the log instead of looking identical to a deliberate one.
        kb._klog.info("Main window restored from background · trigger=%s", trigger)
        self.showNormal()
        self.raise_()
        self.activateWindow()

    def _quit_app(self):
        self._about_to_quit = True
        if self._tray:
            self._tray.hide()
        QApplication.quit()

    def closeEvent(self, event):
        if self._tray is not None and not self._about_to_quit:
            event.ignore()
            self.hide()
            self._tray.showMessage("KanjiLens Fusion", "The app is still running in the system tray.",
                                   QSystemTrayIcon.MessageIcon.Information, 1800)
        else:
            event.accept()
            self.cleanup()

    @Slot()
    def cleanup(self):
        if getattr(self, "_cleaned", False):
            return
        self._cleaned = True
        try:
            if getattr(self, "_native_hotkeys", None) is not None:
                self._native_hotkeys.stop()
            if getattr(self, "_hotkeys", None) is not None:
                self._hotkeys.stop()
        except Exception:
            kb.log_exception("Global hotkey listener shutdown failed")
        try:
            studio = getattr(getattr(self, "ocr_page", None), "_result_studio", None)
            if studio is not None:
                studio.close()          # it has no owner window, so it will not close with this one
        except Exception:
            kb.log_exception("OCR result window shutdown failed")
        try:
            self.service.stop()
        except Exception:
            kb.log_exception("PotPlayer service shutdown failed")
        try:
            self.task_hub.shutdown()
        except Exception:
            kb.log_exception("Background runtime shutdown failed")
        kb.debug_log("KanjiLens Fusion shutdown")


def install_qt_message_handler():
    from PySide6.QtCore import qInstallMessageHandler, QtMsgType
    def handler(msg_type, context, message):
        if msg_type == QtMsgType.QtDebugMsg:
            return
        level = "WARNING"
        if msg_type == QtMsgType.QtCriticalMsg:
            level = "ERROR"
        elif msg_type == QtMsgType.QtFatalMsg:
            level = "CRITICAL"
        kb._klog.log(getattr(logging, level), "Qt message: %s (file=%s line=%s)",
                     message, getattr(context, "file", ""), getattr(context, "line", ""))
    qInstallMessageHandler(handler)


def _write_checkmark_icon():
    """A small white tick for checked QCheckBoxes, written once to the temp folder
    (Qt style sheets can only reference images by file path). Returns a url() path or ''."""
    try:
        path = Path(tempfile.gettempdir()) / "kanjilens_checkmark.png"
        pix = QPixmap(36, 36)
        pix.fill(Qt.GlobalColor.transparent)
        painter = QPainter(pix)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        pen = QPen(QColor("#06221f"), 4.6)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        painter.setPen(pen)
        painter.drawPolyline([QPointF(8.5, 18.5), QPointF(15.0, 25.0), QPointF(27.5, 10.5)])
        painter.end()
        if not pix.save(str(path), "PNG"):
            return ""
        return path.as_posix()
    except Exception:
        return ""


def apply_style(app):
    app.setStyle("Fusion")
    # Windows/Qt popup fade and combo/menu animations can look like one-frame
    # flashes on multi-monitor desktops. Disable transitions while preserving
    # menus, combo choices and tooltip content themselves.
    ui_effects = getattr(Qt, "UIEffect", None)
    if ui_effects is not None:
        for effect_name in ("UI_AnimateMenu", "UI_FadeMenu", "UI_AnimateCombo",
                            "UI_AnimateTooltip", "UI_FadeTooltip"):
            effect = getattr(ui_effects, effect_name, None)
            if effect is not None:
                try:
                    QApplication.setEffectEnabled(effect, False)
                except Exception:
                    pass
    # Name the Japanese fonts explicitly: without them Windows may fall back to MS Gothic, whose bitmap strikes
    # make small kana and kanji look pixelated.
    FONT_UI = "'Segoe UI', 'Yu Gothic UI', 'Meiryo UI', 'Meiryo', sans-serif"
    base_font = QFont()
    base_font.setFamilies(["Segoe UI", "Yu Gothic UI", "Meiryo UI", "Meiryo"])
    base_font.setPixelSize(14)
    base_font.setStyleStrategy(QFont.StyleStrategy.PreferAntialias | QFont.StyleStrategy.PreferQuality)
    app.setFont(base_font)
    check_url = _write_checkmark_icon()
    check_rule = f"image: url({check_url});" if check_url else ""
    app.setStyleSheet(f"""
    QWidget {{ background: {C['bg']}; color: {C['fg']}; font-family: {FONT_UI}; font-size: 14px; }}
    QLabel {{ background: transparent; }}
    QCheckBox, QRadioButton {{ background: transparent; spacing: 10px; }}
    QCheckBox::indicator {{ width: 18px; height: 18px; border: 1px solid #4a6f88; border-radius: 5px; background: #091321; }}
    QCheckBox::indicator:hover {{ border-color: {C['accent']}; }}
    QCheckBox::indicator:checked {{ background: {C['accent']}; border-color: {C['accent']}; {check_rule} }}
    QScrollArea {{ background: transparent; border: none; }}
    QLabel#settingTitle {{ background: transparent; color: {C['fg']}; font-size: 15px; font-weight: 600; }}
    QLabel#diagKey {{ background: transparent; color: {C['muted']}; font-size: 13px; }}
    QLabel#diagValue {{ background: transparent; font-size: 14px; font-weight: 600; }}
    QLabel#savedBadge {{ background: #12382f; color: {C['green']}; border: 1px solid #28615c; border-radius: 11px; padding: 5px 12px; font-size: 12px; font-weight: 700; }}
    QFrame#sizePreviewBox {{ background: #133a40; border: none; border-left: 5px solid {C['accent']}; border-radius: 0px; }}
    QLabel#sizePreview {{ background: transparent; }}
    QFrame#hairline {{ background: {C['line']}; border: none; min-height: 1px; max-height: 1px; }}
    QWidget#sidebar {{ background: {C['sidebar']}; border-right: 1px solid {C['line']}; }}
    QWidget#mainFrame {{ background: {C['bg']}; }}
    QWidget#topbar {{ background: {C['bg']}; border-bottom: 1px solid {C['line']}; }}
    QWidget#surface, QFrame#surface {{ background: {C['panel']}; border: 1px solid {C['line']}; border-radius: 14px; }}
    QLabel#brandMark {{ background: {C['panel2']}; border: 1px solid #35566e; border-radius: 12px; color: {C['accent']}; font-family: {FONT_UI}; font-size: 29px; font-weight: 700; }}
    QLabel#brandName {{ background: transparent; font-size: 17px; font-weight: 700; color: {C['fg']}; }}
    QLabel#brandVersion {{ background: transparent; color: {C['accent']}; font-size: 10px; font-weight: 700; letter-spacing: 1px; }}
    QLabel#eyebrow {{ background: transparent; color: {C['quiet']}; font-size: 11px; font-weight: 700; letter-spacing: 1px; }}
    QLabel#pageHeading {{ background: transparent; font-size: 26px; font-weight: 700; }}
    QLabel#listHeroTitle {{ background: transparent; color: {C['fg']}; font-size: 23px; font-weight: 700; }}
    QLabel#pageSubtitle {{ background: transparent; color: {C['muted']}; font-size: 13px; }}
    QLabel#topTitle {{ background: transparent; font-weight: 700; font-size: 21px; }}
    QLabel#subtleLabel {{ background: transparent; color: {C['muted']}; font-size: 12px; }}
    QLabel#ocrStatusBadge {{ background: #342b18; color: {C['gold']}; border: 1px solid #5e4a25; border-radius: 10px; padding: 5px 10px; font-size: 11px; font-weight: 700; }}
    QLabel#ocrStatusBadge[state="ready"] {{ background: #12382f; color: {C['green']}; border: 1px solid #28615c; }}
    QLabel#ocrStatusBadge[state="loading"] {{ background: #342b18; color: {C['gold']}; border: 1px solid #5e4a25; }}
    QLabel#ocrStatusBadge[state="scanning"] {{ background: #173349; color: {C['blue']}; border: 1px solid #2f5e7b; }}
    QLabel#ocrStatusBadge[state="failed"] {{ background: #401e25; color: {C['red']}; border: 1px solid #7d3641; }}
    QLabel#statusBarLabel {{ background: {C['bg']}; color: {C['muted']}; border-top: 1px solid {C['line']}; font-size: 12px; }}
    QLabel#sectionTitle {{ background: transparent; font-size: 16px; font-weight: 700; }}
    QLabel#monoLabel {{ background: #091321; border: 1px solid {C['line']}; border-radius: 8px; padding: 10px; font-family: Consolas; color: {C['accent']}; }}
    QLabel#instructions {{ background: transparent; color: {C['muted']}; line-height: 1.55; }}
    QToolButton#navButton {{ text-align: left; background: transparent; color: {C['muted']}; border: 1px solid transparent; border-radius: 9px; padding: 9px 11px; font-size: 14px; font-weight: 600; }}
    QToolButton#navButton[compact="true"] {{ text-align: center; padding: 9px 0; font-size: 19px; }}
    QToolButton#sidebarToggle {{ background: transparent; color: {C['muted']}; border: 1px solid transparent; border-radius: 8px; padding: 2px 0; font-size: 17px; font-weight: 700; }}
    QToolButton#sidebarToggle:hover {{ background: {C['panel2']}; color: {C['accent']}; border-color: {C['line']}; }}
    QToolButton#navButton:hover {{ background: {C['panel2']}; color: {C['fg']}; }}
    QToolButton#navButton:checked {{ color: {C['accent']}; background: {C['accent_dark']}; border: 1px solid #27605d; }}
    QPushButton {{ background: {C['panel2']}; color: {C['fg']}; border: 1px solid {C['line']}; border-radius: 9px; padding: 9px 16px; font-weight: 600; }}
    QPushButton:hover {{ background: {C['panel3']}; border-color: #3a5d75; }}
    QPushButton:pressed {{ background: #203f54; }}
    QPushButton:disabled {{ color: {C['quiet']}; background: {C['panel']}; }}
    QPushButton[primary="true"] {{ background: {C['accent']}; color: #06221f; border-color: {C['accent']}; font-weight: 700; }}
    QPushButton[primary="true"]:hover {{ background: #7ee8d4; }}
    QLineEdit, QPlainTextEdit, QTextBrowser, QComboBox {{ background: #091321; border: 1px solid {C['line']}; border-radius: 9px; padding: 10px 12px; selection-background-color: {C['accent_dark']}; selection-color: {C['fg']}; }}
    QLineEdit:focus, QPlainTextEdit:focus, QTextBrowser:focus, QComboBox:focus {{ border-color: #3c8f88; }}
    QComboBox QAbstractItemView {{ background: {C['panel']}; border: 1px solid {C['line']}; selection-background-color: {C['accent_dark']}; }}
    QListWidget {{ background: transparent; border: none; outline: 0; }}
    QListWidget::item {{ background: {C['panel2']}; color: {C['fg']}; border: 1px solid transparent; border-radius: 8px; padding: 8px 10px; margin: 1px 0; }}
    QListWidget::item:hover {{ background: {C['panel3']}; }}
    QListWidget::item:selected {{ background: {C['accent_dark']}; color: {C['accent']}; border-color: #27605d; }}
    QTableWidget {{ background: {C['panel']}; alternate-background-color: #142338; border: 1px solid {C['line']}; border-radius: 9px; gridline-color: {C['line']}; selection-background-color: {C['accent_dark']}; selection-color: {C['fg']}; outline: 0; }}
    QTableWidget::item {{ padding: 8px 6px; border-bottom: 1px solid {C['line']}; }}
    QHeaderView::section {{ background: {C['panel2']}; color: {C['muted']}; border: none; border-bottom: 1px solid {C['line']}; padding: 9px 8px; font-size: 11px; font-weight: 700; }}
    QScrollBar:vertical {{ background: transparent; width: 11px; margin: 1px; }}
    QScrollBar::handle:vertical {{ background: #304960; border-radius: 5px; min-height: 28px; }}
    QScrollBar::handle:vertical:hover {{ background: #3f6483; }}
    QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height: 0; }}
    QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {{ background: transparent; }}
    QScrollBar:horizontal {{ background: transparent; height: 11px; margin: 1px; }}
    QScrollBar::handle:horizontal {{ background: #304960; border-radius: 5px; min-width: 28px; }}
    QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal {{ width: 0; }}
    QSplitter::handle {{ background: {C['bg']}; width: 8px; }}
    QToolTip {{ background: {C['panel2']}; color: {C['fg']}; border: 1px solid {C['line']}; padding: 5px; }}
    QMessageBox, QInputDialog, QFileDialog {{ background: {C['panel']}; }}
    """)


def _instance_key() -> str:
    """Stable per-install key, independent of the current working directory."""
    try:
        root = str(BASE_DIR.resolve()).casefold()
    except Exception:
        root = str(BASE_DIR).casefold()
    return hashlib.sha256(root.encode("utf-8", errors="replace")).hexdigest()[:20]


def _notify_existing_instance(server_name: str) -> bool:
    """Ask an existing window to come forward. Never launch a second copy on lock contention."""
    for _attempt in range(7):
        sock = QLocalSocket()
        sock.connectToServer(server_name)
        if sock.waitForConnected(250):
            try:
                sock.write(b"activate\n")
                sock.waitForBytesWritten(250)
                sock.disconnectFromServer()
            except Exception:
                pass
            return True
        time.sleep(0.12)
    return False


def _acquire_single_instance(app):
    """Return (lock, server); a second invocation signals the running process and must exit."""
    app_id = _instance_key()
    server_name = f"KanjiLensFusion_{app_id}"
    lock_root = Path(os.environ.get("LOCALAPPDATA") or tempfile.gettempdir()) / "KanjiLensFusion" / "locks"
    try:
        lock_root.mkdir(parents=True, exist_ok=True)
    except Exception:
        lock_root = Path(tempfile.gettempdir()) / "KanjiLensFusion" / "locks"
        lock_root.mkdir(parents=True, exist_ok=True)
    lock = QLockFile(str(lock_root / f"{app_id}.lock"))
    lock.setStaleLockTime(30000)
    if not lock.tryLock(0):
        notified = _notify_existing_instance(server_name)
        kb._klog.info("Duplicate launch blocked by per-install lock; activate signal sent=%s", notified)
        return None, None

    server = QLocalServer()
    if not server.listen(server_name):
        # We own the process lock, so a stale local-server endpoint can safely be removed.
        QLocalServer.removeServer(server_name)
        if not server.listen(server_name):
            kb._klog.warning("Single-instance activation server unavailable; process lock still prevents duplicate launch: %s",
                             server.errorString())
            server = None
    app._kanjilens_instance_lock = lock
    app._kanjilens_instance_server = server
    app._kanjilens_instance_server_name = server_name
    app.aboutToQuit.connect(lambda l=lock: l.unlock() if l.isLocked() else None)
    return lock, server


def _activate_main_window(window, server):
    # This had no logging at all. Anything that connects to this
    # single-instance socket - normally a second launch attempt hitting the
    # lock - forces the window to the foreground with no record of why. If
    # something unexpected (a stale scheduled task, a duplicate shortcut, a
    # relaunch loop) is pinging this socket in the background, this is the
    # only way to catch it: it is logged as a connection count, distinct
    # from a deliberate tray click or menu action.
    pending = 0
    if server is not None:
        while server.hasPendingConnections():
            client = server.nextPendingConnection()
            client.disconnected.connect(client.deleteLater)
            pending += 1
            # The connection itself is the activation request; reading the payload is unnecessary.
    kb._klog.info("Single-instance activation socket received a connection · pending=%d", pending)
    window._restore_from_tray("single-instance-relaunch-detected")


def main():
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setApplicationVersion(APP_VERSION)
    app.setOrganizationName("KanjiLens")
    app.setWindowIcon(make_icon())
    app.setQuitOnLastWindowClosed(True)
    apply_style(app)
    install_qt_message_handler()
    kb._klog.info("=" * 78)
    kb._klog.info("Starting %s %s · Python %s · OS %s", APP_NAME, APP_VERSION, platform.python_version(), platform.platform())
    # Never let Windows treat the OCR app as a throttle-able background task.
    try:
        kb.apply_process_policy("main", 160)
    except Exception:
        kb._klog.debug("Main process responsiveness policy failed", exc_info=True)
    try:
        lock, server = _acquire_single_instance(app)
        if lock is None:
            # A process already owns this installation. The activation client has
            # asked it to show its existing window; quit before constructing another UI.
            return 0
        construct_started = time.perf_counter()
        window = MainWindow()
        kb._klog.info("MainWindow construction completed · elapsed=%.1fms",
                      (time.perf_counter() - construct_started) * 1000.0)
        if server is not None:
            server.newConnection.connect(lambda w=window, srv=server: _activate_main_window(w, srv))
        show_started = time.perf_counter()
        window.show()
        kb._klog.info("Main application window show requested · elapsed=%.1fms",
                      (time.perf_counter() - show_started) * 1000.0)
        # The capture extension owns and warms its own native capture backend.
        # Only Manga OCR is warmed here, on the existing OCR worker lane.
        QTimer.singleShot(2000, window.ocr_page.prewarm_ocr_model)
        if os.name == "nt":
            kb._klog.info(
                "Windows out-of-process capture extension enabled · independent hotkeys, DXGI/MSS capture, native selector, "
                "and capture log are isolated from the Qt application; selected regions return over an authenticated "
                "local named pipe; OCR remains in the main process"
            )
        return app.exec()
    except Exception:
        kb.log_exception("Fatal exception while starting the KanjiLens GUI")
        raise


if __name__ == "__main__":
    sys.exit(main())
