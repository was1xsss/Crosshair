#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Crosshair — оверлей-прицел для Windows (Python 3.10+, PyQt5).

Чисто оконный оверлей: без рамки, поверх всех окон, прозрачный для кликов,
всегда в центре основного экрана. Никаких игровых API и внедрения в процессы.

Запуск:  python crosshair.py   (или pythonw crosshair.py;  --hidden — сразу в трей)
Конфиг:  ~/crosshair_config.json      Журнал ошибок: ~/crosshair_error.log
"""
import base64
import copy
import hashlib
import json
import math
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
import uuid
from pathlib import Path

# Дробное масштабирование (125 %, 150 % ...) без округления — центр не «плывёт».
os.environ.setdefault("QT_SCALE_FACTOR_ROUNDING_POLICY", "PassThrough")

from PyQt5.QtCore import (QAbstractNativeEventFilter, QEasingCurve, QLockFile, QObject, QPoint, QPointF,
                          QPropertyAnimation, QRect, QRectF, QRegExp, Qt, QThread, QTimer, pyqtSignal)
from PyQt5.QtGui import (QBrush, QColor, QFont, QFontMetricsF, QIcon, QImage, QLinearGradient, QPainter, QPainterPath,
                         QPainterPathStroker, QPen, QPixmap, QPolygonF, QRadialGradient, QRegExpValidator,
                         QRegion, QTransform)
from PyQt5.QtNetwork import QLocalServer, QLocalSocket
try:
    from PyQt5 import sip
except ImportError:                                      # старые сборки PyQt5
    import sip
from PyQt5.QtWidgets import (QAction, QApplication, QColorDialog, QDialog, QInputDialog, QLineEdit, QMenu,
                             QMessageBox, QPushButton, QSystemTrayIcon, QWidget)

IS_WIN = sys.platform == "win32"
ZOOM_LEVELS = (2, 4, 8, 16)
ZOOM_AUTO = -99999          # «позиция окна ещё не выбрана»
MB_RATES = (30, 60, 90, 120, 144, 165)  # частота обработки Motion Blur, Гц
CONFIG_PATH = Path.home() / "crosshair_config.json"
LOG_PATH = Path.home() / "crosshair_error.log"
SERVER_NAME = "wQsCrosshairOverlay"
BRAND = "Crosshair"
VERSION = "v3.3"                  # единственное место с версией; сравнивается числами (v2.10 > v2.9)

DEFAULTS = {
    "visible": True,
    "shape": "cross",              # cross | dot | circle | target | thin
    "size": 16,
    "thickness": 2,
    "gap": 0,
    "color": "#ffffff",
    "opacity": 100,                # %
    "center_dot": False,
    "hotkey": "Ctrl+Shift+F10",
    "theme": "black",              # black (Graphite) | white | violet | custom
    "custom_accent": "#2dd4bf",
    "custom_bg": "#14232b",
    "custom_text": "#e8f4f2",
    "outline": False,              # тёмная обводка вокруг прицела
    "cells": [],                   # свой прицел: закрашенные клетки сетки (индекс = y * GRID + x)
    "cell_px": 2,                  # размер одной клетки своего прицела, px
    "autostart": False,            # запуск вместе с Windows
    "hotkey_next": "Ctrl+Shift+F11",
    "profiles": [],                # сохранённые прицелы
    "zoom_enabled": True,          # окно-лупа разрешено
    "zoom_hotkey": "Ctrl+Shift+F6",
    "zoom_level": 4,               # 2 | 4 | 8 | 16
    "zoom_smooth": False,          # сглаживание картинки
    "zoom_x": ZOOM_AUTO,
    "zoom_y": ZOOM_AUTO,
    "zoom_w": 300,
    "zoom_h": 300,
    "menu_hotkey": "Ctrl+Shift+F9",   # открыть / скрыть главное меню
    "page_anim": "cascade",        # анимация переключения вкладок
    "anim_speed": 100,             # скорость анимаций интерфейса и экрана загрузки, % (100 = как раньше)
    "mb_enabled": False,           # Motion Blur: главный переключатель
    "mb_intensity": 60,            # сила размытия (длина следа), %; 0 — эффект не обрабатывается
    "mb_sensitivity": 50,          # чувствительность к движению (порог изменения пикселя), %
    "mb_fade": 50,                 # плавность: как долго держится след после остановки, %
    "mb_fps": 60,                  # частота обработки: 30 | 60 | 90 | 120
    "auto_update": True,           # проверять обновления при запуске
}
CROSS_KEYS = ("shape", "size", "thickness", "gap", "color", "opacity", "center_dot", "outline", "cells", "cell_px")
GRID = 21                   # сторона сетки рисования своего прицела (нечётная — есть центральная клетка)
BOOL_KEYS = ("visible", "center_dot", "outline", "autostart", "zoom_enabled", "zoom_smooth", "mb_enabled", "auto_update", "macro_repeat")
MAX_PROFILES = 6
PAGE_ANIMS = ("cascade", "fade", "slide", "zoom", "none")
PAGE_ANIM_NAMES = ("Cascade", "Fade", "Slide", "Zoom", "None")
THEME_KEYS = ("theme", "custom_accent", "custom_bg", "custom_text")
RANGES = {"size": (1, 57), "thickness": (2, 20), "gap": (0, 40), "opacity": (5, 100),
          "zoom_w": (150, 1200), "zoom_h": (120, 1200), "cell_px": (1, 8),
          "mb_intensity": (0, 100), "mb_sensitivity": (1, 100), "mb_fade": (1, 100),
          "anim_speed": (50, 200)}
SHAPES = {"cross": "Cross", "dot": "Dot", "circle": "Circle", "target": "Target", "thin": "Thin cross", "custom": "Custom"}


STYLE_SHAPES = [k for k in SHAPES if k != "custom"]

# Вкладка Display: цветокоррекция экрана. 100 = «как есть» у насыщенности, яркости, контраста и гаммы (×100), 0 — у остальных.
DP_NAMES = ("sat", "vib", "bright", "contrast", "gamma", "temp", "high", "shad", "blacks", "whites", "stint", "htint")
DP_DEFAULT = {"sat": 100, "vib": 100, "bright": 100, "contrast": 100, "gamma": 100, "temp": 0,
              "high": 0, "shad": 0, "blacks": 0, "whites": 0, "stint": 0, "htint": 0}
DP_SETS = ("Rust", "CS2", "General", "My looks")
MAX_LOOKS = 5
# Вкладка Macro: макросы редактирования. Клавиши и клики уходят через SendInput (как с обычной клавиатуры и мыши).
MACRO_MODES = ("drag", "edit", "shotgun", "build")
MACRO_NAMES = {"drag": "Drag Macro", "edit": "Double Edit", "shotgun": "Shotgun", "build": "Auto Build"}
MACRO_HINTS = {"drag": "Hold edit: drag-selects tiles, release confirms",
               "edit": "One press edits the cone, then the floor below",
               "shotgun": "Edit selects the tile, release confirms, then fires",
               "build": "Aim at a piece, press edit: select and confirm"}
MACRO_SPECIAL = {"Space": 0x20, "Shift": 0x10, "Ctrl": 0x11, "Alt": 0x12, "Tab": 0x09, "Enter": 0x0D, "Backspace": 0x08,
                 "CapsLock": 0x14, "Insert": 0x2D, "Delete": 0x2E, "Home": 0x24, "End": 0x23, "PageUp": 0x21,
                 "PageDown": 0x22, "Left": 0x25, "Up": 0x26, "Right": 0x27, "Down": 0x28, "Win": 0x5B,
                 "NumMul": 0x6A, "NumAdd": 0x6B, "NumSub": 0x6D, "NumDot": 0x6E, "NumDiv": 0x6F,
                 ";": 0xBA, "=": 0xBB, ",": 0xBC, "-": 0xBD, ".": 0xBE, "/": 0xBF, "`": 0xC0,
                 "[": 0xDB, "\\": 0xDC, "]": 0xDD, "'": 0xDE}
MACRO_MOUSE = {"Mouse1": 0x01, "Mouse2": 0x02, "Mouse3": 0x04, "Mouse4": 0x05, "Mouse5": 0x06}
MACRO_MOUSE_LABEL = {"Mouse1": "Left Mouse", "Mouse2": "Right Mouse", "Mouse3": "Middle Mouse",
                     "Mouse4": "Mouse 4", "Mouse5": "Mouse 5"}
MACRO_EXTENDED = frozenset((0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x2D, 0x2E, 0x5B, 0x6F))
DEFAULTS.update({"macro_mode": "drag", "macro_toggle": "F8", "macro_key1": "F", "macro_key2": "P", "macro_confirm": "P",
                 "macro_delay": 12, "macro_hold": 10, "macro_drag": 15,
                 "macro_repeat": False})
RANGES.update({"macro_delay": (1, 300), "macro_hold": (1, 100), "macro_drag": (1, 500)})
DEFAULTS.update({"dp_" + k: v for k, v in DP_DEFAULT.items()})
DEFAULTS.update({"dp_set": "Rust", "dp_looks": []})
RANGES.update({"dp_sat": (0, 300), "dp_vib": (0, 350), "dp_bright": (50, 150), "dp_contrast": (50, 150),
               "dp_gamma": (50, 200), "dp_temp": (-100, 100), "dp_high": (-100, 100), "dp_shad": (-100, 100),
               "dp_blacks": (-100, 100), "dp_whites": (-100, 100), "dp_stint": (-100, 100), "dp_htint": (-100, 100)})
DP_PRESETS = {      # (название, значения отличные от нейтральных, сцена для превью)
    "Rust": (("Balanced", {}, "balanced"),
             ("Vivid", {"sat": 221, "bright": 102, "gamma": 108, "temp": -6}, "vivid"),
             ("Forest", {"sat": 230, "bright": 104, "contrast": 98, "gamma": 112, "temp": -14}, "forest"),
             ("Desert", {"sat": 225, "bright": 103, "contrast": 101, "gamma": 110, "temp": 8}, "desert"),
             ("Snow", {"sat": 215, "bright": 98, "contrast": 104, "gamma": 105, "temp": -10}, "snow")),
    "CS2": (("Balanced", {}, "balanced"),
            ("Clarity", {"sat": 140, "contrast": 106, "high": -8, "shad": 14, "blacks": 6}, "vivid"),
            ("Dark rooms", {"sat": 130, "bright": 108, "gamma": 115, "shad": 22, "blacks": 10}, "forest"),
            ("Bright sites", {"sat": 150, "bright": 98, "contrast": 104, "high": -14, "whites": -6}, "desert"),
            ("Cold", {"sat": 160, "contrast": 103, "temp": -18, "shad": 10}, "snow")),
    "General": (("Balanced", {}, "balanced"),
                ("Vivid", {"sat": 170, "vib": 120, "contrast": 104}, "vivid"),
                ("Warm", {"sat": 125, "temp": 16}, "desert"),
                ("Cool", {"sat": 125, "temp": -16}, "snow"),
                ("Night", {"bright": 108, "gamma": 118, "shad": 20, "temp": 10}, "forest")),
}
SCENES = {          # небо сверху / у горизонта, земля у горизонта / внизу
    "balanced": ("#6f93b8", "#b9c9d6", "#6b7a52", "#4a5638"),
    "vivid": ("#3f7fc8", "#9cc4e8", "#5f8a3a", "#3c5a27"),
    "forest": ("#7fa0b8", "#c3d2d8", "#3f6b36", "#23421f"),
    "desert": ("#5b9bd0", "#e6d3a8", "#c9a86a", "#9b7a45"),
    "snow": ("#7ea6d1", "#dfe9f4", "#e9f0f7", "#b7c6d8"),
}


def _pix(points):
    c = GRID // 2
    return sorted({(c + dy) * GRID + (c + dx) for dx, dy in points})


_R = range(-5, 6)
LIBRARY = (                       # (название, параметры) — цвет, прозрачность и обводка остаются пользовательскими
    ("Classic", dict(shape="cross", size=16, thickness=2, gap=0, center_dot=False)),
    ("Gapped", dict(shape="cross", size=22, thickness=2, gap=5, center_dot=False)),
    ("Thin", dict(shape="thin", size=26, thickness=2, gap=3, center_dot=False)),
    ("Dot", dict(shape="dot", size=8, thickness=2, gap=0, center_dot=False)),
    ("Ring", dict(shape="circle", size=24, thickness=2, gap=0, center_dot=False)),
    ("Ring + dot", dict(shape="circle", size=26, thickness=2, gap=0, center_dot=True)),
    ("Target", dict(shape="target", size=32, thickness=2, gap=3, center_dot=False)),
    ("Cross + dot", dict(shape="cross", size=26, thickness=2, gap=5, center_dot=True)),
    ("T-cross", dict(shape="custom", cell_px=2, cells=_pix([(dx, 0) for dx in (-6, -5, -4, -3, -2, 2, 3, 4, 5, 6)]
                                                         + [(0, dy) for dy in range(2, 7)]))),
    ("Diamond", dict(shape="custom", cell_px=2, cells=_pix([(x, y) for x in _R for y in _R if abs(x) + abs(y) == 5]
                                                         + [(0, 0)]))),
    ("Chevron", dict(shape="custom", cell_px=2, cells=_pix([(x, abs(x) - 3) for x in _R] + [(0, 0)]))),
    ("Corners", dict(shape="custom", cell_px=2, cells=_pix(
        [(sx * 6, sy * (6 - k)) for sx in (-1, 1) for sy in (-1, 1) for k in range(4)]
        + [(sx * (6 - k), sy * 6) for sx in (-1, 1) for sy in (-1, 1) for k in range(4)]))),
)

for _n, _prm in LIBRARY:
    if _prm.get("shape") == "custom":
        _prm.setdefault("size", 16)                       # свой прицел масштабируется слайдером Size (16 = как нарисован)
        _prm.setdefault("gap", 0)

# ───────────────────────────── Цвета и темы ─────────────────────────────
def mixc(a, b, k):
    k = max(0.0, min(1.0, k))
    return QColor(int(a.red() + (b.red() - a.red()) * k), int(a.green() + (b.green() - a.green()) * k),
                  int(a.blue() + (b.blue() - a.blue()) * k), int(a.alpha() + (b.alpha() - a.alpha()) * k))


def fade(color, k):
    c = QColor(color)
    c.setAlpha(int(c.alpha() * max(0.0, min(1.0, k))))
    return c


def css(c):
    return f"rgba({c.red()},{c.green()},{c.blue()},{c.alpha() / 255:.3f})"


def rgba(r, g, b, a=255):
    return QColor(r, g, b, a)


def derive(bg, text, accent, mountains=True, glow=1.0):
    """Полная палитра интерфейса из трёх цветов (для тем «Чёрная», «Белая», «Своя»)."""
    bg, text, accent = QColor(bg), QColor(text), QColor(accent)
    dark = bg.lightness() < 140
    white, tx = (255, 255, 255), (text.red(), text.green(), text.blue())
    h, s, v, _ = accent.getHsvF()
    h = max(h, 0.0)
    if accent.lightness() > 170:
        toggle_on, knob = QColor(accent), QColor("#1a1a1f")
    else:
        toggle_on = QColor.fromHsvF(h, min(1.0, s * 1.5 + 0.05), max(0.4, v * 0.9))
        knob = QColor.fromHsvF(h, s * 0.35, 1.0)
    hor = mixc(bg, accent, 0.30)
    ridge = (lambda f_dark, f_light: bg.darker(f_dark if dark else f_light))
    th = {
        "dark": dark,
        "bg_top": bg.lighter(125 if dark else 106),
        "bg_mid": bg,
        "bg_bot": bg.darker(160 if dark else 112),
        "sky": [(0, bg.lighter(135 if dark else 104)), (0.35, bg.lighter(118 if dark else 100)),
                (0.6, hor.lighter(112 if dark else 100)), (1, bg.darker(165 if dark else 120))],
        "glows": [(435, 66, 80, rgba(accent.red(), accent.green(), accent.blue(), int(110 * glow))),
                  (70, 150, 100, rgba(accent.red(), accent.green(), accent.blue(), int(60 * glow)))],
        "ridge_far": rgba(*ridge(130, 108).getRgb()[:3], 235 if mountains else 0),
        "ridge_mid": rgba(*ridge(175, 122).getRgb()[:3], 255 if mountains else 0),
        "ridge_near": rgba(*ridge(250, 140).getRgb()[:3], 255 if mountains else 0),
        "bottom": rgba(*bg.darker(380 if dark else 170).getRgb()[:3], 230),
        "snow": rgba(255, 255, 255, 60 if mountains else 0) if dark else rgba(255, 255, 255, 110 if mountains else 0),
        "text": text,
        "muted": fade(text, 0.62),
        "nav_off": fade(text, 0.85),
        "accent": accent,
        "accent_lt": accent.lighter(125),
        "accent_dk": accent.darker(115),
        "pill_a": accent.darker(125),
        "pill_b": accent,
        "pill_border": rgba(255, 255, 255, 120) if dark else rgba(0, 0, 0, 40),
        "toggle_on": toggle_on,
        "toggle_off": rgba(*(white if dark else tx), 50),
        "knob": knob,
        "on_accent": QColor("#ffffff") if accent.lightness() < 150 else QColor("#111114"),
        "dialog": bg.darker(135) if dark else bg.lighter(104),
        "danger": QColor("#ff7a8a") if dark else QColor("#d63a52"),
        "hover": rgba(*(white if dark else tx), 22 if dark else 18),
        "shadow": rgba(8, 3, 30, 15),
    }
    if dark:
        th.update(side_ov=rgba(255, 255, 255, 8), panel_ov=rgba(255, 255, 255, 12), panel_line=rgba(255, 255, 255, 40),
                  card=rgba(255, 255, 255, 12), card_border=rgba(255, 255, 255, 28), field=rgba(255, 255, 255, 16),
                  field_border=rgba(255, 255, 255, 32), track=rgba(255, 255, 255, 34), line=rgba(255, 255, 255, 30),
                  preview_bg=rgba(255, 255, 255, 10), preview_border=rgba(255, 255, 255, 60),
                  swatch_border=rgba(255, 255, 255, 70))
    else:
        th.update(side_ov=rgba(255, 255, 255, 70), panel_ov=rgba(255, 255, 255, 90), panel_line=rgba(*tx, 40),
                  card=rgba(255, 255, 255, 150), card_border=rgba(*tx, 34), field=rgba(255, 255, 255, 190),
                  field_border=rgba(*tx, 48), track=rgba(*tx, 40), line=rgba(*tx, 30),
                  preview_bg=rgba(255, 255, 255, 110), preview_border=rgba(*tx, 60), swatch_border=rgba(*tx, 80))
    return th


def violet():
    """Эталонная палитра: подобрана по скриншоту."""
    th = derive("#2b2358", "#f5f2ff", "#9270F5")
    th.update(
        sky=[(0, QColor("#454a96")), (0.22, QColor("#5758a3")), (0.42, QColor("#6a5fab")),
             (0.58, QColor("#70508c")), (0.72, QColor("#5a4378")), (1, QColor("#2a2158"))],
        glows=[(435, 66, 72, rgba(165, 125, 200, 190)), (60, 150, 95, rgba(150, 95, 140, 115)),
               (330, 108, 100, rgba(100, 95, 170, 70)), (435, 122, 62, rgba(60, 70, 150, 150))],
        ridge_far=rgba(78, 66, 138, 235), ridge_mid=QColor("#3a2f70"), ridge_near=QColor("#1b1948"),
        bottom=rgba(8, 8, 28, 235), snow=rgba(190, 165, 240, 95),
        side_ov=rgba(14, 8, 44, 46), panel_ov=rgba(255, 255, 255, 16), panel_line=rgba(255, 255, 255, 46),
        card=rgba(34, 22, 86, 72), card_border=rgba(255, 255, 255, 22), field=rgba(28, 16, 70, 120),
        field_border=rgba(255, 255, 255, 26), track=rgba(18, 10, 48, 135),
        nav_off=rgba(212, 203, 250, 225), muted=rgba(235, 230, 255, 150),
        accent=QColor("#9270F5"), accent_lt=QColor("#a98bff"), accent_dk=QColor("#7452e8"),
        pill_a=QColor(98, 54, 228), pill_b=QColor(126, 96, 244), pill_border=rgba(170, 142, 255, 150),
        toggle_on=QColor(88, 30, 224), knob=QColor(220, 201, 255), toggle_off=rgba(255, 255, 255, 50),
        preview_bg=rgba(50, 40, 120, 64), preview_border=rgba(255, 255, 255, 64), dialog=QColor("#231c4d"),
        on_accent=QColor("#ffffff"))
    return th


THEMES = {
    "black": ("Graphite", dict(bg="#2b2c2f", text="#f2f2f3", accent="#f2f2f5", glow=0.25)),
    "white": ("White", dict(bg="#eeeef4", text="#1e1b33", accent="#7c5cf0")),
    "violet": ("Violet", None),
    "custom": ("Custom", None),
}


def theme_for(name, cfg):
    if name == "violet":
        return violet()
    if name == "custom":
        return derive(cfg["custom_bg"], cfg["custom_text"], cfg["custom_accent"])
    return derive(**THEMES[name][1])


T = {}
T.update(derive(**THEMES["black"][1]))


def apply_theme(cfg):
    T.clear()
    T.update(theme_for(cfg["theme"], cfg))


def menu_qss():
    c = {k: css(v) for k, v in T.items() if isinstance(v, QColor)}
    return (f"QMenu {{ background: {c['dialog']}; color: {c['text']}; border: 1px solid {c['field_border']}; "
            f"border-radius: 10px; padding: 4px; }} QMenu::item {{ padding: 7px 22px; border-radius: 6px; }} "
            f"QMenu::item:selected {{ background: {c['accent']}; color: {c['on_accent']}; }} "
            f"QMenu::separator {{ height: 1px; background: {c['line']}; margin: 4px 8px; }}")


def dialog_qss():
    c = {k: css(v) for k, v in T.items() if isinstance(v, QColor)}
    return (f"QDialog {{ background: {c['dialog']}; color: {c['text']}; }} QLabel {{ color: {c['text']}; }} "
            f"QPushButton {{ background: {c['field']}; color: {c['text']}; border: 1px solid {c['field_border']}; "
            f"border-radius: 8px; padding: 6px 16px; }} QPushButton:hover {{ background: {c['hover']}; }} "
            f"QLineEdit, QSpinBox {{ background: {c['field']}; color: {c['text']}; border: 1px solid {c['field_border']}; "
            f"border-radius: 6px; padding: 3px; }}")


# ───────────────────────────── Горячие клавиши ─────────────────────────────
MODS = {"Ctrl": 0x0002, "Shift": 0x0004, "Alt": 0x0001, "Win": 0x0008}


def parse_hotkey(text):
    """'Ctrl+Shift+F10' -> (модификаторы, виртуальный код) или None."""
    mods, vk = 0, None
    for part in str(text).split("+"):
        part = part.strip()
        if part in MODS:
            mods |= MODS[part]
        elif len(part) == 1 and part.isascii() and part.isalnum():
            vk = ord(part.upper())
        elif part[:1] == "F" and part[1:].isdigit() and 1 <= int(part[1:]) <= 24:
            vk = 0x70 + int(part[1:]) - 1
        else:
            return None
    if vk is None or (mods == 0 and not 0x70 <= vk <= 0x87):
        return None
    return mods, vk


# ───────────────────────────── Конфиг ─────────────────────────────
def macro_vk(name):
    """'F' / '7' / 'F5' / 'Space' / 'Num3' / 'Mouse4' / 'VK5D' -> виртуальный код клавиши или None."""
    if not isinstance(name, str):
        return None
    if len(name) == 1 and name.isascii() and name.isalnum():
        return ord(name.upper())
    if name[:1] == "F" and name[1:].isdigit() and 1 <= int(name[1:]) <= 24:
        return 0x70 + int(name[1:]) - 1
    if name[:3] == "Num" and len(name) == 4 and name[3].isdigit():
        return 0x60 + int(name[3])
    if name in MACRO_MOUSE:
        return MACRO_MOUSE[name]
    if len(name) == 4 and name[:2] == "VK":
        try:
            vk = int(name[2:], 16)
        except ValueError:
            return None
        return vk if 7 <= vk <= 254 and vk != 0x1B else None
    return MACRO_SPECIAL.get(name)


def macro_name(vk):
    """Виртуальный код (из события клавиши) -> имя для настроек. Esc не привязывается — он отменяет выбор."""
    vk = {0xA0: 0x10, 0xA1: 0x10, 0xA2: 0x11, 0xA3: 0x11, 0xA4: 0x12, 0xA5: 0x12, 0x5C: 0x5B}.get(vk, vk)
    if 0x30 <= vk <= 0x39 or 0x41 <= vk <= 0x5A:
        return chr(vk)
    if 0x70 <= vk <= 0x87:
        return f"F{vk - 0x6F}"
    if 0x60 <= vk <= 0x69:
        return f"Num{vk - 0x60}"
    for n, v in MACRO_SPECIAL.items():
        if v == vk:
            return n
    return f"VK{vk:02X}" if 7 <= vk <= 254 and vk != 0x1B else None


def macro_label(name):
    """Как значение выглядит на кнопке в меню."""
    if name in MACRO_MOUSE_LABEL:
        return MACRO_MOUSE_LABEL[name]
    if isinstance(name, str) and len(name) == 4 and name[:2] == "VK":
        return "Key " + name[2:]
    if name in ("NumMul", "NumAdd", "NumSub", "NumDot", "NumDiv"):
        return "Num " + {"NumMul": "*", "NumAdd": "+", "NumSub": "-", "NumDot": ".", "NumDiv": "/"}[name]
    if name[:3] == "Num" and len(name) == 4:
        return "Num " + name[3]
    return name.replace("+", " + ")                       # сочетание клавиш вроде Ctrl+F8


def clean(key, value):
    """Проверенное значение настройки или None, если значение некорректно."""
    if key in RANGES:
        if isinstance(value, (int, float)) and not isinstance(value, bool):
            lo, hi = RANGES[key]
            return max(lo, min(hi, int(value)))
    elif key == "shape":
        if isinstance(value, str) and value in SHAPES:
            return value
    elif key == "cells":
        if (isinstance(value, list) and len(value) <= GRID * GRID
                and all(isinstance(i, int) and not isinstance(i, bool) and 0 <= i < GRID * GRID for i in value)):
            return sorted(set(value))
    elif key == "theme":
        if isinstance(value, str) and value in THEMES:
            return value
    elif key in ("color", "custom_accent", "custom_bg", "custom_text"):
        if isinstance(value, str) and QColor(value).isValid():
            return QColor(value).name()
    elif key in ("hotkey", "hotkey_next", "zoom_hotkey", "menu_hotkey"):
        if isinstance(value, str) and parse_hotkey(value):
            return value
    elif key == "macro_toggle":
        if isinstance(value, str) and (parse_hotkey(value) or macro_vk(value)):
            return value.upper() if len(value) == 1 else value
    elif key in ("macro_key1", "macro_key2", "macro_confirm"):
        if macro_vk(value):
            return value.upper() if len(value) == 1 else value
    elif key == "macro_mode":
        return value if value in MACRO_MODES else None
    elif key in BOOL_KEYS:
        if isinstance(value, bool):
            return value
    elif key == "zoom_level":
        if isinstance(value, int) and not isinstance(value, bool) and value in ZOOM_LEVELS:
            return value
    elif key == "mb_fps":
        if isinstance(value, int) and not isinstance(value, bool) and value in MB_RATES:
            return value
    elif key in ("zoom_x", "zoom_y"):
        if isinstance(value, int) and not isinstance(value, bool):
            return value if value == ZOOM_AUTO else max(-20000, min(20000, value))
    elif key == "page_anim":
        return value if value in PAGE_ANIMS else None
    elif key == "dp_set":
        return value if value in DP_SETS else None
    return None


class Config(QObject):
    changed = pyqtSignal()

    def __init__(self):
        super().__init__()
        self.data = self._load()
        self._timer = QTimer(self)
        self._timer.setSingleShot(True)
        self._timer.setInterval(400)
        self._timer.timeout.connect(self.save)

    def __getitem__(self, key):
        return self.data[key]

    @staticmethod
    def _load():
        data = copy.deepcopy(DEFAULTS)
        try:
            raw = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                for key in DEFAULTS:
                    if key in ("profiles", "dp_looks") or key not in raw:
                        continue
                    value = clean(key, raw[key])
                    if value is not None:
                        data[key] = value
                items = raw.get("profiles")
                if isinstance(items, list):
                    for item in items[:MAX_PROFILES]:
                        if not isinstance(item, dict):
                            continue
                        name = str(item.get("name", "")).strip()[:24] or f"Profile {len(data['profiles']) + 1}"
                        prof = {"name": name}
                        for k in CROSS_KEYS:
                            value = clean(k, item.get(k))
                            prof[k] = copy.deepcopy(DEFAULTS[k]) if value is None else value
                        data["profiles"].append(prof)
                looks = raw.get("dp_looks")
                if isinstance(looks, list):
                    for item in looks[:MAX_LOOKS]:
                        if isinstance(item, dict):
                            look = {"name": str(item.get("name", "")).strip()[:24] or f"Look {len(data['dp_looks']) + 1}"}
                            for k in DP_NAMES:
                                value = clean("dp_" + k, item.get(k))
                                look[k] = DP_DEFAULT[k] if value is None else value
                            data["dp_looks"].append(look)
        except (OSError, ValueError):
            pass
        return data

    def set(self, key, value):
        self.set_many(**{key: value})

    def set_many(self, **kw):
        if all(self.data.get(k) == v for k, v in kw.items()):
            return
        self.data.update(kw)
        self.changed.emit()
        self._timer.start()

    def reset(self):
        """Сброс только настроек прицела (тема, зум и профили остаются)."""
        self.set_many(**{k: copy.deepcopy(DEFAULTS[k]) for k in CROSS_KEYS})

    # ── вкладка Display ──
    def reset_display(self):
        self.set_many(**{"dp_" + k: v for k, v in DP_DEFAULT.items()})

    def save_look(self):
        """Сохраняет текущие значения вкладки Display как «look»; при переполнении самый старый удаляется."""
        looks = [dict(l) for l in self.data["dp_looks"]]
        names, n = {l["name"] for l in looks}, 1
        while f"Look {n}" in names:
            n += 1
        looks.append({"name": f"Look {n}", **{k: self.data["dp_" + k] for k in DP_NAMES}})
        self.set_many(dp_looks=looks[-MAX_LOOKS:], dp_set="My looks")

    def delete_look(self, i):
        looks = [dict(l) for l in self.data["dp_looks"]]
        if 0 <= i < len(looks):
            del looks[i]
            self.set("dp_looks", looks)

    # ── профили прицела ──
    def snapshot(self):
        return {k: copy.deepcopy(self.data[k]) for k in CROSS_KEYS}

    def active_profile(self):
        snap = self.snapshot()
        for i, prof in enumerate(self.data["profiles"]):
            if all(prof[k] == snap[k] for k in CROSS_KEYS):
                return i
        return -1

    def add_profile(self):
        profs = [dict(p) for p in self.data["profiles"]]
        if len(profs) >= MAX_PROFILES:
            return
        names, n = {p["name"] for p in profs}, 1
        while f"Profile {n}" in names:
            n += 1
        profs.append({"name": f"Profile {n}", **self.snapshot()})
        self.set("profiles", profs)

    def save_profile(self, i):
        profs = [dict(p) for p in self.data["profiles"]]
        if 0 <= i < len(profs):
            profs[i].update(self.snapshot())
            self.set("profiles", profs)

    def delete_profile(self, i):
        profs = [dict(p) for p in self.data["profiles"]]
        if 0 <= i < len(profs):
            del profs[i]
            self.set("profiles", profs)

    def rename_profile(self, i, name):
        profs = [dict(p) for p in self.data["profiles"]]
        name = name.strip()[:24]
        if 0 <= i < len(profs) and name:
            profs[i]["name"] = name
            self.set("profiles", profs)

    def apply_profile(self, i):
        profs = self.data["profiles"]
        if 0 <= i < len(profs):
            self.set_many(**{k: copy.deepcopy(profs[i][k]) for k in CROSS_KEYS})

    def next_profile(self):
        n = len(self.data["profiles"])
        if n:
            self.apply_profile((self.active_profile() + 1) % n)

    def save(self):
        tmp = CONFIG_PATH.with_name(CONFIG_PATH.name + ".tmp")
        try:
            tmp.write_text(json.dumps(self.data, indent=2, ensure_ascii=False), encoding="utf-8")
            os.replace(tmp, CONFIG_PATH)
        except OSError:
            pass


# ───────────────────────────── Автообновление (GitHub Releases) ─────────────────────────────
# Как это работает: приложение читает latest.json последнего СТАБИЛЬНОГО релиза, сравнивает версии числами,
# скачивает Crosshair.exe во временную папку, сверяет SHA-256 и размер, затем запускает КОПИЮ текущего exe
# в режиме установщика (--apply-update). Копия ждёт завершения основной программы, делает резервную копию,
# заменяет файл и запускает новую версию. Настройки лежат в ~/crosshair_config.json и не затрагиваются.
UPDATE_REPO = ""                     # "владелец/репозиторий"; в GitHub Actions подставляется автоматически
UPDATE_ASSET = "Crosshair.exe"
UPDATE_MANIFEST = "latest.json"
UPDATE_DIR = Path.home() / ".crosshair_update"          # скачанное, резервная копия, состояние (вне exe)
UPDATE_STATE = UPDATE_DIR / "state.json"
UPDATE_CHECK_TIMEOUT = 6.0           # с: дольше при запуске не ждём
UPDATE_MAX_BYTES = 400 * 1024 * 1024
UPDATE_MAX_FAILS = 2                 # после стольких неудач версия больше не предлагается автоматически
IS_FROZEN = bool(getattr(sys, "frozen", False))
_REPO_RE = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
_SHA_RE = re.compile(r"[0-9a-f]{64}")


class UpdateError(Exception):
    pass


# ==== updater core begin ====
def parse_version(text):
    """'v2.10' -> (2, 10, 0, 0); некорректная строка -> None. Сравнение — числами, а не строками."""
    m = re.fullmatch(r"[vV]?(\d+(?:\.\d+){0,3})", str(text).strip())
    if not m:
        return None
    parts = [int(x) for x in m.group(1).split(".")]
    return tuple(parts + [0] * (4 - len(parts)))


def is_newer(candidate, current):
    a, b = parse_version(candidate), parse_version(current)
    return a is not None and b is not None and a > b


def fmt_size(n):
    return f"{n / 1048576:.1f} MB"


def file_sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _rm(path):
    try:
        Path(path).unlink()
    except OSError:
        pass


def _state_load():
    try:
        data = json.loads(UPDATE_STATE.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def _state_save(data):
    try:
        UPDATE_DIR.mkdir(parents=True, exist_ok=True)
        tmp = UPDATE_STATE.with_name(UPDATE_STATE.name + ".tmp")
        tmp.write_text(json.dumps(data), encoding="utf-8")
        os.replace(tmp, UPDATE_STATE)
    except OSError:
        pass


def update_failures(version):
    fails = _state_load().get("failed", {})
    n = fails.get(str(version), 0) if isinstance(fails, dict) else 0
    return n if isinstance(n, int) else 0


def update_mark_failure(version):
    data = _state_load()
    fails = data.get("failed") if isinstance(data.get("failed"), dict) else {}
    fails[str(version)] = update_failures(version) + 1
    data["failed"] = fails
    _state_save(data)


def update_clear_failure(version):
    data = _state_load()
    if isinstance(data.get("failed"), dict) and str(version) in data["failed"]:
        del data["failed"][str(version)]
        _state_save(data)


def _open(url, timeout, data=None):
    """Только HTTPS (в том числе после перенаправлений GitHub на хранилище файлов)."""
    if not url.lower().startswith("https://"):
        raise UpdateError("Only HTTPS is allowed")
    req = urllib.request.Request(url, data=data, headers={"User-Agent": f"Crosshair-Updater/{VERSION}", "Accept": "*/*"})
    if data is not None:
        req.add_header("Content-Type", "application/json")
        req.add_header("ngrok-skip-browser-warning", "1")      # бесплатный ngrok иначе подсовывает страницу-предупреждение
    resp = urllib.request.urlopen(req, timeout=timeout)
    if not resp.geturl().lower().startswith("https://"):
        resp.close()
        raise UpdateError("Insecure redirect blocked")
    return resp


def fetch_latest():
    """Информация о новой стабильной версии (dict) или None, если обновлений нет. UpdateError — при сбое."""
    if not _REPO_RE.fullmatch(UPDATE_REPO):
        raise UpdateError("Update source is not configured in this build")
    url = f"https://github.com/{UPDATE_REPO}/releases/latest/download/{UPDATE_MANIFEST}"
    try:
        with _open(url, UPDATE_CHECK_TIMEOUT) as r:
            raw = r.read(65537)
    except urllib.error.HTTPError as e:
        if e.code == 404:                                  # стабильных релизов ещё нет
            return None
        raise UpdateError(f"GitHub answered with error {e.code}")
    except (urllib.error.URLError, OSError, ValueError):
        raise UpdateError("Could not reach GitHub")
    if len(raw) > 65536:
        raise UpdateError("Update manifest is invalid")
    try:
        m = json.loads(raw.decode("utf-8-sig"))
    except ValueError:
        raise UpdateError("Update manifest is invalid")
    if not isinstance(m, dict):
        raise UpdateError("Update manifest is invalid")
    tag, sha, size = str(m.get("version", "")).strip(), str(m.get("sha256", "")).strip().lower(), m.get("size")
    if (parse_version(tag) is None or not re.fullmatch(r"[vV]?[0-9.]+", tag) or not _SHA_RE.fullmatch(sha)
            or not isinstance(size, int) or isinstance(size, bool) or not 1 <= size <= UPDATE_MAX_BYTES
            or m.get("asset", UPDATE_ASSET) != UPDATE_ASSET):
        raise UpdateError("Update manifest is invalid")
    if not is_newer(tag, VERSION):
        return None
    return {"version": tag, "sha256": sha, "size": size,
            "url": f"https://github.com/{UPDATE_REPO}/releases/download/{tag}/{UPDATE_ASSET}"}


def download_update(info, progress, status, cancelled):
    """Скачивает во временную папку, проверяет размер, SHA-256 (с диска) и заголовок PE. Возвращает путь к файлу."""
    UPDATE_DIR.mkdir(parents=True, exist_ok=True)
    part = UPDATE_DIR / f"Crosshair-{info['version']}.exe.part"
    final = UPDATE_DIR / f"Crosshair-{info['version']}.exe"
    _rm(part)
    _rm(final)
    done, h = 0, hashlib.sha256()
    try:
        with _open(info["url"], 20) as r, open(part, "wb") as out:
            total = int(r.headers.get("Content-Length") or 0) or info["size"]
            if total != info["size"]:
                raise UpdateError("Downloaded file size does not match the manifest")
            progress(0, total)
            while True:
                if cancelled():
                    raise UpdateError("Download cancelled")
                chunk = r.read(1 << 16)
                if not chunk:
                    break
                out.write(chunk)
                h.update(chunk)
                done += len(chunk)
                if done > total:
                    raise UpdateError("Downloaded file is larger than expected")
                progress(done, total)
            out.flush()
            os.fsync(out.fileno())
        if done != total:
            raise UpdateError("Download was interrupted — file is incomplete")
        status("Verifying files…")
        if h.hexdigest() != info["sha256"] or file_sha256(part) != info["sha256"]:
            raise UpdateError("Checksum mismatch — the downloaded file is damaged")
        with open(part, "rb") as f:
            if f.read(2) != b"MZ":
                raise UpdateError("Downloaded file is not a Windows program")
        os.replace(part, final)
        return final
    except UpdateError:
        _rm(part)
        raise
    except (urllib.error.URLError, OSError, ValueError) as e:
        _rm(part)
        raise UpdateError(f"Download failed: {e}")
    except BaseException:
        _rm(part)
        raise


def _replace_retry(src, dst, retries, delay):
    """os.replace с повторами: пока старый exe ещё закрывается, Windows отвечает PermissionError."""
    last = None
    for _ in range(retries):
        try:
            os.replace(src, dst)
            return
        except PermissionError as e:
            last = e
            time.sleep(delay)
    raise UpdateError(f"Could not replace the program file: {last}")


def install_file(new_file, target, sha, backup_dir, retries=120, delay=0.5):
    """Заменяет target файлом new_file. Старая версия не удаляется, пока новая не готова; при любой ошибке
    target восстанавливается из резервной копии."""
    new_file, target, backup_dir = Path(new_file), Path(target), Path(backup_dir)
    if file_sha256(new_file) != sha:
        raise UpdateError("Checksum mismatch before installing")
    backup_dir.mkdir(parents=True, exist_ok=True)
    backup = backup_dir / "Crosshair.previous.exe"
    shutil.copy2(target, backup)                           # резервная копия предыдущей версии
    staged = target.with_name(target.name + ".new")
    try:
        shutil.copyfile(new_file, staged)
        if file_sha256(staged) != sha:
            raise UpdateError("Copied file failed verification")
        _replace_retry(staged, target, retries, delay)
        if file_sha256(target) != sha:
            raise UpdateError("Installed file failed verification")
    except BaseException:
        _rm(staged)
        try:                                               # возврат к предыдущей версии
            if not target.exists() or file_sha256(target) != file_sha256(backup):
                shutil.copyfile(backup, staged)
                _replace_retry(staged, target, retries, delay)
        finally:
            _rm(staged)
        raise
# ==== updater core end ====


def update_source_ok():
    return bool(_REPO_RE.fullmatch(UPDATE_REPO))


def update_blocker():
    """None — установить обновление можно; иначе причина."""
    if not update_source_ok():
        return "Update source is not configured in this build"
    if not (IS_FROZEN and IS_WIN):
        return "Updates can be installed in the built Crosshair.exe only"
    if not os.access(Path(sys.executable).parent, os.W_OK):
        return "The program folder is read-only — move Crosshair.exe to a writable folder"
    return None


def _clean_env():
    """Окружение без служебных переменных PyInstaller, чтобы новый onefile-процесс распаковался сам."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("_PYI") and k != "_MEIPASS2"}
    env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    return env


_DETACHED = 0x00000008 | 0x00000200                        # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP


def _spawn(cmd, cwd):
    subprocess.Popen(cmd, cwd=str(cwd), env=_clean_env(), creationflags=_DETACHED if IS_WIN else 0,
                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, close_fds=True)


def acquire_update_lock():
    """Защита от двух одновременных обновлений (именованный мьютекс Windows). None — уже идёт другое."""
    if not IS_WIN:
        return object()
    import ctypes
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateMutexW.restype = ctypes.c_void_p
    handle = k32.CreateMutexW(None, False, "Local\\CrosshairUpdateInstall")
    if not handle:
        return object()
    if ctypes.get_last_error() == 183:                     # ERROR_ALREADY_EXISTS
        k32.CloseHandle.argtypes = [ctypes.c_void_p]
        k32.CloseHandle(handle)
        return None
    return handle


def release_update_lock(handle):
    if IS_WIN and isinstance(handle, int):
        import ctypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.CloseHandle.argtypes = [ctypes.c_void_p]
        k32.CloseHandle(handle)


def _wait_pid(pid, timeout=60.0):
    if not IS_WIN:
        return
    import ctypes
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.OpenProcess.restype = ctypes.c_void_p
    k32.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    k32.CloseHandle.argtypes = [ctypes.c_void_p]
    handle = k32.OpenProcess(0x00100000, False, pid)       # SYNCHRONIZE
    if handle:
        k32.WaitForSingleObject(handle, int(timeout * 1000))
        k32.CloseHandle(handle)


def launch_installer(new_file, sha, version, extra_args):
    """Запускает копию ТЕКУЩЕГО exe в режиме установщика. Скачанный файл здесь не запускается."""
    UPDATE_DIR.mkdir(parents=True, exist_ok=True)
    helper = UPDATE_DIR / f"Crosshair-updater-{os.getpid()}.exe"
    try:
        shutil.copyfile(sys.executable, helper)
        _spawn([str(helper), "--apply-update", str(new_file), sys.executable, str(os.getpid()), sha, version,
                *extra_args], UPDATE_DIR)
    except OSError as e:
        raise UpdateError(f"Could not start the installer: {e}")


def apply_update_main(argv):
    """Режим установщика (запускается до Qt): ждёт закрытия программы, заменяет exe, запускает новую версию."""
    rest = argv[argv.index("--apply-update") + 1:]
    if len(rest) < 5:
        return 2
    new_file, target, pid, sha, version, extra = Path(rest[0]), Path(rest[1]), rest[2], rest[3].lower(), rest[4], rest[5:]
    try:
        inside = UPDATE_DIR.resolve() in new_file.resolve().parents
    except OSError:
        inside = False
    if not (inside and pid.isdigit() and _SHA_RE.fullmatch(sha) and target.is_file() and target.suffix.lower() == ".exe"):
        return 2
    guard = acquire_update_lock()
    if guard is None:                                      # другой установщик уже работает
        return 0
    err = ""
    try:
        _wait_pid(int(pid))
        install_file(new_file, target, sha, UPDATE_DIR)
        update_clear_failure(version)
    except BaseException as e:
        err = str(e) or type(e).__name__
        update_mark_failure(version)
        try:
            with open(LOG_PATH, "a", encoding="utf-8") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M:%S") + f"\nUpdate to {version} failed: {err}\n\n")
        except OSError:
            pass
    finally:
        _rm(new_file)
        release_update_lock(guard)
    try:
        _spawn([str(target), *extra], target.parent)       # при любом исходе пользователь получает рабочую программу
    except OSError:
        pass
    if err and IS_WIN:
        try:
            import ctypes
            ctypes.windll.user32.MessageBoxW(
                0, f"Crosshair could not install {version}:\n{err}\n\nThe previous version was restored.",
                "Crosshair update", 0x10)
        except Exception:
            pass
    return 1 if err else 0


def cleanup_update_dir():
    """Удаляет хвосты прошлых обновлений (копии установщика, недокачанное). Резервная копия остаётся."""
    try:
        for f in UPDATE_DIR.iterdir():
            if f.name.startswith("Crosshair-updater") or f.suffix == ".part" or (f.suffix == ".exe" and f.name.startswith("Crosshair-v")):
                _rm(f)
    except OSError:
        pass


_WORKERS = []


class UpdateWorker(QThread):
    """Проверка (info=None) или скачивание (info=dict) в отдельном потоке. Результат — .result / .error."""
    progress = pyqtSignal(int, int)
    status = pyqtSignal(str)

    def __init__(self, info=None):
        super().__init__()
        self.info, self.result, self.error = info, None, ""
        _WORKERS[:] = [w for w in _WORKERS if w.isRunning()] + [self]

    def run(self):
        try:
            if self.info is None:
                self.result = fetch_latest()
            else:
                self.result = download_update(self.info, self.progress.emit, self.status.emit, self.isInterruptionRequested)
        except UpdateError as e:
            self.error = str(e)
        except Exception as e:
            self.error = f"{type(e).__name__}: {e}"


def stop_update_workers():
    for w in _WORKERS:
        w.requestInterruption()
    for w in _WORKERS:
        w.wait(1500)


def _pump(seconds):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        QApplication.processEvents()
        time.sleep(0.01)


# ───────────────────────────── Лицензия: активация и привязка к устройству ─────────────────────────────
# Вся проверка — на сервере. Здесь только публичный ключ: приватного ключа и админских секретов в программе нет.
# Ответ сервера подписан (Ed25519) и привязан к случайному nonce этого запуска, поэтому локальный файл «лицензии»
# не нужен и подделать/скопировать нечего: другой компьютер = другой Device ID = сервер не подтвердит.
LICENSE_URL = ""                     # "https://адрес-сервера"; в GitHub Actions подставляется из переменной LICENSE_URL
LICENSE_PUBKEY = ""                  # публичный ключ сервера (64 hex); подставляется из переменной LICENSE_PUBKEY
LICENSE_TIMEOUT = 8.0
KEY_FORMAT = re.compile(r"[A-Z0-9]{4}-[A-Z0-9]{4}-[A-Z0-9]{4}")
_RU_KEYS = dict(zip("йцукенгшщзфывапролдячсмить", "QWERTYUIOPASDFGHJKLZXCVBNM"))     # русская раскладка → те же клавиши латиницей
LICENSE_MESSAGES = {"invalid_key": "Invalid Key", "bad_request": "Invalid Key", "device_taken": "Device Already Registered",
                    "revoked": "License revoked", "rate_limited": "Too many attempts. Try again later",
                    "offline": "No connection to license server", "config": "License server is not configured in this build",
                    "bad_response": "Invalid server response", "not_licensed": ""}

_P25519 = 2 ** 255 - 19
_L25519 = 2 ** 252 + 27742317777372353535851937790883648493
_D25519 = -121665 * pow(121666, _P25519 - 2, _P25519) % _P25519
_I25519 = pow(2, (_P25519 - 1) // 4, _P25519)


def _ed_x(y, sign):
    x2 = (y * y - 1) * pow(_D25519 * y * y + 1, _P25519 - 2, _P25519) % _P25519
    x = pow(x2, (_P25519 + 3) // 8, _P25519)
    if (x * x - x2) % _P25519:
        x = x * _I25519 % _P25519
    if (x * x - x2) % _P25519 or (x == 0 and sign):
        return None
    return _P25519 - x if (x & 1) != sign else x


def _ed_add(a, b):
    A, B = (a[1] - a[0]) * (b[1] - b[0]) % _P25519, (a[1] + a[0]) * (b[1] + b[0]) % _P25519
    C, D = 2 * a[3] * b[3] * _D25519 % _P25519, 2 * a[2] * b[2] % _P25519
    E, F, G, H = B - A, D - C, D + C, B + A
    return (E * F % _P25519, G * H % _P25519, F * G % _P25519, E * H % _P25519)


def _ed_mul(k, pt):
    q = (0, 1, 1, 0)
    while k:
        if k & 1:
            q = _ed_add(q, pt)
        pt, k = _ed_add(pt, pt), k >> 1
    return q


def _ed_point(raw):
    y = int.from_bytes(raw, "little")
    sign, y = y >> 255, y & ((1 << 255) - 1)
    x = _ed_x(y, sign) if y < _P25519 else None
    return None if x is None else (x, y, 1, x * y % _P25519)


_ED_BY = 4 * pow(5, _P25519 - 2, _P25519) % _P25519
_ED_BX = _ed_x(_ED_BY, 0)
_ED_BASE = (_ED_BX, _ED_BY, 1, _ED_BX * _ED_BY % _P25519)


def ed25519_verify(pub, msg, sig):
    """Проверка подписи Ed25519 (RFC 8032) на чистом Python — без сторонних пакетов."""
    if len(pub) != 32 or len(sig) != 64:
        return False
    A, R, k = _ed_point(pub), _ed_point(sig[:32]), int.from_bytes(sig[32:], "little")
    if A is None or R is None or k >= _L25519:
        return False
    h = int.from_bytes(hashlib.sha512(sig[:32] + pub + msg).digest(), "little") % _L25519
    lhs, rhs = _ed_mul(k, _ED_BASE), _ed_add(R, _ed_mul(h, A))
    return (lhs[0] * rhs[2] - rhs[0] * lhs[2]) % _P25519 == 0 and (lhs[1] * rhs[2] - rhs[1] * lhs[2]) % _P25519 == 0


def device_id():
    """Устойчивый Device ID: SHA-256 от MachineGuid Windows с солью программы. Сам MachineGuid никуда не передаётся."""
    guid = ""
    if IS_WIN:
        try:
            import winreg
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography", 0,
                                winreg.KEY_READ | winreg.KEY_WOW64_64KEY) as k:
                guid = str(winreg.QueryValueEx(k, "MachineGuid")[0])
        except OSError:
            pass
    return hashlib.sha256(("crosshair-device-v1|" + (guid or hex(uuid.getnode()))).encode()).hexdigest()


LICENSE_CACHE = Path.home() / ".crosshair_license"


def _license_cache_save(nonce, sig):
    """Запоминает подписанное сервером подтверждение: потом программа открывается и без сервера."""
    try:
        LICENSE_CACHE.write_text(json.dumps({"n": nonce, "s": sig}), encoding="utf-8")
    except OSError:
        pass


def _license_cache_ok(dev):
    """Подпись сервера привязана к Device ID: файл, скопированный на другой ПК, не подойдёт."""
    try:
        d = json.loads(LICENSE_CACHE.read_text(encoding="utf-8"))
        msg = f"crosshair-license-v1|ok|{dev}|{d['n']}".encode()
        return ed25519_verify(bytes.fromhex(LICENSE_PUBKEY), msg, bytes.fromhex(d["s"]))
    except Exception:
        return False


def license_request(op, key=None):
    """op: 'verify' или 'activate'. Возвращает 'ok' либо код ошибки (см. LICENSE_MESSAGES)."""
    if not (LICENSE_URL.lower().startswith("https://") and re.fullmatch(r"[0-9a-f]{64}", LICENSE_PUBKEY)):
        return "config"
    dev, nonce = device_id(), secrets.token_hex(16)
    fallback = (lambda e: "ok" if op == "verify" and _license_cache_ok(dev) else e)     # сервер недоступен — подходит сохранённое подтверждение этого ПК
    payload = {"device": dev, "nonce": nonce}
    if op == "activate":
        payload["key"] = key or ""
    try:
        with _open(LICENSE_URL.rstrip("/") + "/v1/" + op, LICENSE_TIMEOUT, json.dumps(payload).encode()) as r:
            raw = r.read(8193)
    except urllib.error.HTTPError as e:                    # 429 и 400 приходят с JSON-телом
        raw = e.read(8193)
    except (urllib.error.URLError, OSError, ValueError, UpdateError):
        return fallback("offline")
    try:
        resp = json.loads(raw.decode("utf-8"))
        if resp.get("ok") is True:
            msg = f"crosshair-license-v1|ok|{dev}|{nonce}".encode()
            if ed25519_verify(bytes.fromhex(LICENSE_PUBKEY), msg, bytes.fromhex(str(resp.get("sig", "")))):
                _license_cache_save(nonce, str(resp.get("sig", "")))
                return "ok"
            return fallback("bad_response")
        err = resp.get("error")
    except (ValueError, AttributeError):
        return fallback("bad_response")
    return err if err in LICENSE_MESSAGES else fallback("bad_response")


class LicenseWorker(QThread):
    def __init__(self, op, key=None):
        super().__init__()
        self.op, self.key, self.status = op, key, "offline"
        _WORKERS[:] = [w for w in _WORKERS if w.isRunning()] + [self]

    def run(self):
        try:
            self.status = license_request(self.op, self.key)
        except Exception:
            self.status = "bad_response"


def license_check(op, key=None):
    w = LicenseWorker(op, key)
    w.start()
    while not w.isFinished():                               # окно остаётся живым, пока идёт запрос
        QApplication.processEvents()
        w.wait(15)
    return w.status


def quit_now():
    """Полный выход: снять блокировку запуска и завершить процесс, чтобы он не оставался в памяти без иконки в трее."""
    try:
        if _LOCK is not None:
            _LOCK.unlock()
    except Exception:
        pass
    os._exit(0)


def license_gate(cfg, splash):
    """Без подтверждённой сервером лицензии дальше не пускает. Возвращает экран загрузки (он мог быть создан здесь)."""
    status = license_check("verify")
    if status == "ok":
        return splash
    splash = splash or SplashScreen(cfg)
    splash.show()
    splash.license_mode(LICENSE_MESSAGES.get(status, "") if status in ("offline", "config", "bad_response") else "")
    retry = time.monotonic() + 5.0
    while True:
        QApplication.processEvents()
        time.sleep(0.01)
        if splash.quit_req:
            quit_now()
        key = splash.take_key()
        if key is not None:
            splash.license_busy(True)
            status = license_check("activate", key)
            splash.license_busy(False)
        elif status == "offline" and time.monotonic() >= retry:      # нет связи: тихо проверяем снова
            status, retry = license_check("verify"), time.monotonic() + 5.0
            if status == "not_licensed":
                splash.license_error("")
        else:
            continue
        if status == "ok":
            splash.license_done()
            return splash
        if status != "not_licensed":
            splash.license_error(LICENSE_MESSAGES[status])


class ConfirmDialog(QDialog):
    """Диалог подтверждения в стиле окна приложения: без системного заголовка, тёмная карточка, тонкие кнопки."""

    def __init__(self, parent, title, text, yes_text, no_text):
        super().__init__(parent, Qt.Dialog | Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint)
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setModal(True)
        self._title, self._text = title, text
        self.setFixedSize(300, 138)
        border, hover = css(fade(T["text"], 0.75)), css(fade(T["text"], 0.12))
        self.setStyleSheet(f"QPushButton {{ background: transparent; color: {css(T['text'])}; border: 1px solid {border}; "
                           f"border-radius: 7px; font-weight: 600; font-size: 13px; }} "
                           f"QPushButton:hover {{ background: {hover}; }} "
                           f"QPushButton:default {{ border: 1px solid {css(T['accent'])}; }}")
        self.yes, self.no = QPushButton(yes_text, self), QPushButton(no_text, self)
        self.yes.setGeometry(20, 92, 126, 30)
        self.no.setGeometry(154, 92, 126, 30)
        for b in (self.yes, self.no):
            b.setCursor(Qt.PointingHandCursor)
            b.setAutoDefault(False)
        self.no.setDefault(True)
        self.yes.clicked.connect(self.accept)
        self.no.clicked.connect(self.reject)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        p.setPen(QPen(fade(T["text"], 0.22), 1.0))
        p.setBrush(T["bg_mid"])
        p.drawRoundedRect(r, 10, 10)
        p.setPen(T["text"])
        p.setFont(ui_font(15, 75))
        p.drawText(QRectF(20, 14, 260, 24), Qt.AlignVCenter | Qt.AlignLeft, self._title)
        p.setPen(T["muted"])
        p.setFont(ui_font(13, 50))
        p.drawText(QRectF(20, 42, 260, 40), Qt.AlignTop | Qt.AlignLeft | Qt.TextWordWrap, self._text)

    def mousePressEvent(self, e):
        handle = self.windowHandle()
        if e.button() == Qt.LeftButton and e.pos().y() < 40 and handle is not None and hasattr(handle, "startSystemMove"):
            handle.startSystemMove()


def confirm_dialog(parent, title, text, yes_text="Yes", no_text="No"):
    dlg = ConfirmDialog(parent, title, text, yes_text, no_text)
    dlg.setWindowIcon(make_tray_icon())
    if parent is not None:
        c = parent.frameGeometry().center()
        dlg.move(c.x() - dlg.width() // 2, c.y() - dlg.height() // 2)
    return dlg.exec_() == QDialog.Accepted


def dark_titlebar(widget, bg=None, fg=None):
    """Тёмная системная полоска заголовка окна (Windows 10 1809+ / 11). Кнопки окна остаются стандартными.
    На других системах и старых Windows ничего не делает."""
    if not IS_WIN:
        return
    try:
        hwnd = int(widget.winId())
        dwm = ctypes.windll.dwmapi
        dwm.DwmSetWindowAttribute.argtypes = [wintypes.HWND, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD]
        on = ctypes.c_int(1 if T.get("dark", True) else 0)
        for attr in (20, 19):                                  # DWMWA_USE_IMMERSIVE_DARK_MODE (19 — до сборки 18985)
            if dwm.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(on), 4) == 0:
                break
        for attr, col in ((35, bg), (36, fg)):                 # цвет заголовка и текста (Windows 11)
            if col is not None:
                ref = ctypes.c_uint(col.red() | (col.green() << 8) | (col.blue() << 16))
                dwm.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(ref), 4)
    except Exception:
        pass


def ask_install(info):
    box = QMessageBox(QMessageBox.Question, "Crosshair update",
                      f"Crosshair {info['version']} is available (you have {VERSION}).\n\n"
                      f"Download size: {fmt_size(info['size'])}. Crosshair will close, update itself and start again.\n"
                      f"Your settings, profiles and hotkeys are kept.")
    yes = box.addButton("Install now", QMessageBox.AcceptRole)
    box.addButton("Later", QMessageBox.RejectRole)
    box.setWindowIcon(make_tray_icon())
    box.setStyleSheet(dialog_qss())
    box.setWindowFlag(Qt.WindowStaysOnTopHint, True)
    dark_titlebar(box, T.get("dialog"), T.get("text"))
    box.exec_()
    return box.clickedButton() is yes


def perform_update(info, splash):
    """Скачивание с реальным прогрессом, проверка и передача установщику. (True, '') — программе пора закрыться."""
    block = update_blocker()
    if block:
        return False, block
    guard = acquire_update_lock()
    if guard is None:
        return False, "Another update is already in progress"
    try:
        splash.begin_update(VERSION, info["version"], info["size"])
        _pump(0.6)
        w = UpdateWorker(info)
        w.progress.connect(splash.set_progress)
        w.status.connect(splash.set_status)
        splash.set_status("Downloading update…")
        w.start()
        while not w.isFinished():
            QApplication.processEvents()
            w.wait(15)
        QApplication.processEvents()
        if w.error or w.result is None:
            update_mark_failure(info["version"])
            return False, w.error or "Download failed"
        release_update_lock(guard)                         # установщик должен получить мьютекс сам
        guard = None
        splash.set_status("Installing update…")
        _pump(0.3)
        launch_installer(w.result, info["sha256"], info["version"], ["--hidden"] if "--hidden" in sys.argv else [])
        splash.set_status("Restarting Crosshair…")
        _pump(0.8)
        return True, ""
    except UpdateError as e:
        update_mark_failure(info["version"])
        return False, str(e)
    finally:
        if guard is not None:
            release_update_lock(guard)


# ───────────────────────────── Автозапуск ─────────────────────────────
def autostart_command():
    if getattr(sys, "frozen", False):                      # собранный .exe
        return f'"{sys.executable}" --hidden'
    exe = Path(sys.executable)
    pyw = exe.with_name("pythonw.exe")
    return f'"{pyw if pyw.exists() else exe}" "{Path(sys.argv[0]).resolve()}" --hidden'


def set_autostart(enabled) -> bool:
    """Запись в HKCU\\...\\Run — обычный способ автозапуска, права администратора не нужны."""
    if not IS_WIN:
        return False
    import winreg
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Run",
                            0, winreg.KEY_SET_VALUE) as key:
            if enabled:
                winreg.SetValueEx(key, "wQsCrosshair", 0, winreg.REG_SZ, autostart_command())
            else:
                try:
                    winreg.DeleteValue(key, "wQsCrosshair")
                except FileNotFoundError:
                    pass
        return True
    except OSError:
        return False


# ───────────────────────────── Win32 ─────────────────────────────
if IS_WIN:
    import ctypes
    from ctypes import wintypes

    _user32 = ctypes.windll.user32
    _user32.GetWindowLongW.argtypes = [wintypes.HWND, ctypes.c_int]
    _user32.GetWindowLongW.restype = ctypes.c_long
    _user32.SetWindowLongW.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_long]
    _user32.SetWindowLongW.restype = ctypes.c_long
    _user32.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                     ctypes.c_int, ctypes.c_int, wintypes.UINT]
    _user32.SetWindowPos.restype = wintypes.BOOL
    _user32.RegisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int, wintypes.UINT, wintypes.UINT]
    _user32.RegisterHotKey.restype = wintypes.BOOL
    _user32.UnregisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int]
    _user32.UnregisterHotKey.restype = wintypes.BOOL
    _user32.SetWindowDisplayAffinity.argtypes = [wintypes.HWND, wintypes.DWORD]
    _user32.SetWindowDisplayAffinity.restype = wintypes.BOOL
    _user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
    _user32.ShowWindow.restype = wintypes.BOOL
    _user32.IsIconic.argtypes = [wintypes.HWND]
    _user32.IsIconic.restype = wintypes.BOOL
    _gdi32 = ctypes.windll.gdi32
    _user32.GetDC.argtypes = [wintypes.HWND]
    _user32.GetDC.restype = wintypes.HDC
    _user32.ReleaseDC.argtypes = [wintypes.HWND, wintypes.HDC]
    _user32.ReleaseDC.restype = ctypes.c_int
    _gdi32.SetDeviceGammaRamp.argtypes = [wintypes.HDC, ctypes.c_void_p]     # без этого 64-битный HDC даёт OverflowError
    _gdi32.SetDeviceGammaRamp.restype = wintypes.BOOL
    _gdi32.GetDeviceGammaRamp.argtypes = [wintypes.HDC, ctypes.c_void_p]
    _gdi32.GetDeviceGammaRamp.restype = wintypes.BOOL
    _user32.GetSystemMetrics.argtypes = [ctypes.c_int]
    _user32.GetSystemMetrics.restype = ctypes.c_int
    _gdi32.CreateCompatibleDC.argtypes = [wintypes.HDC]
    _gdi32.CreateCompatibleDC.restype = wintypes.HDC
    _gdi32.CreateDIBSection.argtypes = [wintypes.HDC, ctypes.c_void_p, wintypes.UINT,
                                        ctypes.POINTER(ctypes.c_void_p), wintypes.HANDLE, wintypes.DWORD]
    _gdi32.CreateDIBSection.restype = wintypes.HBITMAP
    _gdi32.SelectObject.argtypes = [wintypes.HDC, wintypes.HGDIOBJ]
    _gdi32.SelectObject.restype = wintypes.HGDIOBJ
    _gdi32.BitBlt.argtypes = [wintypes.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                              wintypes.HDC, ctypes.c_int, ctypes.c_int, wintypes.DWORD]
    _gdi32.BitBlt.restype = wintypes.BOOL
    _gdi32.DeleteObject.argtypes = [wintypes.HGDIOBJ]
    _gdi32.DeleteObject.restype = wintypes.BOOL
    _gdi32.DeleteDC.argtypes = [wintypes.HDC]
    _gdi32.DeleteDC.restype = wintypes.BOOL
    _gdi32.StretchBlt.argtypes = [wintypes.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                  wintypes.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                  wintypes.DWORD]
    _gdi32.StretchBlt.restype = wintypes.BOOL
    _gdi32.SetStretchBltMode.argtypes = [wintypes.HDC, ctypes.c_int]
    _gdi32.SetStretchBltMode.restype = ctypes.c_int
    _winmm = ctypes.windll.winmm
    _winmm.timeBeginPeriod.argtypes = [wintypes.UINT]
    _winmm.timeEndPeriod.argtypes = [wintypes.UINT]

    class BITMAPINFOHEADER(ctypes.Structure):
        _fields_ = [("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG), ("biHeight", wintypes.LONG),
                    ("biPlanes", wintypes.WORD), ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
                    ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
                    ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD),
                    ("biClrImportant", wintypes.DWORD)]

    class BITMAPINFO(ctypes.Structure):
        _fields_ = [("bmiHeader", BITMAPINFOHEADER), ("bmiColors", wintypes.DWORD * 3)]

    SRCCOPY = 0x00CC0020
    CAPTUREBLT = 0x40000000
    COLORONCOLOR = 3

    GWL_EXSTYLE = -20
    WS_EX_TRANSPARENT = 0x00000020
    WS_EX_TOOLWINDOW = 0x00000080
    WS_EX_LAYERED = 0x00080000
    WS_EX_NOACTIVATE = 0x08000000
    SWP_FLAGS = 0x0001 | 0x0002 | 0x0010  # NOSIZE | NOMOVE | NOACTIVATE
    WM_HOTKEY = 0x0312
    WDA_EXCLUDEFROMCAPTURE = 0x11
    MOD_NOREPEAT = 0x4000

    class _KBD(ctypes.Structure):
        _fields_ = [("wVk", wintypes.WORD), ("wScan", wintypes.WORD), ("dwFlags", wintypes.DWORD),
                    ("time", wintypes.DWORD), ("dwExtraInfo", ctypes.c_size_t)]

    class _MOU(ctypes.Structure):
        _fields_ = [("dx", wintypes.LONG), ("dy", wintypes.LONG), ("mouseData", wintypes.DWORD),
                    ("dwFlags", wintypes.DWORD), ("time", wintypes.DWORD), ("dwExtraInfo", ctypes.c_size_t)]

    class _INPUTU(ctypes.Union):
        _fields_ = [("ki", _KBD), ("mi", _MOU)]

    class INPUT(ctypes.Structure):
        _fields_ = [("type", wintypes.DWORD), ("u", _INPUTU)]

    _user32.SendInput.argtypes = [wintypes.UINT, ctypes.POINTER(INPUT), ctypes.c_int]
    _user32.SendInput.restype = wintypes.UINT
    _user32.GetAsyncKeyState.argtypes = [ctypes.c_int]
    _user32.GetAsyncKeyState.restype = ctypes.c_short
    _user32.MapVirtualKeyW.argtypes = [wintypes.UINT, wintypes.UINT]
    _user32.MapVirtualKeyW.restype = wintypes.UINT
    _user32.GetForegroundWindow.argtypes = []
    _user32.GetForegroundWindow.restype = wintypes.HWND
    _user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
    _user32.GetWindowThreadProcessId.restype = wintypes.DWORD


def native_click_through(hwnd: int):
    if IS_WIN:
        style = _user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
        style |= WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW
        _user32.SetWindowLongW(hwnd, GWL_EXSTYLE, style)


def native_no_activate(hwnd: int):
    if IS_WIN:
        style = _user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
        _user32.SetWindowLongW(hwnd, GWL_EXSTYLE, style | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW)


def native_set_capture_excluded(hwnd: int, excluded: bool):
    """Исключает окно из захвата экрана (Windows 10 2004+) или возвращает его обратно."""
    return bool(IS_WIN and _user32.SetWindowDisplayAffinity(hwnd, WDA_EXCLUDEFROMCAPTURE if excluded else 0))


def native_topmost(hwnd: int):
    if IS_WIN:
        _user32.SetWindowPos(hwnd, -1, 0, 0, 0, 0, SWP_FLAGS)  # HWND_TOPMOST


def native_restore(hwnd: int):
    """Если окно свёрнуто (игрой, «Показать рабочий стол», сменой режима экрана) — возвращает без активации."""
    if IS_WIN and _user32.IsIconic(hwnd):
        _user32.ShowWindow(hwnd, 4)       # SW_SHOWNOACTIVATE


class HotkeyManager(QAbstractNativeEventFilter):
    """Глобальные горячие клавиши через RegisterHotKey (обычный оконный API Windows)."""
    IDS = {"hotkey": 0xC0DE, "hotkey_next": 0xC0DF, "zoom_hotkey": 0xC0E0, "menu_hotkey": 0xC0E1,
           "macro_toggle": 0xC0E2}

    def __init__(self):
        super().__init__()
        self.callbacks, self.current = {}, {}
        self.polled, self.timer = {}, None                 # одиночные клавиши и кнопки мыши — опрос состояния
        self.block, self.busy = (lambda: False), (lambda: False)

    def bind(self, name, callback):
        self.callbacks[name] = callback

    @staticmethod
    def _polled_vk(name, text):
        """Клавиша включения макроса без сочетания (любая клавиша или кнопка мыши) не регистрируется как
        системный хоткей, а опрашивается: так она не пропадает для остальных программ и работает с мышью."""
        if name == "macro_toggle" and isinstance(text, str) and "+" not in text:
            return macro_vk(text)
        return None

    def _poll(self):
        for name, st in list(self.polled.items()):
            down = bool(_user32.GetAsyncKeyState(st[0]) & 0x8000)
            was, st[1] = st[1], down
            if not down or was:
                continue
            if self.block() or self.busy():                  # идёт выбор клавиши или макрос сам нажимает кнопки
                continue
            if st[0] <= 6 and MacroEngine._own_window_active():   # клики по меню программы не считаются
                continue
            if name in self.callbacks:
                self.callbacks[name]()

    def register(self, name, text) -> bool:
        self.unregister(name)
        pvk = self._polled_vk(name, text)
        if pvk and IS_WIN:
            self.polled[name] = [pvk, bool(_user32.GetAsyncKeyState(pvk) & 0x8000)]
            self.current[name] = text
            if self.timer is None:
                self.timer = QTimer()
                self.timer.setInterval(12)
                self.timer.timeout.connect(self._poll)
            self.timer.start()
            return True
        parsed = parse_hotkey(text)
        if not IS_WIN or not parsed:
            return False
        mods, vk = parsed
        ok = bool(_user32.RegisterHotKey(None, self.IDS[name], mods | MOD_NOREPEAT, vk))
        self.current[name] = text if ok else None
        return ok

    def unregister(self, name=None):
        for n in ([name] if name else list(self.IDS)):
            if self.polled.pop(n, None) is not None:
                self.current[n] = None
                if not self.polled and self.timer:
                    self.timer.stop()
                continue
            if IS_WIN and self.current.get(n):
                _user32.UnregisterHotKey(None, self.IDS[n])
            self.current[n] = None

    def nativeEventFilter(self, event_type, message):
        if IS_WIN and bytes(event_type) == b"windows_generic_MSG":
            msg = wintypes.MSG.from_address(int(message))
            if msg.message == WM_HOTKEY:
                for name, hid in self.IDS.items():
                    if msg.wParam == hid and name in self.callbacks:
                        QTimer.singleShot(0, self.callbacks[name])
                        return True, 0
        return False, 0


# ───────────────────────────── Макросы ─────────────────────────────
class _MacroStop(Exception):
    pass


def _precise_wait(stop, seconds):
    """Точная пауза в долях миллисекунды; прерывается при выключении макроса."""
    end = time.perf_counter() + seconds
    while True:
        left = end - time.perf_counter()
        if left <= 0:
            return
        if stop.is_set():
            raise _MacroStop
        time.sleep(0.001 if left > 0.002 else 0)


def _kernel32_thread_priority():
    """Поток макроса чуть выше обычного приоритета: меньше задержка, когда игра грузит процессор."""
    try:
        k = ctypes.WinDLL("kernel32")
        k.SetThreadPriority(k.GetCurrentThread(), 2)         # THREAD_PRIORITY_HIGHEST
    except Exception:
        pass


class _PhysInput:
    """Физическое состояние клавиш и кнопок мыши без учёта событий самого макроса (SendInput помечен как injected).
    Нужно для Hold repeat: макрос сам «отпускает» и снова нажимает клавишу редакта, а GetAsyncKeyState этого не отличает.
    Хук ставится только на нужный тип ввода (клавиатура или мышь — по клавише редакта) и только пока включён Hold repeat.
    Низкоуровневые хуки только читают события и сразу пропускают их дальше — ничего не блокируют и не меняют; они
    работают в отдельном потоке этой программы, в процесс игры ничего не внедряется."""

    def __init__(self, vk):
        self.vk, self.state, self.ok, self._tid = vk, {}, False, 0
        self._ready, self._keep = threading.Event(), []

    def down(self, vk):
        return self.state.get(vk, False)

    def start(self):
        threading.Thread(target=self._run, name="PhysInput", daemon=True).start()
        self._ready.wait(2.0)
        return self.ok

    def stop(self):
        if self._tid:
            ctypes.WinDLL("user32").PostThreadMessageW(self._tid, 0x0012, 0, 0)      # WM_QUIT

    def _run(self):
        try:
            user32, kernel32 = ctypes.WinDLL("user32", use_last_error=True), ctypes.WinDLL("kernel32")
            lres = ctypes.c_ssize_t
            proc = ctypes.WINFUNCTYPE(lres, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM)
            user32.SetWindowsHookExW.argtypes = [ctypes.c_int, proc, ctypes.c_void_p, wintypes.DWORD]
            user32.SetWindowsHookExW.restype = ctypes.c_void_p
            user32.CallNextHookEx.argtypes = [ctypes.c_void_p, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM]
            user32.CallNextHookEx.restype = lres
            user32.UnhookWindowsHookEx.argtypes = [ctypes.c_void_p]
            kernel32.GetModuleHandleW.restype = ctypes.c_void_p

            class KBD(ctypes.Structure):
                _fields_ = [("vk", wintypes.DWORD), ("scan", wintypes.DWORD), ("flags", wintypes.DWORD),
                            ("time", wintypes.DWORD), ("extra", ctypes.c_size_t)]

            class MSL(ctypes.Structure):
                _fields_ = [("x", wintypes.LONG), ("y", wintypes.LONG), ("data", wintypes.DWORD),
                            ("flags", wintypes.DWORD), ("time", wintypes.DWORD), ("extra", ctypes.c_size_t)]

            buttons = {0x201: (1, True), 0x202: (1, False), 0x204: (2, True), 0x205: (2, False),
                       0x207: (4, True), 0x208: (4, False)}

            def on_key(code, wp, lp):
                if code >= 0:
                    e = ctypes.cast(lp, ctypes.POINTER(KBD)).contents
                    if e.vk == self.vk and not e.flags & 0x10:                   # LLKHF_INJECTED
                        self.state[e.vk] = wp in (0x100, 0x104)
                return user32.CallNextHookEx(None, code, wp, lp)

            def on_mouse(code, wp, lp):
                if code >= 0:
                    e = ctypes.cast(lp, ctypes.POINTER(MSL)).contents
                    if not e.flags & 0x01:                                       # LLMHF_INJECTED
                        b = buttons.get(wp)
                        if b is None and wp in (0x20B, 0x20C):                   # боковые кнопки: XBUTTON1 -> 5, XBUTTON2 -> 6
                            b = (4 + (e.data >> 16), wp == 0x20B)
                        if b:
                            self.state[b[0]] = b[1]
                return user32.CallNextHookEx(None, code, wp, lp)

            self._keep = [proc(on_key), proc(on_mouse)]
            hmod = kernel32.GetModuleHandleW(None)
            hooks = [user32.SetWindowsHookExW(14 if self.vk in (1, 2, 4, 5, 6) else 13,
                                              self._keep[1 if self.vk in (1, 2, 4, 5, 6) else 0], hmod, 0)]
            self._tid, self.ok = kernel32.GetCurrentThreadId(), all(hooks)
            self._ready.set()
            if self.ok:
                msg = wintypes.MSG()
                while user32.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
                    pass
            for h in hooks:
                if h:
                    user32.UnhookWindowsHookEx(h)
        except Exception:
            self.ok = False
        finally:
            self._ready.set()


class MacroEngine(QObject):
    """Макросы редактирования. Пока макрос выключен, потока нет и клавиши не опрашиваются.
    Запуск: поток следит за состоянием клавиши редакта (физическим — через читающие хуки _PhysInput, либо GetAsyncKeyState
    если хуки не встали), ничего не перехватывая и не блокируя.
    Действия отправляются через SendInput как обычный ввод; в процесс игры ничего не внедряется."""
    state_changed = pyqtSignal()

    def __init__(self, cfg):
        super().__init__()
        self.cfg, self.enabled, self.running = cfg, False, False
        self._stop = threading.Event()
        self._phys, self._phys_want = None, 0

    @property
    def state(self):
        if not IS_WIN:
            return "unsupported"
        return "off" if not self.enabled else ("running" if self.running else "ready")

    def toggle(self):
        self.set_enabled(not self.enabled)

    def set_enabled(self, on):
        if not IS_WIN or on == self.enabled:
            return
        self.enabled = on
        if on:
            self._stop = threading.Event()                  # у каждого запуска свой флаг остановки
            threading.Thread(target=self._loop, args=(self._stop,), name="MacroEngine", daemon=True).start()
        else:
            self._stop.set()
        self.state_changed.emit()

    def shutdown(self):
        self.enabled = False
        self._stop.set()

    # ── ввод ──
    @staticmethod
    def _send(item):
        _user32.SendInput(1, ctypes.byref(item), ctypes.sizeof(INPUT))

    # кнопка мыши -> (флаг нажатия, флаг отпускания, mouseData)
    _MOUSE = {0x01: (0x0002, 0x0004, 0), 0x02: (0x0008, 0x0010, 0), 0x04: (0x0020, 0x0040, 0),
              0x05: (0x0080, 0x0100, 1), 0x06: (0x0080, 0x0100, 2)}

    def _mouse(self, vk, down, held):
        dn, up, data = self._MOUSE[vk]
        item = INPUT(type=0)
        item.u.mi.dwFlags = dn if down else up
        item.u.mi.mouseData = data
        self._send(item)
        (held.add if down else held.discard)(("m", vk))

    def _key(self, vk, down, held):
        if vk in self._MOUSE:                                # любая кнопка мыши — как обычная клавиша
            return self._mouse(vk, down, held)
        scan = _user32.MapVirtualKeyW(vk, 0)
        item = INPUT(type=1)
        item.u.ki.wVk = 0 if scan else vk
        item.u.ki.wScan = scan
        item.u.ki.dwFlags = ((0x0008 if scan else 0) | (0x0001 if vk in MACRO_EXTENDED else 0)
                             | (0 if down else 0x0002))      # SCANCODE / EXTENDEDKEY / KEYUP
        self._send(item)
        (held.add if down else held.discard)(("k", vk))

    def _btn(self, down, held):                              # левая кнопка: клики подтверждения в игре
        self._mouse(0x01, down, held)

    def _release(self, held):
        for kind, vk in list(held):
            self._key(vk, False, held) if kind == "k" else self._mouse(vk, False, held)

    @staticmethod
    def _own_window_active():
        pid = wintypes.DWORD(0)
        _user32.GetWindowThreadProcessId(_user32.GetForegroundWindow(), ctypes.byref(pid))
        return pid.value == os.getpid()                     # нажатия в меню самой программы макрос не запускают

    # ── сценарии ──
    # Клавиша редакта (macro_key1) нажимается самим игроком, макрос её не перехватывает. В Fortnite включено «Auto Confirm
    # Edits: Edit»: правка подтверждается, когда клавиша редакта отпущена. Поэтому макрос выбирает клетки кликом, а при
    # Hold repeat сам «отпускает» и снова нажимает клавишу редакта, пока игрок физически держит её.
    def _down(self, vk):                                     # клавиша зажата игроком (события макроса не считаются)
        ph = self._phys
        return ph.down(vk) if ph and ph.vk == vk else bool(_user32.GetAsyncKeyState(vk) & 0x8000)

    def _sync_phys(self, vk):                                # хуки нужны только для Hold repeat; в остальных режимах их нет
        want = vk if (vk and self.cfg["macro_repeat"] and self.cfg["macro_mode"] != "drag") else 0
        if want == self._phys_want:
            return
        self._phys_want = want
        if self._phys:
            self._phys.stop()
            self._phys = None
        if want:
            ph = _PhysInput(want)
            self._phys = ph if ph.start() else None          # без хука Hold repeat не работает, остальное — как обычно

    def _play(self, stop, vk1, held):
        c = self.cfg
        mode = c["macro_mode"]
        d, h, start = c["macro_delay"] / 1000.0, c["macro_hold"] / 1000.0, c["macro_drag"] / 1000.0
        repeat = bool(c["macro_repeat"]) and mode != "drag" and self._phys is not None

        def wait(t):
            _precise_wait(stop, t)

        def edit_down():
            return self._down(vk1)

        def click():
            self._btn(True, held)
            wait(h)
            self._btn(False, held)

        def select():                                        # выбрать клетку под прицелом, пока редакт открыт
            wait(d)
            if not edit_down():                              # клавишу уже отпустили — редакт закрыт, клик был бы выстрелом
                return False
            click()
            return True

        def finish():                                        # подтвердить редакт; False — сценарий закончен
            if not repeat:                                   # игрок отпускает клавишу сам
                end = time.perf_counter() + 3.0
                while edit_down():
                    if stop.is_set() or time.perf_counter() > end:
                        return False
                    time.sleep(0.0005)
                return True
            self._key(vk1, False, held)                      # Hold repeat: подтверждаем сами, игрок продолжает держать
            wait(d)
            return True

        def reopen():                                        # Hold repeat: снова открыть редакт, если игрок всё ещё держит
            if not edit_down():
                return False
            self._key(vk1, True, held)
            if not edit_down():                              # отпустил ровно в этот момент — не оставляем клавишу «зажатой»
                self._key(vk1, False, held)
                return False
            return True

        try:
            if mode == "drag":                               # Drag Edit: пока зажат редакт, зажата и мышь — выделение протяжкой
                wait(start)
                if not edit_down():
                    return
                self._btn(True, held)
                while edit_down() and not stop.is_set():
                    time.sleep(0)                            # без сна: ЛКМ отпускается сразу вслед за клавишей редакта
                self._btn(False, held)                       # отпустили редакт — правка подтвердилась сама
                return
            while not stop.is_set():
                if mode == "build":                          # Auto Build: выбор клетки под прицелом и подтверждение
                    if not select():
                        return
                    if not repeat:
                        return
                    if not finish() or not reopen():         # следующий конус под прицелом
                        return
                elif mode == "edit":                         # Double Edit: сначала конус, затем пол под ним
                    if not select() or not finish():
                        return
                    if repeat:
                        if not reopen():
                            return
                    else:
                        wait(d)                              # пауза, пока применится первый редакт
                        self._key(vk1, True, held)           # 2-й редакт: макрос сам нажимает клавишу редакта
                    wait(d)
                    click()
                    self._key(vk1, False, held)              # отпускание — подтверждение второго редакта
                    if not repeat:
                        return
                    wait(d)
                    if not reopen():
                        return
                else:                                        # Shotgun: выбор клетки, подтверждение, затем один выстрел
                    if not select() or not finish():
                        return
                    wait(d)
                    click()
                    if not repeat:
                        return
                    wait(d)
                    if not reopen():
                        return
        except _MacroStop:
            pass

    def _loop(self, stop):
        _winmm.timeBeginPeriod(1)
        held, was = set(), False
        self._phys, self._phys_want = None, 0
        try:
            _kernel32_thread_priority()
            while not stop.is_set():
                vk = macro_vk(self.cfg["macro_key1"])
                self._sync_phys(vk)
                down = bool(vk) and self._down(vk)
                if down and not was and not self._own_window_active():
                    self.running = True
                    self.state_changed.emit()
                    try:
                        self._play(stop, vk, held)
                    finally:
                        self._release(held)
                        self.running = False
                        self.state_changed.emit()
                    down = self._down(vk)                                # повтор только после отпускания клавиши
                was = down
                stop.wait(0.001)
        except Exception:
            try:
                with open(LOG_PATH, "a", encoding="utf-8") as f:
                    f.write("MacroEngine:\n" + traceback.format_exc())
            except OSError:
                pass
            self.enabled = False
            self.state_changed.emit()
        finally:
            try:
                self._release(held)
            except Exception:
                pass
            if self._phys:
                self._phys.stop()
            self._phys, self._phys_want = None, 0
            _winmm.timeEndPeriod(1)


# ───────────────────────────── Геометрия прицела ─────────────────────────────
def cells_path(cells, cp, cx, cy, dpr, scale=1.0, gap=0.0):
    """Свой прицел: клетки сетки GRID × GRID вокруг центра. scale — размер (Size), gap — разведение
    четвертей от центра (Center gap); края клеток привязаны к физическим пикселям — линии остаются чёткими."""
    cp = cp * scale
    cp = min(cp, max(0.5, (158.0 - gap) / (GRID / 2 + 0.5)))    # прицел не выходит за окно оверлея
    snap = lambda v: round(v * dpr) / dpr
    mid = GRID // 2
    path = QPainterPath()
    path.setFillRule(Qt.WindingFill)
    rows = {}
    for i in cells:
        rows.setdefault(i // GRID, []).append(i % GRID)
    for gy, xs in rows.items():
        xs.sort()
        dy = (gy > mid) - (gy < mid)
        ytop = cy + (gy - mid - 0.5) * cp + dy * gap
        y0, y1 = snap(ytop), snap(ytop + cp)
        runs, start = [], xs[0]
        prev = start
        for gx in xs[1:] + [None]:
            if gx is not None and gx == prev + 1:
                prev = gx
                continue
            runs.append((start, prev))
            if gx is not None:
                start = prev = gx
        for a_, b_ in runs:
            parts = []                                          # режем по центральной колонке: левая/правая части едут в разные стороны
            if a_ < mid:
                parts.append((a_, min(b_, mid - 1), -1))
            if a_ <= mid <= b_:
                parts.append((mid, mid, 0))
            if b_ > mid:
                parts.append((max(a_, mid + 1), b_, 1))
            for p0, p1, dx in parts:
                xl = cx + (p0 - mid - 0.5) * cp + dx * gap
                xr = cx + (p1 - mid + 0.5) * cp + dx * gap
                path.addRect(QRectF(snap(xl), y0, snap(xr) - snap(xl), y1 - y0))
    return path


def build_path(c, cx, cy, dpr):
    """Единый контур прицела (объединённые фигуры — без двойной прозрачности на перекрытиях)."""
    shape, size, t, gap = c["shape"], c["size"], c["thickness"], c["gap"]
    if shape == "custom":
        return cells_path(c["cells"], c["cell_px"], cx, cy, dpr, c["size"] / 16.0, c["gap"])
    half = size / 2
    if shape == "thin":
        t, gap = max(1.0, t / 2), 0
    # Нечётная толщина в физических пикселях → сдвиг на полпикселя: линии остаются чёткими.
    if shape in ("cross", "thin", "target") and round(t * dpr) % 2 == 1:
        cx += 0.5 / dpr
        cy += 0.5 / dpr

    pieces = []

    def rect(x, y, w, h):
        p = QPainterPath()
        p.addRect(QRectF(x, y, w, h))
        pieces.append(p)

    def ring(r_out):
        p = QPainterPath()
        p.addEllipse(QPointF(cx, cy), r_out, r_out)
        if r_out - t > 0:
            hole = QPainterPath()
            hole.addEllipse(QPointF(cx, cy), r_out - t, r_out - t)
            p = p.subtracted(hole)
        pieces.append(p)

    def arms():
        if half > gap:
            n = half - gap
            rect(cx + gap, cy - t / 2, n, t)
            rect(cx - half, cy - t / 2, n, t)
            rect(cx - t / 2, cy + gap, t, n)
            rect(cx - t / 2, cy - half, t, n)

    if shape in ("cross", "thin"):
        arms()
    elif shape == "target":
        ring(half * 0.62)
        arms()
    elif shape == "circle":
        ring(half)
    else:  # dot
        r = max(1.0, size / 4)
        p = QPainterPath()
        p.addEllipse(QPointF(cx, cy), r, r)
        pieces.append(p)

    if c["center_dot"] and shape in ("cross", "circle", "target"):
        r = max(1.0, t * 0.75)
        p = QPainterPath()
        p.addEllipse(QPointF(cx, cy), r, r)
        pieces.append(p)

    result = QPainterPath()
    for piece in pieces:
        result = result.united(piece)
    return result


_SHAPE_CELLS_CACHE = {}


def shape_cells(c):
    """Клетки сетки «Draw your own» для текущего прицела и размер клетки (px).
    Своя форма отдаётся как есть; готовые формы (Classic, Ring, Target…) растеризуются в сетку GRID × GRID."""
    if c["shape"] == "custom":
        return list(c["cells"]), c["cell_px"]
    key = tuple(c[k] for k in ("shape", "size", "thickness", "gap", "center_dot"))
    hit = _SHAPE_CELLS_CACHE.get(key)
    if hit is not None:
        return hit
    path = build_path(c, 0.0, 0.0, 1e6)
    b = path.boundingRect()
    half = max(abs(b.left()), abs(b.right()), abs(b.top()), abs(b.bottom()), 0.5)
    u = max(1.0, half / (GRID // 2 + 0.3))                         # px на клетку: прицел целиком помещается в сетку
    shift = 0.0
    if c["shape"] in ("cross", "thin"):                             # чётная толщина лежит на границе клеток
        t = max(1.0, c["thickness"] / 2) if c["shape"] == "thin" else c["thickness"]
        if round(t / u) % 2 == 0:
            shift = 0.5 * u
    S = 6
    img = QImage(GRID * S, GRID * S, QImage.Format_ARGB32)
    img.fill(0)
    q = QPainter(img)
    q.setRenderHint(QPainter.Antialiasing, True)
    q.scale(S / u, S / u)
    q.translate(GRID * u / 2 + shift, GRID * u / 2 + shift)
    q.setPen(Qt.NoPen)
    q.setBrush(QColor(255, 255, 255))
    q.drawPath(path)
    q.end()
    cells = []
    for gy in range(GRID):
        for gx in range(GRID):
            cov = sum(img.pixel(gx * S + i, gy * S + j) >> 24 for i in range(S) for j in range(S)) / (255.0 * S * S)
            if cov >= 0.5:
                cells.append(gy * GRID + gx)
    result = (cells, max(1, min(8, int(round(u)))))
    _SHAPE_CELLS_CACHE[key] = result
    return result


def crosshair_color(cfg):
    color = QColor(cfg["color"])
    color.setAlphaF(cfg["opacity"] / 100)
    return color


def paint_crosshair(p, path, cfg, outline_w):
    """Заливка прицела; при включённой обводке — тёмный контур снаружи."""
    p.setPen(Qt.NoPen)
    if cfg["outline"]:
        stroker = QPainterPathStroker()
        stroker.setWidth(outline_w * 2)
        p.setBrush(QColor(0, 0, 0, int(230 * cfg["opacity"] / 100)))
        p.drawPath(stroker.createStroke(path).subtracted(path))
    p.setBrush(crosshair_color(cfg))
    p.drawPath(path)


# ───────────────────────────── Оверлей ─────────────────────────────
class Overlay(QWidget):
    SIZE = 320  # фиксированный размер окна (больше максимального прицела) — окно не двигается

    def __init__(self, cfg: Config):
        super().__init__(None,
                         Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint | Qt.Tool |
                         Qt.WindowTransparentForInput | Qt.WindowDoesNotAcceptFocus)
        self.cfg = cfg
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setAttribute(Qt.WA_ShowWithoutActivating, True)
        self.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.setFocusPolicy(Qt.NoFocus)
        self.setFixedSize(self.SIZE, self.SIZE)
        cfg.changed.connect(self.update)

        self._top_timer = QTimer(self)
        self._top_timer.setInterval(1000)
        self._top_timer.timeout.connect(lambda: self.isVisible() and native_topmost(int(self.winId())))
        self._top_timer.start()

        app = QApplication.instance()
        app.primaryScreenChanged.connect(lambda *_: self.recenter())
        app.screenAdded.connect(lambda *_: self.recenter())
        app.screenRemoved.connect(lambda *_: self.recenter())
        self._watched = None
        self._watch_screen()

    def _watch_screen(self):
        screen = QApplication.primaryScreen()
        if screen is self._watched:
            return
        self._watched = screen
        screen.geometryChanged.connect(lambda *_: self.recenter())
        screen.logicalDotsPerInchChanged.connect(lambda *_: self.recenter())

    def recenter(self):
        """Строго центр основного экрана (в логических координатах Qt, учитывает DPI)."""
        self._watch_screen()
        screen = QApplication.primaryScreen()
        geo = screen.geometry()
        handle = self.windowHandle()
        if handle is not None and handle.screen() is not screen:
            handle.setScreen(screen)
        x = geo.x() + (geo.width() - self.SIZE) // 2
        y = geo.y() + (geo.height() - self.SIZE) // 2
        self.setGeometry(QRect(x, y, self.SIZE, self.SIZE))
        self.update()

    def showEvent(self, event):
        super().showEvent(event)
        hwnd = int(self.winId())
        native_click_through(hwnd)
        native_topmost(hwnd)
        self.recenter()

    def paintEvent(self, _event):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)
        paint_crosshair(p, build_path(self.cfg, self.SIZE / 2, self.SIZE / 2, self.devicePixelRatioF()), self.cfg, 1.0)


# ───────────────────────────── Окно-лупа ─────────────────────────────
class FrameGrabber(QThread):
    """Фоновый захват центра экрана (GDI, ~70 кадров/с). Главный поток только рисует готовый кадр,
    поэтому окно-лупа не «залипает» и не тормозит остальной интерфейс."""

    def __init__(self):
        super().__init__()
        self.active, self.running = False, True
        self.src = (100, 100)               # размер области в физических пикселях
        self.latest, self.seq = None, 0
        self.lock = threading.Lock()
        self._dc = self._bmp = self._old = self._bits = None
        self._size = (0, 0)

    def set_source(self, w, h):
        self.src = (max(1, int(w)), max(1, int(h)))

    def _ensure(self, w, h):
        if self._dc and self._size == (w, h):
            return True
        self._free()
        hdc = _user32.GetDC(None)
        mem = _gdi32.CreateCompatibleDC(hdc)
        bmi = BITMAPINFO()
        bmi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bmi.bmiHeader.biWidth, bmi.bmiHeader.biHeight = w, -h          # сверху вниз
        bmi.bmiHeader.biPlanes, bmi.bmiHeader.biBitCount, bmi.bmiHeader.biCompression = 1, 32, 0
        bits = ctypes.c_void_p()
        bmp = _gdi32.CreateDIBSection(hdc, ctypes.byref(bmi), 0, ctypes.byref(bits), None, 0)
        _user32.ReleaseDC(None, hdc)
        if not bmp or not bits.value:
            _gdi32.DeleteDC(mem)
            return False
        self._old = _gdi32.SelectObject(mem, bmp)
        self._dc, self._bmp, self._bits, self._size = mem, bmp, bits, (w, h)
        return True

    def _free(self):
        if self._dc:
            _gdi32.SelectObject(self._dc, self._old)
            _gdi32.DeleteObject(self._bmp)
            _gdi32.DeleteDC(self._dc)
        self._dc = self._bmp = self._old = self._bits = None
        self._size = (0, 0)

    def capture_once(self):
        """Один кадр: строго центр основного экрана. Безопасно вызывать из любого потока."""
        if not IS_WIN:
            return None
        with self.lock:
            sw, sh = _user32.GetSystemMetrics(0), _user32.GetSystemMetrics(1)
            w, h = min(self.src[0], sw), min(self.src[1], sh)
            if sw <= 0 or sh <= 0 or not self._ensure(w, h):
                return None
            hdc = _user32.GetDC(None)
            ok = _gdi32.BitBlt(self._dc, 0, 0, w, h, hdc, (sw - w) // 2, (sh - h) // 2, SRCCOPY | CAPTUREBLT)
            _user32.ReleaseDC(None, hdc)
            if not ok:
                return None
            data = ctypes.string_at(self._bits.value, w * h * 4)
            return QImage(data, w, h, w * 4, QImage.Format_RGB32).copy()

    def run(self):
        while self.running:
            t0 = time.perf_counter()
            if self.active:
                img = self.capture_once()
                if img is not None:
                    self.latest = img
                    self.seq += 1
                time.sleep(max(0.001, 1 / 70.0 - (time.perf_counter() - t0)))
            else:
                time.sleep(0.03)
        with self.lock:
            self._free()

    def stop(self):
        self.running = False
        self.wait(800)


class ZoomWindow(QWidget):
    """Окно-лупа: показывает центр экрана с увеличением 2× / 4× / 8× / 16×.
    Его можно двигать, менять размер (края и углы), переключать зум кнопками или колесом мыши."""
    BAR = 24

    def __init__(self, cfg):
        super().__init__(None, Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint | Qt.Tool | Qt.WindowDoesNotAcceptFocus)
        self.cfg = cfg
        self.setAttribute(Qt.WA_ShowWithoutActivating, True)
        self.setAttribute(Qt.WA_OpaquePaintEvent, True)     # непрозрачное окно рисуется заметно быстрее
        self.setMouseTracking(True)
        self.setMinimumSize(150, 120)
        self.img, self.inside, self.bar_a, self._n, self._seq = None, False, 0.55, 0, -1
        self.grabber = FrameGrabber()
        self.grabber.start()
        self.timer = QTimer(self)
        self.timer.setTimerType(Qt.PreciseTimer)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)
        self.save_timer = QTimer(self)
        self.save_timer.setSingleShot(True)
        self.save_timer.setInterval(400)
        self.save_timer.timeout.connect(self._save_geometry)
        self._restore_geometry()
        self._save_geometry()
        cfg.changed.connect(self._on_cfg)

    def shutdown(self):
        self.timer.stop()
        self.grabber.stop()

    # ── положение ──
    def _restore_geometry(self):
        c = self.cfg
        w, h, x, y = c["zoom_w"], c["zoom_h"], c["zoom_x"], c["zoom_y"]
        screens = [s.geometry() for s in QApplication.screens()]
        ok = x != ZOOM_AUTO and y != ZOOM_AUTO and any(g.contains(x + 40, y + 20) for g in screens)
        if not ok:
            g = QApplication.primaryScreen().geometry()
            x, y = g.x() + (g.width() - w) // 2, g.y() + 70
        self.setGeometry(x, y, w, h)

    def _save_geometry(self):
        g = self.geometry()
        self.cfg.set_many(zoom_x=g.x(), zoom_y=g.y(), zoom_w=g.width(), zoom_h=g.height())

    def _sync_source(self):
        z = self.cfg["zoom_level"]
        dpr = self.devicePixelRatioF()
        self.grabber.set_source(self.width() * dpr / z, self.height() * dpr / z)

    def _on_cfg(self):
        if not self.cfg["zoom_enabled"] and self.isVisible():
            self.hide()
        if self.cfg["zoom_x"] == ZOOM_AUTO:             # кнопка «Reset position»
            self._restore_geometry()
            self._save_geometry()
        self._sync_source()
        self.update()

    def moveEvent(self, e):
        super().moveEvent(e)
        self.save_timer.start()

    def resizeEvent(self, e):
        super().resizeEvent(e)
        path = QPainterPath()
        path.addRoundedRect(QRectF(self.rect()), 10, 10)
        self.setMask(QRegion(path.toFillPolygon().toPolygon()))
        self._sync_source()
        self.save_timer.start()

    # ── показ / скрытие ──
    def toggle(self):
        if self.isVisible():
            self.hide()
        elif self.cfg["zoom_enabled"]:
            self.show()

    def showEvent(self, e):
        super().showEvent(e)
        hwnd = int(self.winId())
        native_no_activate(hwnd)
        native_set_capture_excluded(hwnd, True)       # лупа не снимает сама себя (Windows 10 2004+)
        native_topmost(hwnd)
        self._sync_source()
        first = self.grabber.capture_once()           # первый кадр готов ещё до появления — без задержки
        if first is not None:
            self.img = first
        self.grabber.active = True
        self.timer.start()

    def hideEvent(self, e):
        self.grabber.active = False
        self.timer.stop()
        super().hideEvent(e)

    def enterEvent(self, e):
        self.inside = True
        super().enterEvent(e)

    def leaveEvent(self, e):
        self.inside = False
        super().leaveEvent(e)

    # ── кадры ──
    def _tick(self):
        g = self.grabber
        if IS_WIN:
            if g.seq != self._seq and g.latest is not None:
                self._seq, self.img = g.seq, g.latest
                self.update()
        else:                                          # запасной путь для других ОС
            screen = QApplication.primaryScreen()
            geo = screen.geometry()
            z = self.cfg["zoom_level"]
            cw, ch = max(1, self.width() // z), max(1, self.height() // z)
            self.img = screen.grabWindow(0, (geo.width() - cw) // 2, (geo.height() - ch) // 2, cw, ch).toImage()
            self.update()
        target = 1.0 if self.inside else 0.55
        if abs(target - self.bar_a) > 0.01:
            self.bar_a += (target - self.bar_a) * 0.25
            self.update()
        self._n += 1
        if self._n % 60 == 0:
            native_topmost(int(self.winId()))

    # ── отрисовка ──
    def chip_rect(self, i):
        return QRectF(9 + i * 34, 5, 30, 15)

    def close_rect(self):
        return QRectF(self.width() - 25, 4, 17, 17)

    def paintEvent(self, _e):
        p = QPainter(self)
        r = QRectF(self.rect())
        p.fillRect(r, QColor(8, 8, 10))
        if self.img is not None:
            p.setRenderHint(QPainter.SmoothPixmapTransform, bool(self.cfg["zoom_smooth"]))
            p.drawImage(r, self.img)
        p.setRenderHint(QPainter.Antialiasing)
        a = self.bar_a
        p.fillRect(QRectF(0, 0, r.width(), self.BAR), QColor(8, 8, 10, int(185 * a)))
        z = self.cfg["zoom_level"]
        p.setFont(ui_font(11, 63))
        for i, lvl in enumerate(ZOOM_LEVELS):
            cr, on = self.chip_rect(i), lvl == z
            p.setPen(Qt.NoPen)
            p.setBrush(fade(T["accent"], a) if on else QColor(255, 255, 255, int(30 * a)))
            p.drawRoundedRect(cr, 6, 6)
            p.setPen(fade(T["on_accent"] if on else QColor("#ffffff"), max(a, 0.65)))
            p.drawText(cr, Qt.AlignCenter, f"{lvl}×")
        c = self.close_rect().center()
        p.setPen(QPen(QColor(255, 255, 255, int(255 * max(a, 0.6))), 1.6, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(QPointF(c.x() - 4, c.y() - 4), QPointF(c.x() + 4, c.y() + 4))
        p.drawLine(QPointF(c.x() + 4, c.y() - 4), QPointF(c.x() - 4, c.y() + 4))
        p.setBrush(Qt.NoBrush)
        p.setPen(QPen(fade(T["accent"], 0.9), 1.8))
        p.drawRoundedRect(r.adjusted(1, 1, -1, -1), 10, 10)
        p.setPen(QPen(fade(T["accent_lt"], 0.9), 1.4, Qt.SolidLine, Qt.RoundCap))   # уголок изменения размера
        for k in (6, 11):
            p.drawLine(QPointF(r.right() - 4, r.bottom() - k), QPointF(r.right() - k, r.bottom() - 4))

    # ── мышь ──
    def _edges(self, pos):
        m, e = 7, Qt.Edges()
        if pos.x() <= m:
            e |= Qt.LeftEdge
        if pos.x() >= self.width() - m:
            e |= Qt.RightEdge
        if pos.y() <= m:
            e |= Qt.TopEdge
        if pos.y() >= self.height() - m:
            e |= Qt.BottomEdge
        return e

    def _over_control(self, pos):
        return self.close_rect().contains(QPointF(pos)) or any(self.chip_rect(i).contains(QPointF(pos)) for i in range(len(ZOOM_LEVELS)))

    def mouseMoveEvent(self, e):
        pos = e.pos()
        if self._over_control(pos):
            self.setCursor(Qt.PointingHandCursor)
            return
        ed = self._edges(pos)
        left, right, top, bottom = (bool(ed & Qt.LeftEdge), bool(ed & Qt.RightEdge),
                                    bool(ed & Qt.TopEdge), bool(ed & Qt.BottomEdge))
        if (left and top) or (right and bottom):
            self.setCursor(Qt.SizeFDiagCursor)
        elif (right and top) or (left and bottom):
            self.setCursor(Qt.SizeBDiagCursor)
        elif left or right:
            self.setCursor(Qt.SizeHorCursor)
        elif top or bottom:
            self.setCursor(Qt.SizeVerCursor)
        else:
            self.setCursor(Qt.SizeAllCursor)

    def mousePressEvent(self, e):
        if e.button() != Qt.LeftButton:
            return
        pos = e.pos()
        if self.close_rect().contains(QPointF(pos)):
            self.hide()
            return
        for i, lvl in enumerate(ZOOM_LEVELS):
            if self.chip_rect(i).contains(QPointF(pos)):
                self.cfg.set("zoom_level", lvl)
                return
        handle, ed = self.windowHandle(), self._edges(pos)
        if handle is None:
            return
        if ed and hasattr(handle, "startSystemResize"):
            handle.startSystemResize(ed)
        elif hasattr(handle, "startSystemMove"):
            handle.startSystemMove()

    def wheelEvent(self, e):
        i = ZOOM_LEVELS.index(self.cfg["zoom_level"]) + (1 if e.angleDelta().y() > 0 else -1)
        self.cfg.set("zoom_level", ZOOM_LEVELS[max(0, min(len(ZOOM_LEVELS) - 1, i))])


# ───────────────────────────── Motion Blur ─────────────────────────────
# Метод: смешивание последних кадров (frame blending) на видеокарте.
#   1. Фоновый поток снимает основной экран (GDI) в переиспользуемые буферы с заданной частотой.
#   2. Окно-оверлей кладёт последние MB_FRAMES кадров в кольцо текстур (по одной загрузке на кадр).
#   3. Шейдер сравнивает соседние кадры: где картинка изменилась — рисует взвешенное среднее кадров,
#      где не менялась — пиксель полностью прозрачен, и игра видна напрямую.
# Окно оверлея исключено из захвата, поэтому рекурсии изображения нет. В процессы игр ничего не внедряется.
MB_FRAMES = 6                                            # сколько последних кадров участвует в смешивании
MB_PROC_W = 1280                                         # ширина рабочего кадра: шире — уменьшается при захвате
MB_MASK_W = 320                                          # ширина карты движения


def mb_weights(intensity, rate, n=MB_FRAMES):
    """Веса кадров от нового к старому, сумма = 1. Длина «выдержки» по времени почти не зависит от частоты."""
    w = [0.0] * MB_FRAMES
    n = max(1, min(MB_FRAMES, n))
    if intensity <= 0 or n == 1:
        w[0] = 1.0
        return w
    k = (0.25 + 0.70 * min(100, intensity) / 100.0) ** (60.0 / max(1, rate))
    raw = [k ** i for i in range(n)]
    total = sum(raw)
    for i in range(n):
        w[i] = raw[i] / total
    return w


def mb_log(text):
    try:
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\nMotion blur:\n" + text + "\n")
    except OSError:
        pass


class ScreenDib:
    """Память GDI, в которую Windows копирует кадр экрана. Создаётся и освобождается только потоком эффекта."""

    def __init__(self):
        self.dc = self.bmp = self.old = self.bits = None
        self.size = (0, 0)

    def ensure(self, w, h):
        if self.dc and self.size == (w, h):
            return True
        self.free()
        hdc = _user32.GetDC(None)
        if not hdc:
            return False
        mem = _gdi32.CreateCompatibleDC(hdc)
        bmi = BITMAPINFO()
        bmi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bmi.bmiHeader.biWidth, bmi.bmiHeader.biHeight = w, -h          # сверху вниз
        bmi.bmiHeader.biPlanes, bmi.bmiHeader.biBitCount, bmi.bmiHeader.biCompression = 1, 32, 0
        bits = ctypes.c_void_p()
        bmp = _gdi32.CreateDIBSection(hdc, ctypes.byref(bmi), 0, ctypes.byref(bits), None, 0)
        _user32.ReleaseDC(None, hdc)
        if not mem or not bmp or not bits.value:
            if bmp:
                _gdi32.DeleteObject(bmp)
            if mem:
                _gdi32.DeleteDC(mem)
            return False
        self.old = _gdi32.SelectObject(mem, bmp)
        _gdi32.SetStretchBltMode(mem, COLORONCOLOR)
        self.dc, self.bmp, self.bits, self.size = mem, bmp, bits, (w, h)
        return True

    def free(self):
        if self.dc:
            _gdi32.SelectObject(self.dc, self.old)
            _gdi32.DeleteObject(self.bmp)
            _gdi32.DeleteDC(self.dc)
        self.dc = self.bmp = self.old = self.bits = None
        self.size = (0, 0)

    @property
    def addr(self):
        return self.bits.value


class BlurWorker:
    """Весь эффект живёт в одном фоновом потоке на одно включение: захват экрана → смешивание последних кадров →
    готовый кадр с прозрачностью. Окну остаётся только нарисовать его. Все буферы создаются один раз и
    переиспользуются. stop() не ждёт: поток сам заканчивает кадр, освобождает память и завершается.

    Прозрачность считается по карте движения: |кадр − прошлый кадр| на уменьшенной копии, усиленная и
    с затуханием. Где движения нет — пиксель прозрачен, и игра видна напрямую."""

    def __init__(self, cfg, notify):
        self.cfg, self.notify = cfg, notify
        self.stop_ev = threading.Event()
        self.lock = threading.Lock()                         # короткая: только индексы готовых кадров
        self.use_lock = threading.Lock()                     # держится, пока окно рисует кадр или поток освобождает память
        self.dib = ScreenDib()
        self.finals, self.ring, self.tiny, self.size = [], [], [], (0, 0)
        self.head, self.have, self.th, self.dirty = -1, 0, 0, True
        self.latest, self.reading = -1, -1
        self.posted, self.ok, self.closed = False, True, False
        self.thread = threading.Thread(target=self._run, name="crosshair-motion-blur", daemon=True)

    def start(self):
        self.thread.start()

    def stop(self):
        self.stop_ev.set()

    def alive(self):
        return self.thread.is_alive()

    def join(self, timeout):
        if self.thread.is_alive():
            self.thread.join(timeout)

    # ── буферы ──
    def _alloc(self, w, h):
        fmt = QImage.Format_ARGB32_Premultiplied
        mw = min(MB_MASK_W, w)
        mh = max(8, int(round(h * mw / float(w))))
        with self.lock:
            self.latest = -1
        self.ring = [QImage(w, h, fmt) for _ in range(MB_FRAMES)]
        self.tiny = [QImage(mw, mh, fmt) for _ in range(2)]
        self.dif, self.tmp, self.mask = QImage(mw, mh, fmt), QImage(mw, mh, fmt), QImage(mw, mh, fmt)
        self.mask.fill(QColor(0, 0, 0))
        with self.use_lock:
            self.finals = [QImage(w, h, fmt) for _ in range(3)]
        self.size, self.head, self.have, self.th, self.dirty = (w, h), -1, 0, 0, True

    def _reset(self):
        self.have, self.dirty = 0, True
        if self.mask is not None:
            self.mask.fill(QColor(0, 0, 0))

    mask = None

    # ── один кадр ──
    def _free_slot(self):
        with self.lock:
            return next(i for i in range(3) if i != self.latest and i != self.reading)

    def _publish(self, k):
        with self.lock:
            self.latest = k
            need, self.posted = not self.posted, True        # в очереди окна — не больше одного уведомления
        if need:
            self.notify()

    def _process(self, addr, w, h):
        c = self.cfg
        view = QImage(sip.voidptr(addr, w * h * 4), w, h, w * 4, QImage.Format_RGB32)
        self.head = (self.head + 1) % MB_FRAMES
        p = QPainter(self.ring[self.head])
        p.setCompositionMode(QPainter.CompositionMode_Source)
        p.drawImage(0, 0, view)
        p.end()
        tiny = self.tiny[self.th]
        p = QPainter(tiny)
        p.setCompositionMode(QPainter.CompositionMode_Source)
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        p.drawImage(tiny.rect(), view)
        p.end()
        self.have = min(MB_FRAMES, self.have + 1)
        if self.have < 2:
            self.th ^= 1
            return self._clear_out()
        # карта движения: разница соседних кадров, усиление (чувствительность), затухание следа
        p = QPainter(self.dif)
        p.setCompositionMode(QPainter.CompositionMode_Source)
        p.drawImage(0, 0, tiny)
        p.setCompositionMode(QPainter.CompositionMode_Difference)
        p.drawImage(0, 0, self.tiny[self.th ^ 1])
        p.end()
        self.th ^= 1
        for _ in range(1 + int(round(4 * c["mb_sensitivity"] / 100.0))):      # усиление ×2 … ×32
            p = QPainter(self.tmp)
            p.setCompositionMode(QPainter.CompositionMode_Source)
            p.drawImage(0, 0, self.dif)
            p.end()
            p = QPainter(self.dif)
            p.setCompositionMode(QPainter.CompositionMode_Plus)
            p.drawImage(0, 0, self.tmp)
            p.end()
        keep = 0.3 + 0.65 * c["mb_fade"] / 100.0
        p = QPainter(self.mask)
        p.setCompositionMode(QPainter.CompositionMode_SourceOver)
        p.fillRect(self.mask.rect(), QColor(0, 0, 0, int(255 * (1.0 - keep))))
        p.setCompositionMode(QPainter.CompositionMode_Lighten)
        p.drawImage(0, 0, self.dif)
        p.end()
        gray = self.mask.convertToFormat(QImage.Format_Grayscale8)
        bpl = gray.bytesPerLine()
        data = gray.constBits().asstring(bpl * gray.height())
        if max(data) < 3:                                    # движения нет — окно остаётся прозрачным, работы нет
            return self._clear_out()
        k = self._free_slot()
        out = self.finals[k]
        ws = mb_weights(c["mb_intensity"], c["mb_fps"], self.have)
        p = QPainter(out)
        p.setCompositionMode(QPainter.CompositionMode_Source)
        p.drawImage(0, 0, self.ring[self.head])
        p.setCompositionMode(QPainter.CompositionMode_SourceOver)
        acc = ws[0]
        for i in range(1, self.have):                        # среднее кадров: каждый следующий — с долей от суммы
            acc += ws[i]
            p.setOpacity(ws[i] / acc)
            p.drawImage(0, 0, self.ring[(self.head - i) % MB_FRAMES])
        p.setOpacity(1.0)
        alpha = QImage(data, gray.width(), gray.height(), bpl, QImage.Format_Alpha8)
        alpha = alpha.convertToFormat(QImage.Format_ARGB32_Premultiplied)
        p.setCompositionMode(QPainter.CompositionMode_DestinationIn)     # прозрачность = карта движения
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        p.drawImage(out.rect(), alpha)
        p.end()
        self.dirty = True
        self._publish(k)

    def _clear_out(self):
        """Один раз после движения (и после сброса) выдаём полностью прозрачный кадр."""
        if self.dirty:
            k = self._free_slot()
            self.finals[k].fill(Qt.transparent)
            self.dirty = False
            self._publish(k)

    def _grab(self):
        sw, sh = _user32.GetSystemMetrics(0), _user32.GetSystemMetrics(1)
        if sw < 64 or sh < 64:
            return False
        scale = min(1.0, MB_PROC_W / float(sw))
        w, h = max(16, int(sw * scale)), max(16, int(sh * scale))
        d = self.dib
        if not d.ensure(w, h):
            return False
        hdc = _user32.GetDC(None)
        if not hdc:
            return False
        if (w, h) == (sw, sh):
            ok = _gdi32.BitBlt(d.dc, 0, 0, w, h, hdc, 0, 0, SRCCOPY | CAPTUREBLT)
        else:
            ok = _gdi32.StretchBlt(d.dc, 0, 0, w, h, hdc, 0, 0, sw, sh, SRCCOPY | CAPTUREBLT)
        _user32.ReleaseDC(None, hdc)
        if not ok:
            return False
        if self.size != (w, h):                              # первый кадр или смена разрешения
            self._alloc(w, h)
        self._process(d.addr, w, h)
        return True

    def _run(self):
        fine = False
        try:
            if IS_WIN:
                _winmm.timeBeginPeriod(1)                    # точный сон потока (иначе шаг ~15 мс)
                fine = True
            fails, logged = 0, False
            while not self.stop_ev.is_set():
                t0 = time.perf_counter()
                try:
                    ok = self._grab()
                except Exception:
                    ok = False
                    if not logged:
                        logged = True
                        mb_log(traceback.format_exc())
                if ok:
                    fails = 0
                    if not self.ok:
                        self.ok = True
                        self._reset()
                        self.notify()
                    wait = 1.0 / max(1, self.cfg["mb_fps"]) - (time.perf_counter() - t0)
                else:
                    fails += 1
                    if fails == 3 and self.ok:               # экран заблокирован, смена режима и т. п.
                        self.ok = False
                        self.notify()                        # окно очистится и не оставит устаревший кадр
                    wait = 0.1 if fails < 3 else 0.5         # потерю захвата замечаем быстро, дальше пробуем редко
                self.stop_ev.wait(max(0.001, wait))
        finally:
            with self.use_lock:                              # пока окно рисует кадр, память не освобождаем
                self.closed = True
                self.finals = []
            self.ring, self.tiny, self.mask, self.dif, self.tmp = [], [], None, None, None
            self.dib.free()
            if fine:
                _winmm.timeEndPeriod(1)

    def paint(self, fn):
        """Вызывает fn(кадр) с последним готовым кадром. Возвращает True, если кадр есть."""
        with self.use_lock:
            with self.lock:
                k = self.latest
                if self.closed or k < 0 or k >= len(self.finals):
                    return False
                self.reading = k
            try:
                fn(self.finals[k])
                return True
            finally:
                with self.lock:
                    self.reading = -1


class BlurWindow(QWidget):
    """Окно на весь экран: прозрачное, пропускает мышь, исключено из захвата. Просто рисует готовый кадр —
    это тот же вид окна, что у прицела и лупы."""

    def __init__(self, ctl):
        super().__init__(None, Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint | Qt.Tool |
                         Qt.WindowTransparentForInput | Qt.WindowDoesNotAcceptFocus)
        self.ctl = ctl
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setAttribute(Qt.WA_ShowWithoutActivating, True)
        self.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.setFocusPolicy(Qt.NoFocus)

    def prepare(self):
        """Создаёт окно и исключает его из захвата — без этого эффект снимал бы сам себя."""
        hwnd = int(self.winId())
        native_click_through(hwnd)
        return native_set_capture_excluded(hwnd, True)

    def place(self):
        screen = QApplication.primaryScreen()
        handle = self.windowHandle()
        if handle is not None and handle.screen() is not screen:
            handle.setScreen(screen)
        if self.geometry() != screen.geometry():
            self.setGeometry(screen.geometry())

    def paintEvent(self, _event):
        t0 = time.perf_counter()
        cap = self.ctl.cap
        ok = cap is not None and cap.ok
        p = QPainter(self)
        p.setCompositionMode(QPainter.CompositionMode_Source)
        drawn = False
        if ok:
            p.setRenderHint(QPainter.SmoothPixmapTransform, True)
            drawn = cap.paint(lambda img: p.drawImage(self.rect(), img))
        if not drawn:
            p.fillRect(self.rect(), Qt.transparent)
        p.end()
        self.ctl.note_paint(ok, time.perf_counter() - t0)


class MotionBlur(QObject):
    """Связывает настройки, поток эффекта и окно. Параметры читаются на лету — перезапуск не нужен.
    Эффект работает, только если включён переключатель и интенсивность больше нуля; иначе захвата нет вообще."""
    frame_posted = pyqtSignal()

    def __init__(self, cfg):
        super().__init__()
        self.cfg, self.others = cfg, ()
        self.cap = self.win = None
        self.stopping = []                                   # остановленные потоки: дожидаемся только при выходе
        self.state, self.failed = "off", False
        self.fps = self.ms = 0.0
        self._t_paint = 0.0
        self.frame_posted.connect(self._on_frame, Qt.QueuedConnection)
        cfg.changed.connect(self.sync)

    def sync(self):
        enabled = bool(self.cfg["mb_enabled"])
        if enabled and self.cfg["mb_intensity"] > 0:
            if self.cap is None and not self.failed:
                self.start()
            return
        self.failed = False                                  # после ошибки следующее включение пробует заново
        if self.cap is not None or self.state != "off":
            self.stop("paused" if enabled else "off")
        elif enabled:
            self.state = "paused"

    def start(self):
        if not IS_WIN:
            return self._fail("unsupported")
        try:
            if self.win is None:
                self.win = BlurWindow(self)
            if not self.win.prepare():                       # без исключения из захвата запускать нельзя
                return self._fail("unsupported")
            self.win.place()
            self.win.show()
            for o in self.others:                            # прицел и лупа остаются над размытием
                if o.isVisible():
                    native_topmost(int(o.winId()))
            self.state, self.fps, self.ms, self._t_paint = "starting", 0.0, 0.0, 0.0
            self.cap = BlurWorker(self.cfg, self.frame_posted.emit)
            self.cap.start()
        except Exception:
            mb_log(traceback.format_exc())
            self.stop("off")
            self._fail("error")

    def _fail(self, state):
        self.failed, self.state = True, state

    def stop(self, state="off"):
        cap, self.cap = self.cap, None
        if cap is not None:
            cap.stop()                                       # без ожидания: поток сам освободит память и завершится
            self.stopping = [c for c in self.stopping if c.alive()] + [cap]
        if self.win is not None:
            self.win.hide()
        self.state, self.fps, self.ms = state, 0.0, 0.0

    def shutdown(self):
        self.stop("off")
        for c in self.stopping:
            c.join(1.0)
        if self.win is not None:
            self.win.close()
            self.win = None

    def status(self):
        return self.state, self.cfg["mb_intensity"] / 100.0, self.fps, self.ms

    def _on_frame(self):
        cap, w = self.cap, self.win
        if cap is None or w is None:
            return
        with cap.lock:
            cap.posted = False                               # сначала сбрасываем флаг, потом рисуем
        w.place()
        w.update()

    def note_paint(self, ok, cost):
        """Вызывается окном после каждой отрисовки: статус и счётчики для страницы Motion Blur."""
        now = time.perf_counter()
        if self.cap is None:
            return
        if not ok:
            self.state = "error"
            self.fps = self.ms = 0.0
        else:
            self.state = "running"
            self.ms += (cost * 1000.0 - self.ms) * 0.1
            if self._t_paint:
                self.fps += (1.0 / max(1e-3, now - self._t_paint) - self.fps) * 0.1
        self._t_paint = now


class BlurPreview:
    """Предпросмотр на тестовой картинке: те же веса кадров и та же интенсивность, что и у настоящего эффекта."""
    W, H, PERIOD, PITCH, SCALE = 244, 104, 4.0, 36, 244 / 1920.0     # картинка = экран шириной 1920 px

    def __init__(self):
        self.t = self.pan = 0.0
        self.trail = [0.0] * MB_FRAMES                       # положения полос в последних кадрах, новый первым
        self.out = QImage(self.W, self.H, QImage.Format_RGB32)
        self.out.fill(0)

    @staticmethod
    def speed_at(t):
        """Резкий поворот, пауза, медленный поворот, пауза (экранных пикселей в секунду)."""
        if t < 0.55:
            return 6000.0 * math.sin(math.pi * t / 0.55) ** 2
        if 1.9 <= t < 2.7:
            return 500.0 * math.sin(math.pi * (t - 1.9) / 0.8) ** 2
        return 0.0

    def _draw_scene(self, p, pan):
        p.fillRect(0, 0, self.W, self.H, T["bg_mid"])
        stripe = fade(T["text"], 0.55)
        for i in range(-1, self.W // self.PITCH + 2):
            p.fillRect(QRectF(i * self.PITCH - pan, 0, 8, self.H), stripe)
        p.setPen(Qt.NoPen)
        p.setBrush(T["accent"])
        p.drawEllipse(QPointF(self.W / 2, self.H / 2), 15, 15)

    def advance(self, dt, c):
        dt = max(1e-3, min(dt, 0.05))
        self.t = (self.t + dt) % self.PERIOD
        self.pan = (self.pan + self.speed_at(self.t) * self.SCALE * dt) % (self.PITCH * 1000.0)
        self.trail = [self.pan] + self.trail[:-1]
        w = mb_weights(c["mb_intensity"], 60)
        p = QPainter(self.out)
        p.setRenderHint(QPainter.Antialiasing)
        acc = 0.0
        for i, pan in enumerate(self.trail):                 # среднее кадров: каждый следующий — с долей w[i] от суммы
            if w[i] <= 0.0:
                break
            acc += w[i]
            p.setOpacity(w[i] / acc)
            self._draw_scene(p, pan % self.PITCH)
        p.end()


# ───────────────────────────── Пипетка ─────────────────────────────
class ScreenPicker(QWidget):
    """Снимок экрана на весь экран, клик — выбор цвета, Esc — отмена."""
    picked = pyqtSignal(str)
    finished = pyqtSignal()

    def __init__(self, pixmap, screen):
        super().__init__(None, Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint | Qt.Tool)
        self.pm = pixmap
        self.img = pixmap.toImage()
        self.cursor_pos = QPoint(-1, -1)
        self.setCursor(Qt.CrossCursor)
        self.setMouseTracking(True)
        self.setGeometry(screen.geometry())

    def _pixel(self, pos):
        x = max(0, min(self.img.width() - 1, int(pos.x() * self.img.width() / max(1, self.width()))))
        y = max(0, min(self.img.height() - 1, int(pos.y() * self.img.height() / max(1, self.height()))))
        return x, y

    def paintEvent(self, _e):
        p = QPainter(self)
        p.drawPixmap(self.rect(), self.pm)
        if self.cursor_pos.x() < 0:
            return
        px, py = self._pixel(self.cursor_pos)
        color = QColor(self.img.pixel(px, py))
        box = 121
        bx, by = self.cursor_pos.x() + 22, self.cursor_pos.y() + 22
        if bx + box > self.width():
            bx = self.cursor_pos.x() - 22 - box
        if by + box + 26 > self.height():
            by = self.cursor_pos.y() - 22 - box - 26
        p.setRenderHint(QPainter.SmoothPixmapTransform, False)
        p.drawImage(QRectF(bx, by, box, box), self.img, QRectF(px - 5, py - 5, 11, 11))
        p.setBrush(Qt.NoBrush)
        p.setPen(QPen(QColor("#ffffff"), 2))
        p.drawRect(QRectF(bx, by, box, box))
        p.setPen(QPen(QColor("#000000"), 1))
        p.drawRect(QRectF(bx + 55, by + 55, 11, 11))
        label = QRectF(bx, by + box + 2, box, 22)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(0, 0, 0, 200))
        p.drawRoundedRect(label, 6, 6)
        p.setPen(QColor("#ffffff"))
        p.setFont(QFont("Consolas", 10))
        p.drawText(label, Qt.AlignCenter, color.name().upper())

    def mouseMoveEvent(self, e):
        self.cursor_pos = e.pos()
        self.update()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.picked.emit(QColor(self.img.pixel(*self._pixel(e.pos()))).name())
        self.close()

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self.close()

    def closeEvent(self, e):
        super().closeEvent(e)
        self.finished.emit()


# ───────────────────────────── Display: цвет экрана ─────────────────────────────
DISPLAY_MARK = Path.home() / ".crosshair_display_dirty"   # файл-метка: «цвет экрана изменён нами» (переживает вылет)
RAMP_KEYS = ("bright", "contrast", "gamma", "temp", "high", "shad", "blacks", "whites", "stint", "htint")


def dp_neutral(v):
    return all(v[k] == DP_DEFAULT[k] for k in DP_NAMES)


def dp_sat_factor(v):
    """Итоговая насыщенность: Saturation, умноженная на мягкую добавку от Vibrance (100 — без добавки)."""
    return max(0.0, v["sat"] / 100.0 * (1.0 + (v["vib"] - 100) / 100.0 * 0.35))


def dp_matrix(s):
    """Цветовая матрица 5×5 (по строкам: входной канал) для Magnification API: насыщенность s, яркость по Rec.709."""
    lum = (0.2126, 0.7152, 0.0722)
    m = [0.0] * 25
    for i in range(3):
        for j in range(3):
            m[i * 5 + j] = (1.0 - s) * lum[i] + (s if i == j else 0.0)
    m[18] = m[24] = 1.0
    return m


def dp_ramp(v):
    """Гамма-рампа 3×256 (значения 0..65535). Порядок: тона → контраст → яркость → гамма, затем температура и оттенки.
    Windows отклоняет рампы, сильно отходящие от прямой или немонотонные, поэтому значения ограничиваются."""
    temp = v["temp"] / 100.0
    gains = (1.0 + 0.18 * temp, 1.0, 1.0 - 0.18 * temp)          # тёплый — больше красного, меньше синего
    bright, contrast, inv_gamma = v["bright"] / 100.0, v["contrast"] / 100.0, 100.0 / v["gamma"]
    out = [[0] * 256 for _ in range(3)]
    run = [0, 0, 0]
    for i in range(256):
        x = i / 255.0
        w_black, w_white = (1 - x) ** 4, x ** 4
        w_shad, w_high = 6.75 * (1 - x) ** 2 * x, 6.75 * x ** 2 * (1 - x)
        t = x + 0.20 * (v["blacks"] * w_black + v["shad"] * w_shad + v["high"] * w_high + v["whites"] * w_white) / 100.0
        t = ((t - 0.5) * contrast + 0.5) * bright
        t = max(0.0, min(1.0, t)) ** inv_gamma
        tint = (v["stint"] * (1 - x) ** 2 + v["htint"] * x ** 2) / 100.0   # + — к пурпурному, − — к зелёному
        shift = (0.04 * tint, -0.08 * tint, 0.04 * tint)
        for c in range(3):
            y = max(0.0, min(1.0, t * gains[c] + shift[c]))
            ident = i * 257
            val = max(ident - 32000, min(ident + 32000, int(round(y * 65535))))
            run[c] = max(run[c], val)                                  # монотонность
            out[c][i] = run[c]
    return out


class DisplayFX(QObject):
    """Цвет экрана средствами Windows, без внедрения в игры и без драйверов: насыщенность и Vibrance — цветовая матрица
    Magnification API (весь рабочий стол), остальное — гамма-рампа основного дисплея. При выходе всё возвращается."""

    def __init__(self, cfg):
        super().__init__()
        self.cfg = cfg
        self.bypass = False                      # «Compare»: временно показать картинку без обработки
        self.state = "off"                       # off | live | original | partial | error | unsupported
        self._sig, self._orig, self._mag = None, None, None
        self._ramp_on = self._mat_on = False
        self._arr = None
        self._timer = QTimer(self)               # игры и смена режима экрана сбрасывают рампу — возвращаем свою
        self._timer.setInterval(2500)
        self._timer.timeout.connect(self._reapply)
        cfg.changed.connect(self.sync)
        if IS_WIN and DISPLAY_MARK.exists():     # прошлый запуск завершился, не вернув цвета, — возвращаем сами
            self.force_reset()

    def values(self):
        return {k: self.cfg["dp_" + k] for k in DP_NAMES}

    def force_reset(self):
        """Безусловно возвращает линейную гамму и нейтральную матрицу — даже если эта копия программы ничего не меняла."""
        if not IS_WIN:
            return
        self._timer.stop()
        self._ramp_write([[i * 257 for i in range(256)]] * 3)
        if self._mag is not False:
            self._mag_set(dp_matrix(1.0))
        self._ramp_on = self._mat_on = False
        _rm(DISPLAY_MARK)

    def toggle_bypass(self):
        self.bypass = not self.bypass
        self.sync()

    def sync(self):
        v = self.values()
        vals = tuple(v.values())
        if self.bypass and self._sig is not None and vals != self._sig[0]:
            self.bypass = False                  # двинули ползунок — снова показываем результат
        sig = (vals, self.bypass)
        if sig == self._sig:
            return
        self._sig = sig
        if not IS_WIN:
            self.state = "unsupported"
            return
        neutral = dp_neutral(v)
        if neutral or self.bypass:
            self._release()
            self.state = "original" if (self.bypass and not neutral) else "off"
            return
        ok = True
        sat = dp_sat_factor(v)
        if any(v[k] != DP_DEFAULT[k] for k in RAMP_KEYS) or self._ramp_on:
            ok_r = self._ramp_write(dp_ramp(v))
            if ok_r and not self._ramp_on:
                try:
                    DISPLAY_MARK.touch()
                except OSError:
                    pass
            self._ramp_on = self._ramp_on or ok_r
            ok = ok and ok_r
            if ok_r:
                self._timer.start()
        if abs(sat - 1.0) > 1e-3 or self._mat_on:
            ok_m = self._mag_set(dp_matrix(sat))
            self._mat_on = self._mat_on or ok_m
            ok = ok and ok_m
        self.state = "live" if ok else ("partial" if (self._ramp_on or self._mat_on) else "error")

    # ── гамма-рампа ──
    def _ramp_write(self, ramp):
        import ctypes
        hdc = _user32.GetDC(None)
        if not hdc:
            return False
        try:
            arr = (ctypes.c_ushort * 768)()
            for c in range(3):
                for i in range(256):
                    arr[c * 256 + i] = ramp[c][i]
            ok = bool(_gdi32.SetDeviceGammaRamp(hdc, arr))
            if ok:
                self._arr = arr
            return ok
        except Exception:
            return False
        finally:
            _user32.ReleaseDC(None, hdc)

    def _reapply(self):
        if self._arr is None or not self._ramp_on or self.bypass:
            return
        hdc = _user32.GetDC(None)
        if hdc:
            try:
                _gdi32.SetDeviceGammaRamp(hdc, self._arr)
            except Exception:
                pass
            finally:
                _user32.ReleaseDC(None, hdc)

    # ── Magnification API ──
    def _mag_set(self, m):
        import ctypes
        from ctypes import wintypes
        if self._mag is None:
            try:
                dll = ctypes.WinDLL("Magnification.dll")
                dll.MagInitialize.restype = wintypes.BOOL
                dll.MagUninitialize.restype = wintypes.BOOL
                dll.MagSetFullscreenColorEffect.argtypes = [ctypes.c_void_p]
                dll.MagSetFullscreenColorEffect.restype = wintypes.BOOL
                self._mag = dll if dll.MagInitialize() else False
            except (OSError, AttributeError):
                self._mag = False
        if not self._mag:
            return False
        try:
            return bool(self._mag.MagSetFullscreenColorEffect((ctypes.c_float * 25)(*m)))   # MAGCOLOREFFECT = float[5][5]
        except Exception:
            return False

    def _release(self):
        """Возвращает экран к исходному виду (рампа и матрица), но не выгружает Magnification."""
        self._timer.stop()
        if self._ramp_on:
            self._ramp_write([[i * 257 for i in range(256)]] * 3)      # линейная рампа
            self._ramp_on = False
            _rm(DISPLAY_MARK)
        if self._mat_on:
            self._mag_set(dp_matrix(1.0))
            self._mat_on = False

    def shutdown(self):
        try:
            self._release()
            if self._mag:
                self._mag.MagUninitialize()
                self._mag = None
        except Exception:
            pass


def screen_info():
    scr = QApplication.primaryScreen()
    if scr is None:
        return ""
    size, z = scr.size(), scr.devicePixelRatio()
    return f"Display 1 · {round(size.width() * z)} × {round(size.height() * z)}, {round(scr.refreshRate())} Hz"


# ───────────────────────────── Рисование интерфейса ─────────────────────────────
# Окно рисуется в «дизайн-координатах» (520 × 292) и равномерно масштабируется под экран.
DW, DH = 520.0, 292.0
TOP = 12.0                            # сколько верхнего поля срезано: полоска с кнопками стала ниже
WIN = QRectF(6, 6 + TOP, 508, 280 - TOP)   # тело окна
VH = DH - TOP                         # видимая высота окна в дизайн-координатах
SIDE_R = 62.0                         # правый край боковой панели
HEADER = QRectF(68, 34, 440, 40)      # карточка-заголовок страницы
LEFT = QRectF(68, 80, 292, 152)       # левая карточка
RIGHT = QRectF(366, 80, 142, 152)     # правая карточка
BOTTOM = QRectF(68, 238, 440, 42)     # нижняя карточка
HANDLE_R = 4.0
SLOW = {"page": 0.12, "navpos": 0.22, "scroll": 0.35}  # скорость плавных анимаций (доля пути за кадр)
FAMILIES = ["Segoe UI Variable Display", "Segoe UI", "Inter", "Arial"]


def ui_font(px, weight=50):
    f = QFont()
    try:
        f.setFamilies(FAMILIES)
    except AttributeError:
        f.setFamily("Segoe UI")
    f.setPixelSize(max(1, int(round(px))))
    f.setWeight(weight)
    return f


def rr(p, rect, r, fill=None, line=None, lw=0.7):
    p.setBrush(QBrush(fill) if fill is not None else Qt.NoBrush)
    p.setPen(QPen(line, lw) if line is not None else Qt.NoPen)
    p.drawRoundedRect(rect, r, r)


def hgrad(x0, x1, c0, c1):
    g = QLinearGradient(x0, 0, x1, 0)
    g.setColorAt(0, c0)
    g.setColorAt(1, c1)
    return g


def vgrad(y0, y1, c0, c1):
    g = QLinearGradient(0, y0, 0, y1)
    g.setColorAt(0, c0)
    g.setColorAt(1, c1)
    return g


def fill_path(p, path, color):
    p.setPen(Qt.NoPen)
    p.setBrush(color)
    p.drawPath(path)


def circle_path(cx, cy, r):
    path = QPainterPath()
    path.addEllipse(QPointF(cx, cy), r, r)
    return path


def icon_home(p, cx, cy, col):
    body = QPainterPath()
    body.addPolygon(QPolygonF([QPointF(cx, cy - 6.2), QPointF(cx + 6.4, cy - 0.7), QPointF(cx + 5.2, cy - 0.7),
                               QPointF(cx + 5.2, cy + 5.6), QPointF(cx - 5.2, cy + 5.6), QPointF(cx - 5.2, cy - 0.7),
                               QPointF(cx - 6.4, cy - 0.7)]))
    door = QPainterPath()
    door.addRoundedRect(QRectF(cx - 1.7, cy + 1.2, 3.4, 5), 1.6, 1.6)
    fill_path(p, body.subtracted(door), col)


def icon_gear(p, cx, cy, col):
    path = circle_path(cx, cy, 4.5)
    tooth = QPainterPath()
    tooth.addRoundedRect(QRectF(-1.6, -6.3, 3.2, 3.6), 0.8, 0.8)
    for i in range(8):
        tr = QTransform()
        tr.translate(cx, cy)
        tr.rotate(i * 45)
        path = path.united(tr.map(tooth))
    fill_path(p, path.subtracted(circle_path(cx, cy, 2.0)), col)


def icon_palette(p, cx, cy, col):
    path = QPainterPath()
    path.addEllipse(QPointF(cx - 0.3, cy), 6.3, 5.5)
    for dx, dy, r in ((-3.0, -1.6, 1.0), (-0.4, -3.1, 1.0), (2.7, -1.6, 1.0), (-3.6, 1.8, 1.0), (3.4, 3.2, 1.9)):
        path = path.subtracted(circle_path(cx + dx, cy + dy, r))
    fill_path(p, path, col)


def icon_info(p, cx, cy, col):
    path = circle_path(cx, cy, 5.8)
    bar = QPainterPath()
    bar.addRoundedRect(QRectF(cx - 0.6, cy - 1.2, 1.2, 4.6), 0.6, 0.6)
    path = path.subtracted(bar).subtracted(circle_path(cx, cy - 3.0, 0.75))
    fill_path(p, path, col)


def icon_list(p, cx, cy, col):
    path = QPainterPath()
    for dy, w in ((-5.4, 12.0), (-1.7, 12.0), (2.0, 8.0)):
        path.addRoundedRect(QRectF(cx - 6, cy + dy, w, 3.2), 1.2, 1.2)
    fill_path(p, path, col)


def draw_save(p, cx, cy, col):
    p.setPen(QPen(col, 0.95, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
    p.setBrush(Qt.NoBrush)
    p.drawRoundedRect(QRectF(cx - 4.2, cy - 4.2, 8.4, 8.4), 1.4, 1.4)
    p.drawRect(QRectF(cx - 2.4, cy - 4.2, 4.8, 2.6))
    p.drawLine(QPointF(cx - 2.2, cy + 1.2), QPointF(cx + 2.2, cy + 1.2))


def draw_close(p, cx, cy, col):
    p.setPen(QPen(col, 1.0, Qt.SolidLine, Qt.RoundCap))
    p.drawLine(QPointF(cx - 2.8, cy - 2.8), QPointF(cx + 2.8, cy + 2.8))
    p.drawLine(QPointF(cx + 2.8, cy - 2.8), QPointF(cx - 2.8, cy + 2.8))


def icon_zoom(p, cx, cy, col):
    ring = circle_path(cx - 1.4, cy - 1.4, 4.6).subtracted(circle_path(cx - 1.4, cy - 1.4, 2.8))
    handle = QPainterPath()
    handle.addRoundedRect(QRectF(-0.95, 0, 1.9, 4.6), 0.9, 0.9)
    tr = QTransform()
    tr.translate(cx + 2.0, cy + 2.0)
    tr.rotate(-45)
    fill_path(p, ring.united(tr.map(handle)), col)


ICONS = {"home": icon_home, "gear": icon_gear, "palette": icon_palette, "info": icon_info, "list": icon_list,
         "zoom": icon_zoom}


def style_glyph(p, shape, cx, cy, col):
    """Значки стилей прицела на кнопках (как на скриншоте)."""
    pen = QPen(col, 1.0, Qt.SolidLine, Qt.FlatCap)
    if shape == "cross":
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawRect(QRectF(cx - 5.6, cy - 0.85, 11.2, 1.7))
        p.drawRect(QRectF(cx - 0.85, cy - 5.6, 1.7, 11.2))
    elif shape == "dot":
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawEllipse(QPointF(cx, cy), 1.0, 1.0)
    elif shape == "circle":
        p.setPen(QPen(col, 1.0))
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QPointF(cx, cy), 4.4, 4.4)
    elif shape == "target":
        p.setPen(pen)
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QPointF(cx, cy), 4.0, 4.0)
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            p.drawLine(QPointF(cx + dx * 2.0, cy + dy * 2.0), QPointF(cx + dx * 6.3, cy + dy * 6.3))
    else:  # thin
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawRect(QRectF(cx - 5.4, cy - 0.45, 10.8, 0.9))
        p.drawRect(QRectF(cx - 0.45, cy - 5.4, 0.9, 10.8))


def draw_keyboard(p, cx, cy, col):
    p.setPen(QPen(col, 0.9, Qt.SolidLine, Qt.RoundCap))
    p.setBrush(Qt.NoBrush)
    p.drawRoundedRect(QRectF(cx - 5.4, cy - 3.6, 10.8, 7.2), 1.6, 1.6)
    for dx in (-3.2, -1.1, 1.1, 3.2):
        p.drawPoint(QPointF(cx + dx, cy - 1.4))
    p.drawLine(QPointF(cx - 2.6, cy + 1.7), QPointF(cx + 2.6, cy + 1.7))


def draw_pipette(p, cx, cy, col):
    p.setPen(QPen(col, 0.95, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
    p.setBrush(Qt.NoBrush)
    p.drawPolygon(QPolygonF([QPointF(cx + 1.2, cy - 3.0), QPointF(cx + 3.0, cy - 1.2), QPointF(cx - 2.0, cy + 3.8),
                             QPointF(cx - 4.2, cy + 4.4), QPointF(cx - 3.6, cy + 2.2)]))
    p.drawEllipse(QPointF(cx + 3.5, cy - 3.5), 1.5, 1.5)


# ───────────────────────────── Дополнительные значки ─────────────────────────────
def icon_target(p, cx, cy, col):
    p.setPen(QPen(col, 1.5, Qt.SolidLine, Qt.RoundCap))
    p.setBrush(Qt.NoBrush)
    p.drawEllipse(QPointF(cx, cy), 5.6, 5.6)
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        p.drawLine(QPointF(cx + dx * 3.4, cy + dy * 3.4), QPointF(cx + dx * 8.4, cy + dy * 8.4))
    p.setPen(Qt.NoPen)
    p.setBrush(col)
    p.drawEllipse(QPointF(cx, cy), 1.3, 1.3)


def icon_gamepad(p, cx, cy, col):
    body = QPainterPath()
    body.addRoundedRect(QRectF(cx - 8, cy - 4.4, 16, 8.4), 4.2, 4.2)
    body = body.united(circle_path(cx - 5.4, cy + 3.0, 3.2)).united(circle_path(cx + 5.4, cy + 3.0, 3.2))
    for r in (QRectF(cx - 4.9, cy - 1.0, 3.4, 0.9), QRectF(cx - 3.65, cy - 2.25, 0.9, 3.4)):
        hole = QPainterPath()
        hole.addRect(r)
        body = body.subtracted(hole)
    for dx, dy in ((3.2, -1.4), (5.3, 0.4)):
        body = body.subtracted(circle_path(cx + dx, cy + dy, 0.95))
    fill_path(p, body, col)


def icon_sparkles(p, cx, cy, col):
    def star(x, y, r):
        path = QPainterPath()
        k = r * 0.28
        path.addPolygon(QPolygonF([QPointF(x, y - r), QPointF(x + k, y - k), QPointF(x + r, y), QPointF(x + k, y + k),
                                   QPointF(x, y + r), QPointF(x - k, y + k), QPointF(x - r, y), QPointF(x - k, y - k)]))
        return path
    fill_path(p, star(cx - 1.6, cy + 1.4, 6.4).united(star(cx + 5.4, cy - 5.2, 3.3)).united(star(cx + 5.6, cy + 5.6, 2.2)), col)


def draw_move_icon(p, cx, cy, col):
    p.setPen(QPen(col, 1.5, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
    p.setBrush(Qt.NoBrush)
    p.drawLine(QPointF(cx - 7, cy), QPointF(cx + 7, cy))
    p.drawLine(QPointF(cx, cy - 7), QPointF(cx, cy + 7))
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        tip = QPointF(cx + dx * 7, cy + dy * 7)
        p.drawLine(tip, QPointF(cx + dx * 4.2 - dy * 2.4, cy + dy * 4.2 + dx * 2.4))
        p.drawLine(tip, QPointF(cx + dx * 4.2 + dy * 2.4, cy + dy * 4.2 - dx * 2.4))


def icon_blur(p, cx, cy, col):
    """Круг со шлейфом — движущийся объект и след размытия."""
    fill_path(p, circle_path(cx + 4.4, cy, 4.6), col)
    for dy, x0, w, a in ((-4.4, -8.6, 7.4, 0.5), (0.0, -9.8, 8.8, 0.8), (4.4, -8.6, 7.4, 0.5)):
        streak = QPainterPath()
        streak.addRoundedRect(QRectF(cx + x0, cy + dy - 0.9, w, 1.8), 0.9, 0.9)
        fill_path(p, streak, fade(col, a))


def icon_display(p, cx, cy, col):
    """Круг, залитый наполовину, — яркость и контраст."""
    r = 6.6
    p.setPen(QPen(col, 1.4))
    p.setBrush(Qt.NoBrush)
    p.drawEllipse(QPointF(cx, cy), r, r)
    half = QPainterPath()
    half.moveTo(cx, cy - r)
    half.arcTo(QRectF(cx - r, cy - r, 2 * r, 2 * r), 90, -180)
    half.closeSubpath()
    fill_path(p, half, col)


def icon_macro(p, cx, cy, col):
    """Компьютерная мышь с нажатой левой кнопкой — макросы на клавиши и кнопки мыши."""
    w, h = 5.3, 8.2
    body = QPainterPath()
    body.addRoundedRect(QRectF(cx - w, cy - h, 2 * w, 2 * h), w, w)
    left = QPainterPath()                                              # левая кнопка залита
    left.addRect(QRectF(cx - w, cy - h, w, h * 0.78))
    fill_path(p, body.intersected(left), col)
    p.setPen(QPen(col, 1.4, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
    p.setBrush(Qt.NoBrush)
    p.drawPath(body)
    p.drawLine(QPointF(cx - w, cy - h * 0.22), QPointF(cx + w, cy - h * 0.22))   # линия под кнопками
    p.drawLine(QPointF(cx, cy - h), QPointF(cx, cy - h * 0.22))                  # разделитель кнопок


def sat_color(c, s):
    lum = 0.2126 * c.redF() + 0.7152 * c.greenF() + 0.0722 * c.blueF()
    f = lambda x: max(0.0, min(1.0, lum + (x - lum) * s))
    return QColor.fromRgbF(f(c.redF()), f(c.greenF()), f(c.blueF()))


def rainbow(x0, x1):
    g = QLinearGradient(x0, 0, x1, 0)
    for t, col in ((0.0, "#ffffff"), (0.25, "#ffe14d"), (0.5, "#ff7a45"), (0.75, "#d65bff"), (1.0, "#4da6ff")):
        g.setColorAt(t, QColor(col))
    return g


def draw_text(p, rect, text, px, color, weight=50, align=Qt.AlignCenter):
    p.setFont(ui_font(px, weight))
    p.setPen(color)
    p.drawText(rect, align, text)


def brand_mask(name):
    """Белая картинка из встроенной маски: «logo» — прицел-логотип, «word» — надпись CROSSHAIR (кэшируется)."""
    pm = _MASKS.get(name)
    if pm is None:
        gray = QImage.fromData(base64.b64decode(_LOGO_B64 if name == "logo" else _WORD_B64), "PNG")
        img = QImage(gray.size(), QImage.Format_ARGB32)
        img.fill(QColor(255, 255, 255))
        img.setAlphaChannel(gray)
        pm = _MASKS[name] = QPixmap.fromImage(img)
    return pm


def draw_app_icon(p, x, y, size):
    """Иконка программы: тёмный скруглённый квадрат с белым логотипом (как icon.ico у exe)."""
    p.save()
    p.translate(x, y)
    p.scale(size / 64.0, size / 64.0)
    p.setRenderHint(QPainter.Antialiasing)
    p.setRenderHint(QPainter.SmoothPixmapTransform)
    g = QLinearGradient(8, 2, 56, 62)
    g.setColorAt(0, QColor(38, 38, 43))
    g.setColorAt(1, QColor(9, 9, 11))
    p.setPen(QPen(QColor(255, 255, 255, 34), 0.7))
    p.setBrush(QBrush(g))
    p.drawRoundedRect(QRectF(2, 2, 60, 60), 14.4, 14.4)
    pm = brand_mask("logo")
    lw = 38.4
    lh = lw * pm.height() / pm.width()
    p.drawPixmap(QRectF(32 - lw / 2, 32 - lh / 2, lw, lh), pm, QRectF(pm.rect()))
    p.restore()


class HexEdit(QLineEdit):
    """Живое поле ввода HEX. Показывается только во время редактирования, в остальное время
    текст рисует сама страница — поэтому он анимируется вместе со всем остальным."""
    done = pyqtSignal()

    def __init__(self, parent, on_valid):
        super().__init__(parent)
        self.on_valid, self.color = on_valid, "#000000"
        self.setAlignment(Qt.AlignCenter)
        self.setMaxLength(7)
        self.setValidator(QRegExpValidator(QRegExp("#?[0-9A-Fa-f]{0,6}")))
        self.textEdited.connect(self._edited)
        self.editingFinished.connect(self._finish)
        self.hide()

    def set_color(self, hex_color):
        self.color = QColor(hex_color).name()
        if not self.hasFocus():
            self.setText(self.color.upper())

    def _edited(self, text):
        digits = text.lstrip("#")
        if len(digits) == 6:
            self.color = QColor("#" + digits).name()
            self.on_valid(self.color)

    def _finish(self):
        self.setText(self.color.upper())
        self.done.emit()

    def focusOutEvent(self, e):
        super().focusOutEvent(e)
        self.done.emit()

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self.setText(self.color.upper())
            self.done.emit()
            return
        super().keyPressEvent(e)

# ───────────────────────────── Главное окно ─────────────────────────────
EDIT_KEYS = ("color", "custom_accent", "custom_bg", "custom_text")
TOGGLE_KEYS = {"tog:overlay": "visible", "tog:dot": "center_dot", "tog:outline": "outline",
               "tog:zoom": "zoom_enabled", "tog:zsmooth": "zoom_smooth", "tog:mb": "mb_enabled", "tog:upd": "auto_update", "tog:mrep": "macro_repeat"}
NAV = (("Overview", icon_home), ("Crosshair", icon_target), ("Zoom", icon_zoom), ("Motion Blur", icon_blur),
       ("Display", icon_display), ("Macro", icon_macro), ("Profiles", icon_gamepad), ("Customize", icon_palette), ("More", icon_gear))
NAV_Y = (42, 68, 94, 120, 146, 172, 198, 224, 250)
MB_PAGE = 3
CROSS_PAGE = 1
DISPLAY_PAGE = 4
MACRO_PAGE = 5
MAX_SCROLL = 270.0                    # на сколько прокручивается вкладка Crosshair вниз
DISPLAY_SCROLL = 62.0                 # ... и вкладка Display
SCROLL_MAX = {CROSS_PAGE: MAX_SCROLL, DISPLAY_PAGE: DISPLAY_SCROLL}
SAT_CARD = QRectF(68, 80, 218, 72)    # вкладка Display (до прокрутки)
VIB_CARD = QRectF(290, 80, 218, 72)
FINE_CARD = QRectF(68, 158, 262, 178)
SCENE_CARD = QRectF(334, 158, 174, 178)
VIEW = QRectF(0, 33, DW, DH + 45)     # видимая область страницы (заголовок прокручивается вместе с содержимым)
LIB_CARD = QRectF(68, 288, 440, 106)  # карточки в нижней части вкладки Crosshair (до прокрутки)
DRAW_CARD = QRectF(68, 400, 440, 144)
GX0, GY0, GCELL = 78.0, 418.0, 5.6    # сетка рисования своего прицела
PAGE_INFO = (("Overview", "Everything about your crosshair at a glance"),
             ("Crosshair", "Style, color, size and effects of the overlay"),
             ("Zoom", "Magnify the center of the screen in a movable window"),
             ("Motion Blur", "Blends recent frames where the image moves"),
             ("Display", "Scenes are starting points; sliders work in any game"),
             ("Macro", "Edit macros with millisecond timing"),
             ("Profiles", "Save crosshairs and switch between them"),
             ("Customize", "Theme, custom colors and the tab animation"),
             ("More", "About Crosshair, startup and files"))


class SplashScreen(QWidget):
    """Экран загрузки при запуске: иконка, название, полоса прогресса и этап запуска. Скорость — из Customize."""
    CONTENT = 0.5                                            # масштаб содержимого (1.0 — крупно, как на макете)
    MIN_SHOW = 1.4                                           # минимум показа, с (при скорости 1.0x)

    def __init__(self, cfg):
        super().__init__(None, Qt.SplashScreen | Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint)
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        geo = QApplication.primaryScreen().availableGeometry()
        self.s = min(2.0, geo.width() * 0.8 / DW, geo.height() * 0.8 / VH)   # тот же масштаб, что у главного окна
        w, h = round(DW * self.s), round(VH * self.s)
        self.setFixedSize(w, h)
        self.move(geo.center().x() - w // 2, geo.center().y() - h // 2)
        self.k = cfg["anim_speed"] / 100.0
        self.steps, self.target, self.shown = [(0.0, "Запуск…")], 0.0, 0.0
        self.done_cb, self.closing, self.t_close = None, False, 0.0
        self.upd = None                                      # режим обновления: реальные данные загрузки
        self.lic, self.lic_key, self.quit_req = None, None, False   # режим активации: поле ключа и кнопка Activate
        self.t0 = self.last = time.monotonic()
        self.setWindowOpacity(0.0)
        self.timer = QTimer(self)
        self.timer.setTimerType(Qt.PreciseTimer)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)
        self.timer.start()

    def step(self, frac, text, pump=True):
        """Новый этап запуска; pump=True даёт окну перерисоваться (только пока не подключены горячие клавиши)."""
        self.steps.append((frac, text))
        self.target = max(self.target, frac)
        if pump:
            QApplication.processEvents()

    def finish(self, callback):
        """Дозаполнить полосу, дождаться минимального времени показа, плавно скрыть и вызвать callback."""
        self.steps.append((1.0, "Готово"))
        self.target, self.done_cb = 1.0, callback

    # ── режим обновления: проценты и размер — только реальные данные загрузки ──
    def begin_update(self, cur, new, total):
        self.upd = {"cur": cur, "new": new, "done": 0, "total": total, "status": "Update available."}
        self.done_cb = None
        self.target = self.shown = 0.0
        self.update()

    def set_status(self, text):
        if self.upd is not None:
            self.upd["status"] = text
            self.update()

    def set_progress(self, done, total):
        if self.upd is not None and total:
            self.upd.update(done=done, total=total)
            self.target = self.shown = min(1.0, done / total)
            self.update()

    def end_update(self):
        self.upd = None
        self.closing, self.t_close = True, time.monotonic()

    # ── режим активации: поле ключа всегда на экране, пока лицензия не подтверждена ──
    def license_mode(self, error=""):
        k, cx = self.s, 260.0
        py = lambda y: (y - TOP) * k
        css_edit = (f"QLineEdit{{background:rgba(255,255,255,14);border:1px solid rgba(255,255,255,60);border-radius:{1 * k:.1f}px;"
                    "color:#fff;selection-background-color:rgba(255,255,255,90);padding:0px;}"
                    "QLineEdit:focus{border:1px solid rgba(255,255,255,150);}")
        self._lic_css = (css_edit, css_edit.replace("rgba(255,255,255,60)", "rgba(255,90,90,230)").replace("rgba(255,255,255,150)", "rgba(255,90,90,255)"))
        fw, h, y = 104.0, 6.4, 173.6                              # поле между надписью и полосой прогресса; ввод подтверждается Enter
        x0 = cx - fw / 2
        self.lic_edit = QLineEdit(self)
        self.lic_edit.setPlaceholderText("XXXX-XXXX-XXXX")
        self.lic_edit.setMaxLength(14)
        self.lic_edit.setAlignment(Qt.AlignCenter)
        self.lic_edit.setFont(ui_font(4.0 * k, 57))
        self.lic_edit.setStyleSheet(css_edit)
        self.lic_edit.setGeometry(round(x0 * k), round(py(y)), round(fw * k), round(h * k))
        self.lic_edit.textEdited.connect(self._lic_edited)
        self.lic_edit.returnPressed.connect(self._lic_submit)
        self.lic = {"error": error, "busy": False}
        self.lic_edit.show()
        self.activateWindow()
        self.raise_()
        self.lic_edit.setFocus()
        self.update()

    def _lic_edited(self, text):
        text = "".join(_RU_KEYS.get(c.lower(), c) for c in text)       # при русской раскладке буквы не пропадают, а становятся латинскими
        raw = re.sub(r"[^A-Za-z0-9]", "", text).upper()[:12]
        fmt = "-".join(raw[i:i + 4] for i in range(0, len(raw), 4))
        if fmt != text:
            self.lic_edit.setText(fmt)
        self.license_error("")

    def _lic_submit(self):
        if self.lic and not self.lic["busy"]:
            self.lic_key = self.lic_edit.text().strip()
            if not KEY_FORMAT.fullmatch(self.lic_key):         # заведомо неверный формат — без запроса к серверу
                self.lic_key = None
                self.license_error(LICENSE_MESSAGES["invalid_key"])

    def take_key(self):
        key, self.lic_key = self.lic_key, None
        return key

    def license_error(self, text):
        if self.lic is not None:
            self.lic["error"] = text
            self.lic_edit.setStyleSheet(self._lic_css[1 if text else 0])     # ошибка — красная рамка поля, без надписи
            self.update()

    def license_busy(self, busy):
        if self.lic is not None:
            self.lic["busy"] = busy
            self.lic_edit.setEnabled(not busy)
            if not busy:
                self.lic_edit.setFocus()

    def license_done(self):
        if self.lic is not None:
            self.lic = None
            self.lic_edit.hide()
            self.update()

    def closeEvent(self, e):
        if self.lic is not None:                             # закрыли окно активации — программа завершается полностью
            self.quit_req = True
        super().closeEvent(e)

    def mousePressEvent(self, e):                            # окно двигается, если зажать верхнюю полосу
        if e.button() == Qt.LeftButton and self.lic is not None and e.x() >= 488 * self.s and e.y() <= 24 * self.s:
            self.quit_req = True                             # крестик в правом верхнем углу
            e.accept()
        elif e.button() == Qt.LeftButton and e.y() <= 44 * self.s:
            self._drag = e.globalPos() - self.frameGeometry().topLeft()
            e.accept()
        else:
            super().mousePressEvent(e)

    def mouseMoveEvent(self, e):
        if getattr(self, "_drag", None) is not None and e.buttons() & Qt.LeftButton:
            self.move(e.globalPos() - self._drag)
            e.accept()
        else:
            super().mouseMoveEvent(e)

    def mouseReleaseEvent(self, e):
        self._drag = None
        super().mouseReleaseEvent(e)

    def _tick(self):
        now = time.monotonic()
        dt, self.last = now - self.last, now
        if self.closing:
            q = (now - self.t_close) * self.k / 0.25
            self.setWindowOpacity(max(0.0, 1.0 - q))
            if q >= 1.0:
                self.timer.stop()
                self.close()
        else:
            self.setWindowOpacity(min(1.0, (now - self.t0) * self.k / 0.25))
            self.shown += (self.target - self.shown) * min(1.0, dt * 6.0 * self.k)
            if self.target - self.shown < 0.002:
                self.shown = self.target
            if self.done_cb and self.shown >= 0.999 and (now - self.t0) * self.k >= self.MIN_SHOW:
                self.closing, self.t_close = True, now
                cb, self.done_cb = self.done_cb, None
                cb()
        self.update()

    def _font(self, size, weight=50, spacing=0.0):
        f = ui_font(size * self.s, weight)
        f.setLetterSpacing(QFont.AbsoluteSpacing, spacing * self.s)
        return f

    def _text_w(self, text, size, weight=50, spacing=0.0):
        """Ширина строки в дизайн-координатах (без хвостового интервала)."""
        return QFontMetricsF(self._font(size, weight, spacing)).horizontalAdvance(text) / self.s - spacing

    def _txt(self, p, x, cy, text, size, color, weight=50, spacing=0.0):
        """Строка слева от x, по вертикали по центру cy."""
        k = self.s
        p.save()
        p.scale(1 / k, 1 / k)
        p.setFont(self._font(size, weight, spacing))
        p.setPen(color)
        p.drawText(QRectF(x * k, (cy - 10) * k, 400 * k, 20 * k), int(Qt.AlignLeft) | int(Qt.AlignVCenter), text)
        p.restore()

    def _cloud(self, p, cx, cy, rx, ry, alpha, rgb=(0, 0, 0)):
        """Мягкое пятно света за содержимым."""
        g = QRadialGradient(0, 0, rx)
        g.setColorAt(0.0, QColor(*rgb, alpha))
        g.setColorAt(0.5, QColor(*rgb, int(alpha * 0.7)))
        g.setColorAt(1.0, QColor(*rgb, 0))
        p.save()
        p.translate(cx, cy)
        p.scale(1.0, ry / rx)
        p.setPen(Qt.NoPen)
        p.setBrush(QBrush(g))
        p.drawEllipse(QPointF(0, 0), rx, rx)
        p.restore()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setRenderHint(QPainter.TextAntialiasing)
        p.setRenderHint(QPainter.SmoothPixmapTransform)
        p.scale(self.s, self.s)                              # то же поле и те же координаты, что у главного меню
        p.translate(0, -TOP)
        white, soft = QColor(255, 255, 255), QColor(255, 255, 255, 150)
        cx = 260.0
        clip = QPainterPath()                                # сплошной фон: то же тело окна, что у главного меню
        clip.addRoundedRect(WIN, 8, 8)
        p.save()
        p.setClipPath(clip)
        p.fillRect(WIN, QColor(0, 0, 0))
        p.restore()
        rr(p, WIN, 8, None, QColor(255, 255, 255, 40), 0.8)
        p.translate(cx, 152.0)                               # всё содержимое — в CONTENT раз меньше, вокруг центра окна
        p.scale(self.CONTENT, self.CONTENT)
        p.translate(-cx, -152.0)
        lg = brand_mask("logo")                              # логотип
        lh = 86.0
        lw = lh * lg.width() / lg.height()
        p.drawPixmap(QRectF(cx - lw / 2, 61.0, lw, lh), lg, QRectF(lg.rect()))
        wm = brand_mask("word")                              # надпись CROSSHAIR
        ww = 215.0
        wh = ww * wm.height() / wm.width()
        p.drawPixmap(QRectF(cx - ww / 2, 162.0 - wh / 2, ww, wh), wm, QRectF(wm.rect()))
        sub = (f"{self.upd['cur']}  \u2192  {self.upd['new']}" if self.upd else f"OVERLAY {VERSION}")   # подпись с линиями по бокам
        sw = self._text_w(sub, 7.2, 57, 3.6)
        self._txt(p, cx - sw / 2, 185.0, sub, 7.2, soft, 57, 3.6)
        for x0, x1, c0, c1 in ((cx - sw / 2 - 68, cx - sw / 2 - 14, QColor(255, 255, 255, 0), QColor(255, 255, 255, 110)),
                               (cx + sw / 2 + 14, cx + sw / 2 + 68, QColor(255, 255, 255, 110), QColor(255, 255, 255, 0))):
            p.setPen(QPen(QBrush(hgrad(x0, x1, c0, c1)), 0.6))
            p.drawLine(QPointF(x0, 185.0), QPointF(x1, 185.0))
        bx, by, bw, bh = 119.0, 211.4, 258.0, 6.6            # полоса прогресса и проценты
        rr(p, QRectF(bx, by, bw, bh), bh / 2, QColor(255, 255, 255, 38), QColor(255, 255, 255, 50), 0.5)
        if self.shown > 0.004:
            rr(p, QRectF(bx, by, max(bh, bw * self.shown), bh), bh / 2, white)
        self._txt(p, bx + bw + 8, by + bh / 2, f"{int(round(self.shown * 100))}%", 9, white, 57)
        label = self.steps[0][1]                             # этап запуска со спиннером
        for f, s in self.steps:
            if f <= self.shown + 0.01:
                label = s
        if self.upd:
            label = self.upd["status"]
            if self.upd["total"]:
                size = f"{fmt_size(self.upd['done'])} / {fmt_size(self.upd['total'])}"
                self._txt(p, cx - self._text_w(size, 6.6, 50) / 2, by + bh + 11.0, size, 6.6, soft, 50)
        tw = self._text_w(label, 8.6, 50)
        gx = cx - (12 + 7 + tw) / 2
        sy, r = 238.5, 5.2
        p.setBrush(Qt.NoBrush)
        p.setPen(QPen(QColor(255, 255, 255, 55), 1.3))
        p.drawEllipse(QPointF(gx + 6, sy), r, r)
        p.setPen(QPen(white, 1.5, Qt.SolidLine, Qt.RoundCap))
        p.drawArc(QRectF(gx + 6 - r, sy - r, 2 * r, 2 * r), int(-(time.monotonic() * 330.0 * self.k % 360.0) * 16), 100 * 16)
        self._txt(p, gx + 19, sy, label, 8.6, soft, 50)
        if self.lic is not None:                             # режим активации: красная ошибка в самом низу экрана
            p.resetTransform()
            p.scale(self.s, self.s)
            p.translate(0, -TOP)
            p.setPen(QPen(QColor(255, 255, 255, 150), 0.9, Qt.SolidLine, Qt.RoundCap))      # маленький крестик «закрыть»
            p.drawLine(QPointF(497, 26), QPointF(501, 30))
            p.drawLine(QPointF(501, 26), QPointF(497, 30))
        p.end()


class MainWindow(QWidget):
    theme_changed = pyqtSignal()
    page_changed = pyqtSignal()

    def __init__(self, cfg: Config, hotkeys: HotkeyManager):
        super().__init__(None, Qt.FramelessWindowHint)
        self.cfg, self.hotkeys = cfg, hotkeys
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.StrongFocus)
        self.setWindowTitle(BRAND)

        avail = QApplication.primaryScreen().availableGeometry()
        self.base_s = min(2.0, avail.width() * 0.8 / DW, avail.height() * 0.8 / VH)
        self.s, self.zoomed = self.base_s, False
        self.setFixedSize(round(DW * self.s), round(VH * self.s))

        self.page = 1
        self.hits, self.hover, self.drag, self._sl = [], None, None, {}
        self.capturing, self.hk_err = None, ""
        self.anims = {}
        self.timer = QTimer(self)
        self.timer.setTimerType(Qt.PreciseTimer)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)
        self._base, self._fade_pm, self._picker, self._pick_apply = None, None, None, None
        self._open_anim, self._closing = None, False
        self.editing, self._pill_rects = None, {}
        self.upd_info, self.upd_text, self.upd_busy, self.upd_worker = None, "Not checked yet", False, None
        self.zoom = None
        self.blur = None
        self.display = None
        self.macro = None
        self._scr = {}                                       # запомненная прокрутка вкладок
        self.draw_sym, self._paint_val = True, True
        self._snap, self._zoom_pm, self._zoom_hits, self._zoom_sl, self._zoom_sc = False, None, [], {}, 0.0
        self._sc, self.scroll_t = 0.0, 0.0                 # прокрутка вкладки Crosshair: применённая / целевая
        self.mb_prev, self._mb_last = BlurPreview(), 0.0
        self.mb_timer = QTimer(self)                         # крутится только на странице Motion Blur
        self.mb_timer.setTimerType(Qt.PreciseTimer)
        self.mb_timer.setInterval(16)
        self.mb_timer.timeout.connect(self._mb_tick)
        self._sig = tuple(cfg[k] for k in THEME_KEYS)
        apply_theme(cfg)
        self.setWindowIcon(make_tray_icon())

        self.edits = {key: HexEdit(self, lambda col, k=key: self.color_set(k, col)) for key in EDIT_KEYS}
        for edit in self.edits.values():
            edit.done.connect(self.end_edit)
        self.snap_all()
        cfg.changed.connect(self.refresh)
        self.refresh()

    # ── Анимации ──
    def go(self, key, target, init=None):
        a = self.anims.get(key)
        if a is None:
            a = self.anims[key] = [target if init is None else init, target]
        else:
            a[1] = target
        if key in SLOW and len(a) < 3:
            a.append(SLOW[key])
        if abs(a[1] - a[0]) > 0.003 and not self.timer.isActive():
            self.timer.start()

    def v(self, key, default=0.0):
        a = self.anims.get(key)
        return default if a is None else a[0]

    def _tick(self):
        moving = False
        for a in self.anims.values():
            d = a[1] - a[0]
            if abs(d) > 0.003:
                a[0] += d * min(0.9, (a[2] if len(a) > 2 else 0.3) * self.cfg["anim_speed"] / 100.0)
                moving = True
            else:
                a[0] = a[1]
        self.update()
        if not moving:
            self.timer.stop()

    def state_anims(self):
        c = self.cfg
        d = {"tog:overlay": c["visible"], "tog:dot": c["center_dot"], "tog:outline": c["outline"],
             "tog:auto": c["autostart"], "tog:zoom": c["zoom_enabled"], "tog:zsmooth": c["zoom_smooth"],
             "tog:mb": c["mb_enabled"], "tog:sym": self.draw_sym, "tog:upd": c["auto_update"], "tog:mrep": c["macro_repeat"],
             "dp:cmp": bool(self.display and self.display.bypass)}
        for r in MB_RATES:
            d[f"mr:{r}"] = c["mb_fps"] == r
        for m in MACRO_MODES:
            d[f"mac:mode:{m}"] = c["macro_mode"] == m
        for shape in SHAPES:
            d["sty:" + shape] = c["shape"] == shape
        for z in ZOOM_LEVELS:
            d[f"zl:{z}"] = c["zoom_level"] == z
        for name in THEMES:
            d["thm:" + name] = c["theme"] == name
        for mode in PAGE_ANIMS:
            d["pa:" + mode] = c["page_anim"] == mode
        return {k: 1.0 if v else 0.0 for k, v in d.items()}

    def snap_all(self):
        for k, v in self.state_anims().items():
            self.anims[k] = [v, v]
        self.anims["page"] = [1.0, 1.0, SLOW["page"]]
        self.anims["navpos"] = [float(self.page), float(self.page), SLOW["navpos"]]
        self.anims["psize"] = [float(self.cfg["size"])] * 2
        self.anims["pthick"] = [float(self.cfg["thickness"])] * 2

    # ── Данные ──
    def color_get(self, key):
        return self.cfg[key]

    def color_set(self, key, value):
        c = self.cfg
        if key == "color":
            c.set("color", value)
        else:
            c.set_many(**{key: value, "theme": "custom"})

    def refresh(self):
        c = self.cfg
        sig = tuple(c[k] for k in THEME_KEYS)
        if sig != self._sig:
            if sig[0] != self._sig[0] and self.isVisible():     # плавная смена темы (кроссфейд)
                self._fade_pm = self.grab()
                self.anims["fade"] = [1.0, 0.0]
                self.timer.start()
            self._sig = sig
            self._zoom_pm = None
            apply_theme(c)
            self.setWindowIcon(make_tray_icon())
            self.theme_changed.emit()
        for k, v in self.state_anims().items():
            self.go(k, v)
        self.go("psize", float(c["size"]))
        self.go("pthick", float(c["thickness"]))
        for key, edit in self.edits.items():
            edit.set_color(self.color_get(key))
        self.update()

    # ── Поля ввода HEX (показываются только во время редактирования) ──
    def _edit_qss(self):
        return (f"QLineEdit {{ background: transparent; border: none; padding: 0px; color: {css(T['text'])}; "
                f"selection-background-color: {css(T['accent'])}; selection-color: {css(T['on_accent'])}; }}")

    def begin_edit(self, key):
        rect = self._pill_rects.get(key)
        if rect is None:
            return
        self.editing = key
        edit, s = self.edits[key], self.s
        edit.setFont(ui_font(7.0 * s, 57))
        edit.setStyleSheet(self._edit_qss())
        edit.setGeometry(round(rect.x() * s), round((rect.y() - self._sc - TOP) * s), round(rect.width() * s), round(rect.height() * s))
        edit.setText(self.color_get(key).upper())
        edit.show()
        edit.setFocus()
        edit.selectAll()
        self.update()

    def end_edit(self):
        if self.editing is None:
            return
        self.editing = None
        for edit in self.edits.values():
            edit.hide()
        self.setFocus()
        self.update()

    # ── Горячие клавиши ──
    def _apply_hotkey(self, name, text):
        if self.hotkeys.register(name, text):
            self.cfg.set(name, text)
            self.set_hotkey_error(False)
        else:
            self.hotkeys.register(name, self.cfg[name])
            self.set_hotkey_error(True, "This shortcut is used by another app")
        self.update()

    def set_hotkey_error(self, failed, text="Could not register the hotkey — choose another one"):
        self.hk_err = text if failed else ""
        self.update()

    # ── Окно ──
    def set_scale(self, s):
        self.s = s
        self._zoom_pm = None
        self.setFixedSize(round(DW * s), round(VH * s))
        self.end_edit()
        self.update()

    def set_page(self, i):
        if i == self.page:
            return
        self.end_edit()
        self._scr[self.page] = self.scroll_t
        self.page = i
        self.scroll_t = self._scr.get(i, 0.0)
        self.anims["scroll"] = [self.scroll_t, self.scroll_t, SLOW["scroll"]]
        self._mb_sync_timer()
        self.go("navpos", float(i))
        self.replay_page_anim()
        self.page_changed.emit()
        self.update()
        self.setFocus()

    def toggle_size(self):
        avail = QApplication.primaryScreen().availableGeometry()
        target = self.base_s if self.zoomed else max(self.base_s, min(avail.width() * 0.94 / DW, avail.height() * 0.94 / VH))
        self.zoomed = not self.zoomed
        center = self.frameGeometry().center()
        self.set_scale(target)
        g = self.frameGeometry()
        g.moveCenter(center)
        g.moveLeft(max(avail.left(), min(g.left(), avail.right() - g.width())))
        g.moveTop(max(avail.top(), min(g.top(), avail.bottom() - g.height())))
        self.move(g.topLeft())

    def _fade_window(self, start, end, on_done=None):
        if self._open_anim is not None:
            self._open_anim.stop()
        anim = QPropertyAnimation(self, b"windowOpacity", self)
        anim.setDuration(max(60, int(200 * 100.0 / self.cfg["anim_speed"])))
        anim.setStartValue(start)
        anim.setEndValue(end)
        anim.setEasingCurve(QEasingCurve.OutCubic)
        if on_done:
            anim.finished.connect(on_done)
        self._open_anim = anim
        anim.start()

    def open(self):
        if self.isMinimized():
            self.showNormal()
        self._closing = False
        if not self.isVisible():
            self.setWindowOpacity(0.0)
            self.show()
            self._fade_window(0.0, 1.0)
        else:
            self._fade_window(self.windowOpacity(), 1.0)
        self.raise_()
        self.activateWindow()

    def toggle_menu(self):
        """Бинд меню: закрыто или за другим окном — открывает и выводит вперёд; открыто и активно — прячет."""
        if self.isVisible() and not self.isMinimized() and not self._closing and self.isActiveWindow():
            self.dismiss()
        else:
            self.open()

    def dismiss(self):
        """Закрытие окна: плавно уходит в трей (программа продолжает работать)."""
        self.end_edit()
        if not self.isVisible() or self._closing:
            return
        self._closing = True

        def done():
            self._closing = False
            self.hide()
            self.setWindowOpacity(1.0)
        self._fade_window(self.windowOpacity(), 0.0, done)

    def closeEvent(self, e):
        e.ignore()
        self.dismiss()

    # ── Диалоги цвета и пипетка ──
    def pick_color(self, initial, apply):
        dlg = QColorDialog(QColor(initial), self)
        dlg.setOption(QColorDialog.DontUseNativeDialog, True)
        dlg.setStyleSheet(dialog_qss())
        dlg.currentColorChanged.connect(lambda c: apply(c.name()))
        if dlg.exec_() != QDialog.Accepted:
            apply(QColor(initial).name())

    def start_eyedropper(self, apply):
        self._pick_apply = apply
        self.hide()
        QTimer.singleShot(250, self._grab_and_pick)

    def _grab_and_pick(self):
        screen = QApplication.primaryScreen()
        self._picker = ScreenPicker(screen.grabWindow(0), screen)
        self._picker.picked.connect(self._pick_apply)
        self._picker.finished.connect(self.open)
        self._picker.show()
        self._picker.activateWindow()
        self._picker.setFocus()

    # ── Вспомогательное рисование ──
    def reg(self, hid, x, y, w, h):
        rect = QRectF(x, y - self._sc, w, h)
        if self._sc:                                             # элементы под заголовком не кликаются
            rect = rect.intersected(VIEW)
            if rect.isEmpty():
                return
        self.hits.append((rect, hid))

    def hov(self, hid):
        return self.v("hov:" + hid)

    def txt(self, p, x, y, w, h, text, size, color, weight=50, align=Qt.AlignVCenter | Qt.AlignLeft):
        k = self.s
        p.save()
        p.scale(1 / k, 1 / k)
        p.setFont(ui_font(size * k, weight))
        p.setPen(color)
        p.drawText(QRectF(x * k, y * k, w * k, h * k), align, text)
        p.restore()

    def label(self, p, x, cy, text, size=6.8, color=None, weight=57):
        self.txt(p, x, cy - 6, 130, 12, text, size, color or T["text"], weight)

    def card(self, p, rect, title=None, right=None):
        rr(p, rect, 6, T["card"], T["card_border"])
        if title:
            self.txt(p, rect.x() + 10, rect.y() + 5, rect.width() - 20, 12, title, 7.4, T["text"], 75)
        if right:
            self.txt(p, rect.x() + 10, rect.y() + 5, rect.width() - 20, 12, right, 6.0, T["muted"], 50,
                     Qt.AlignVCenter | Qt.AlignRight)

    def replay_page_anim(self):
        self._zoom_pm = None
        if self.cfg["page_anim"] == "none":
            self.anims["page"] = [1.0, 1.0, SLOW["page"]]
        else:
            self.anims["page"] = [0.0, 1.0, SLOW["page"]]
            self.timer.start()

    def sect(self, p, i):
        """Анимация смены вкладки (режим выбирается в Customize): Cascade / Fade / Slide / Zoom / None."""
        t = self.v("page", 1.0)
        mode = self.cfg["page_anim"]
        if mode == "none" or t >= 0.999 or self._snap:
            p.setOpacity(1.0)
            p.setTransform(self._base)
            p.translate(0, -self._sc)
            return
        dx = dy = 0.0
        k = 1.0
        if mode == "cascade":                                   # блоки появляются по очереди
            lt = max(0.0, min(1.0, t * 1.8 - i * 0.22))
            lt = 1 - (1 - lt) ** 3
            dy = (1 - lt) * 9
        else:
            lt = 1 - (1 - t) ** 3
            if mode == "slide":                                 # страница выезжает справа
                dx = (1 - lt) * 26
            elif mode == "zoom":                                # страница «наезжает» из глубины
                k = 0.93 + 0.07 * lt
        p.setOpacity(lt)
        tr = QTransform(self._base)
        tr.translate(0, -self._sc)
        if k != 1.0:
            tr.translate(288, 158)
            tr.scale(k, k)
            tr.translate(-288, -158)
        tr.translate(dx, dy)
        p.setTransform(tr)

    def toggle(self, p, hid, x, y):
        k = self.v(hid)
        self.reg(hid, x - 2, y - 2, 30, 17)
        w, h = 26.0, 13.0
        rr(p, QRectF(x, y, w, h), h / 2, mixc(QColor(0, 0, 0, 0), T["accent"], k),
           mixc(fade(T["text"], 0.8), T["accent"], k), 0.9)
        d = 8.0
        kw = d + 2.6 * math.sin(math.pi * k)                    # бегунок «тянется» при переключении
        p.setBrush(mixc(fade(T["text"], 0.6), T["on_accent"], k))
        p.setPen(Qt.NoPen)
        p.drawEllipse(QRectF(x + 2.5 + k * (w - 5 - kw), y + (h - d) / 2, kw, d))

    def toggle_row(self, p, cy, title, hid, x1=350):
        self.label(p, 78, cy, title)
        self.toggle(p, hid, x1 - 26, cy - 6.5)

    def button(self, p, hid, rect, text, sel=0.0, size=6.4):
        """Кнопка с тонкой светлой рамкой; выбранная заливается белым (как в PlexusX)."""
        self.reg(hid, rect.x(), rect.y(), rect.width(), rect.height())
        h = self.hov(hid)
        fill = mixc(fade(T["text"], 0.10 * h), T["accent"], sel)
        rr(p, rect, 3.5, fill, mixc(fade(T["text"], 0.78), T["accent"], sel), 0.85)
        self.txt(p, rect.x(), rect.y(), rect.width(), rect.height(), text, size,
                 mixc(T["text"], T["on_accent"], sel), 63 if sel > 0.5 else 57, Qt.AlignCenter)

    def small_button(self, p, hid, rect, icon):
        self.reg(hid, rect.x(), rect.y(), rect.width(), rect.height())
        h = self.hov(hid)
        rr(p, rect, 3.5, fade(T["text"], 0.10 * h), fade(T["text"], 0.55 + 0.25 * h), 0.8)
        icon(p, rect.center().x(), rect.center().y(), mixc(T["nav_off"], T["text"], h))

    def slider(self, p, hid, x0, x1, cy, value, lo, hi, setter, text=None, mark=None, bipolar=False, rainbow_fill=False,
               show_text=True):
        """mark — значение «по умолчанию» (риска на дорожке); bipolar — заливка от риски до бегунка;
        rainbow_fill — за риской заливка радужная (Display)."""
        self._sl[hid] = (x0, x1, lo, hi, setter)
        frac = (value - lo) / float(hi - lo)
        span = x1 - x0 - 2 * HANDLE_R
        hx = x0 + HANDLE_R + frac * span
        ox = x0 if mark is None else x0 + HANDLE_R + (mark - lo) / float(hi - lo) * span
        sid = "slider:" + hid
        self.reg(sid, x0 - 4, cy - 7, x1 - x0 + 8, 14)
        hv = max(self.hov(sid), 1.0 if self.drag == sid else 0.0)
        rr(p, QRectF(x0, cy - 1.0, x1 - x0, 2.0), 1.0, T["track"])
        if bipolar:
            rr(p, QRectF(min(ox, hx), cy - 1.0, abs(hx - ox), 2.0), 1.0, T["accent"])
        else:
            rr(p, QRectF(x0, cy - 1.0, hx - x0, 2.0), 1.0, T["accent"])
            if rainbow_fill and hx - ox > 1.0:
                rr(p, QRectF(ox, cy - 1.0, hx - ox, 2.0), 1.0, rainbow(ox, hx))
        if mark is not None:
            rr(p, QRectF(ox - 0.5, cy - 3.5, 1.0, 7.0), 0.5, fade(T["text"], 0.55))
        r = HANDLE_R + 0.5 * hv
        p.setPen(Qt.NoPen)
        p.setBrush(fade(T["accent"], 0.22 * hv))
        p.drawEllipse(QPointF(hx, cy), r + 2.2, r + 2.2)
        p.setBrush(T["accent"])
        p.drawEllipse(QPointF(hx, cy), r, r)
        if show_text:
            self.txt(p, x1 + 4, cy - 5, 32, 10, str(value) if text is None else text, 7.0, T["text"], 57,
                     Qt.AlignVCenter | Qt.AlignRight)

    def color_pill(self, p, x, cy, color, key, w=84.0):
        """Рамка «кружок + HEX» и кнопка пипетки справа."""
        rr(p, QRectF(x, cy - 8.5, w, 17), 3.5, None, fade(T["text"], 0.55), 0.8)
        self.reg("sw:" + key, x, cy - 8.5, 16, 17)
        p.setPen(QPen(T["swatch_border"], 0.8))
        p.setBrush(QColor(color))
        p.drawEllipse(QPointF(x + 9.5, cy), 5.6, 5.6)
        field = QRectF(x + 19, cy - 7.3, w - 21, 14.6)
        self.reg("hex:" + key, field.x(), field.y(), field.width(), field.height())
        self._pill_rects[key] = QRectF(field)
        if self.editing != key:
            self.txt(p, field.x(), field.y(), field.width(), field.height(), color.upper(), 7.0, T["text"], 57, Qt.AlignCenter)
        self.small_button(p, "pip:" + key, QRectF(x + w + 5, cy - 8.5, 24, 17), draw_pipette)

    def hotkey_pill(self, p, name, x, y, value):
        rect = QRectF(x, y, 96, 18)
        self.reg(name, x, y, 96, 18)
        h = self.hov(name)
        cap = self.capturing == name
        rr(p, rect, 3.5, fade(T["text"], 0.10 * h), T["accent"] if cap else fade(T["text"], 0.7), 0.9 if cap else 0.8)
        text = ("Press key…" if name.startswith("macro_") else "Press keys…") if cap else (
            macro_label(value) if name.startswith("macro_") else value.replace("+", " + "))
        self.txt(p, x, y, 74, 18, text, 6.3, T["text"], 57, Qt.AlignCenter)
        p.setPen(QPen(fade(T["text"], 0.35), 0.6))
        p.drawLine(QPointF(x + 74, y + 3), QPointF(x + 74, y + 15))
        draw_keyboard(p, x + 85, y + 9, T["nav_off"])

    def style_button(self, p, shape, rect):
        hid = "sty:" + shape
        self.reg(hid, rect.x(), rect.y(), rect.width(), rect.height())
        k, hv = self.v(hid), self.hov(hid)
        rr(p, rect, 3.5, mixc(fade(T["text"], 0.10 * hv), T["accent"], k), mixc(fade(T["text"], 0.78), T["accent"], k), 0.85)
        style_glyph(p, shape, rect.center().x(), rect.center().y(), mixc(T["text"], T["on_accent"], k))

    def crosshair_preview(self, p, cx, cy):
        pc = dict(self.cfg.data)
        pc["size"] = self.v("psize", pc["size"]) * 1.6
        pc["thickness"] = max(0.5, self.v("pthick", pc["thickness"]) * 0.65)
        pc["gap"] = pc["gap"] * 1.6
        pc["cell_px"] = min(pc["cell_px"] * 0.8, 2.6)
        if pc["shape"] == "custom":                              # Size масштабирует рисунок, Center gap раздвигает четверти
            pc["size"], pc["gap"] = self.v("psize", pc["size"]), self.cfg["gap"] * 0.8
            p.save()
            p.setClipRect(QRectF(cx - 61, cy - 29, 122, 58), Qt.IntersectClip)
            paint_crosshair(p, build_path(pc, cx, cy, 1e6), self.cfg, 0.7)
            p.restore()
            return
        paint_crosshair(p, build_path(pc, cx, cy, 1e6), self.cfg, 0.7)

    # ── Боковая панель, заголовок, кнопки окна ──
    def nav_center(self, pos):
        i = max(0, min(len(NAV_Y) - 1, int(pos)))
        j = min(len(NAV_Y) - 1, i + 1)
        return NAV_Y[i] + (NAV_Y[j] - NAV_Y[i]) * (pos - i)

    def draw_sidebar(self, p):
        pos = self.v("navpos", float(self.page))
        cy = self.nav_center(pos)
        rr(p, QRectF(11, cy - 13, 46, 26), 6, fade(T["text"], 0.10))             # плавно «едущая» подсветка
        rr(p, QRectF(7.0, cy - 7, 2.2, 14), 1.1, T["accent"])                    # белая отметка слева, как в PlexusX
        for i, (name, icon) in enumerate(NAV):
            c = NAV_Y[i]
            hid = f"nav:{i}"
            self.reg(hid, 10, c - 13, 48, 26)
            h, k = self.hov(hid), max(0.0, 1.0 - abs(pos - i))
            if h > 0.01 and k < 0.99:
                rr(p, QRectF(11, c - 13, 46, 26), 6, fade(T["text"], 0.06 * h * (1 - k)))
            col = mixc(mixc(T["muted"], T["text"], h * 0.6), T["text"], k)
            p.save()
            p.translate(34, c - 3.5)
            p.scale(0.74, 0.74)                                                  # иконка целиком между подписями
            icon(p, 0, 0, col)
            p.restore()
            self.txt(p, 8, c + 5, 52, 10, name, 5.6, col, 57, Qt.AlignCenter)
        self.txt(p, 8, 270, 52, 10, VERSION, 5.4, fade(T["muted"], 0.7), 50, Qt.AlignCenter)

    def draw_window_buttons(self, p):
        for hid, cx, kind in (("win:min", 478, "min"), ("win:close", 498, "close")):
            rect = QRectF(cx - 8, 20.5, 16, 11)
            self.reg(hid, rect.x(), rect.y(), rect.width(), rect.height())
            h = self.hov(hid)
            if h > 0.01:
                rr(p, rect, 3, QColor(232, 66, 88, int(220 * h)) if kind == "close" else fade(T["text"], 0.12 * h))
            col = QColor("#ffffff") if (kind == "close" and h > 0.5) else T["text"]
            p.setPen(QPen(col, 0.95, Qt.SolidLine, Qt.RoundCap))
            p.setBrush(Qt.NoBrush)
            cy = rect.center().y()
            if kind == "min":
                p.drawLine(QPointF(cx - 3, cy), QPointF(cx + 3, cy))
            else:
                p.drawLine(QPointF(cx - 2.8, cy - 2.8), QPointF(cx + 2.8, cy + 2.8))
                p.drawLine(QPointF(cx + 2.8, cy - 2.8), QPointF(cx - 2.8, cy + 2.8))

    def draw_header(self, p):
        c = self.cfg
        title, sub = PAGE_INFO[self.page]
        rr(p, HEADER, 6, T["card"], T["card_border"])
        self.txt(p, 80, 37, 260, 18, title, 12.5, T["text"], 75)
        self.txt(p, 80, 55, 300, 10, sub, 6.3, T["muted"], 50)
        if self.page == DISPLAY_PAGE:
            return self.draw_display_status(p)
        if self.page == MACRO_PAGE:
            return self.draw_macro_status(p)
        on = c["visible"]
        col = QColor("#3ddc84") if on else T["muted"]                            # статус «Live»
        p.setPen(QPen(col, 1.1, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QPointF(414, 54), 5.2, 5.2)
        if on:
            p.drawPolyline(QPolygonF([QPointF(411.6, 54.2), QPointF(413.4, 56.0), QPointF(416.6, 52.2)]))
        else:
            p.drawLine(QPointF(411.8, 54), QPointF(416.2, 54))
        self.txt(p, 424, 44, 80, 10, "Live" if on else "Paused", 7.2, T["text"], 75)
        self.txt(p, 424, 55, 82, 9, f"{SHAPES[c['shape']]} · {c['size']} px", 5.8, T["muted"], 50)

    def draw_display_status(self, p):
        """Справа в заголовке вкладки Display: состояние эффекта и параметры основного монитора."""
        green = QColor("#3ddc84")
        state = self.display.state if self.display else "off"
        text, col = {"live": ("Live", green), "off": ("Live", green), "original": ("Original", T["muted"]),
                     "partial": ("Partly applied", T["danger"]), "error": ("Not applied", T["danger"]),
                     "unsupported": ("Windows only", T["danger"])}[state]
        p.setPen(QPen(col, 1.1, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QPointF(352, 54), 5.2, 5.2)
        if col == green:
            p.drawPolyline(QPolygonF([QPointF(349.6, 54.2), QPointF(351.4, 56.0), QPointF(354.6, 52.2)]))
        else:
            p.drawLine(QPointF(349.8, 54), QPointF(354.2, 54))
        self.txt(p, 362, 44, 140, 10, text, 7.2, T["text"], 75)
        self.txt(p, 362, 55, 144, 9, screen_info(), 5.8, T["muted"], 50)

    # ── Страницы ──
    def page_overview(self, p):
        c = self.cfg
        self.sect(p, 1.5)
        self.card(p, LEFT)
        on = c["visible"]
        self.txt(p, 80, 88, 250, 26, "Overlay ON" if on else "Overlay OFF", 17, T["text"], 75)
        self.txt(p, 80, 114, 275, 10, f"{SHAPES[c['shape']]} · {c['size']} px · thickness {c['thickness']} · opacity {c['opacity']}%",
                 6.5, T["muted"], 50)
        rows = (("Color", c["color"].upper(), QColor(c["color"])), ("Theme", THEMES[c["theme"]][0], T["accent"]),
                ("Crosshair hotkey", c["hotkey"].replace("+", " + "), None),
                ("Zoom hotkey", c["zoom_hotkey"].replace("+", " + "), None),
                ("Next profile hotkey", c["hotkey_next"].replace("+", " + "), None),
                ("Menu hotkey", c["menu_hotkey"].replace("+", " + "), None))
        for i, (k, val, dot) in enumerate(rows):
            y = 142 + 16 * i
            self.label(p, 78, y, k, 6.6, T["muted"], 50)
            if dot is not None:
                p.setPen(QPen(T["swatch_border"], 0.7))
                p.setBrush(dot)
                p.drawEllipse(QPointF(214, y), 3.2, 3.2)
            self.txt(p, 222 if dot is not None else 210, y - 6, 140, 12, val, 7.0, T["text"], 57)
        self.sect(p, 2.5)
        self.card(p, RIGHT, "Quick actions")
        self.button(p, "act:overlay", QRectF(376, 102, 122, 22), "Toggle crosshair")
        self.button(p, "act:next", QRectF(376, 130, 122, 22), "Next profile")
        self.button(p, "act:zoom", QRectF(376, 158, 122, 22), "Zoom window")
        self.txt(p, 376, 188, 124, 36, "Hotkeys keep working while you play.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.sect(p, 3.5)
        self.card(p, BOTTOM)
        self.txt(p, 78, 244, 424, 30, "Closing this window keeps Crosshair running in the tray. Right-click the tray icon to quit.",
                 6.3, T["muted"], 50, Qt.AlignVCenter | Qt.AlignLeft)

    def page_crosshair(self, p):
        c = self.cfg
        self.sect(p, 1.5)
        self.card(p, LEFT, "Style", "5 styles")
        for i, shape in enumerate(STYLE_SHAPES):
            self.style_button(p, shape, QRectF(78 + 55 * i, 100, 51, 20))
        self.sect(p, 2.5)
        self.label(p, 78, 138, "Color")
        self.color_pill(p, 150, 138, c["color"], "color", 84)
        self.label(p, 78, 156, "Size")
        self.slider(p, "size", 130, 322, 156, c["size"], *RANGES["size"], lambda v: c.set("size", v))
        self.label(p, 78, 172, "Thickness")
        self.slider(p, "thickness", 130, 322, 172, c["thickness"], *RANGES["thickness"], lambda v: c.set("thickness", v))
        self.label(p, 78, 188, "Opacity")
        self.slider(p, "opacity", 130, 322, 188, c["opacity"], *RANGES["opacity"], lambda v: c.set("opacity", v), f"{c['opacity']}%")
        self.label(p, 78, 204, "Center gap")
        self.slider(p, "gap", 130, 322, 204, c["gap"], *RANGES["gap"], lambda v: c.set("gap", v))
        self.sect(p, 3.0)
        self.card(p, RIGHT, "Live preview")
        box = QRectF(376, 100, 122, 58)
        rr(p, box, 4, None, fade(T["text"], 0.5), 0.8)
        self.crosshair_preview(p, box.center().x(), box.center().y())
        self.toggle_row_at(p, 376, 172, "Enabled", "tog:overlay", 498)
        self.toggle_row_at(p, 376, 190, "Center dot", "tog:dot", 498)
        self.toggle_row_at(p, 376, 208, "Outline", "tog:outline", 498)
        self.sect(p, 3.8)
        self.card(p, BOTTOM)
        self.label(p, 78, 259, "Hotkey")
        self.hotkey_pill(p, "hotkey", 130, 250, c["hotkey"])
        self.txt(p, 236, 246, 160, 26, "Press it in any game to show or hide the crosshair.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignVCenter) | int(Qt.TextWordWrap))
        self.button(p, "reset:fx", QRectF(404, 250, 96, 18), "Reset crosshair")
        if self.hk_err:
            self.txt(p, 130, 268, 270, 9, self.hk_err, 5.8, T["danger"], 57)
        self.crosshair_extra(p)

    def crosshair_extra(self, p):
        """Нижняя часть вкладки Crosshair (доступна прокруткой): библиотека прицелов и рисование своего."""
        c = self.cfg
        self.sect(p, 4.0)
        self.card(p, LIB_CARD, "Library", f"{len(LIBRARY)} crosshairs")
        for i, (name, prm) in enumerate(LIBRARY):
            x, y = 78 + 71.2 * (i % 6), 306 + 43 * (i // 6)
            rect = QRectF(x, y, 64, 39)
            hid = f"lib:{i}"
            self.reg(hid, x, y, 64, 39)
            h, on = self.hov(hid), all(c[k] == v for k, v in prm.items())
            rr(p, rect, 4, fade(T["text"], 0.08 * h + (0.10 if on else 0)), T["accent"] if on else fade(T["text"], 0.3),
               0.9 if on else 0.7)
            pc = dict(c.data)
            pc.update(prm)
            pc["size"], pc["gap"] = pc["size"] * 0.7, pc["gap"] * 0.7
            if pc["shape"] == "custom":
                pc["size"], pc["gap"] = 16, 0
            pc["thickness"] = max(0.5, pc["thickness"] * 0.7)
            pc["cell_px"] = min(pc["cell_px"] * 0.9, 1.8)
            paint_crosshair(p, build_path(pc, x + 32, y + 14, 1e6), c, 0.6)
            self.txt(p, x, y + 26, 64, 11, name, 5.7, T["text"] if on else T["muted"], 57, Qt.AlignCenter)
        self.sect(p, 4.5)
        self.card(p, DRAW_CARD, "Draw your own")
        side = GRID * GCELL
        rr(p, QRectF(GX0 - 1.5, GY0 - 1.5, side + 3, side + 3), 2, fade(T["text"], 0.04), fade(T["text"], 0.4), 0.7)
        self.reg("grid:draw", GX0, GY0, side, side)
        p.setPen(QPen(fade(T["text"], 0.08), 0.4))
        for i in range(1, GRID):
            p.drawLine(QPointF(GX0 + i * GCELL, GY0), QPointF(GX0 + i * GCELL, GY0 + side))
            p.drawLine(QPointF(GX0, GY0 + i * GCELL), QPointF(GX0 + side, GY0 + i * GCELL))
        mid = GRID // 2
        rr(p, QRectF(GX0 + mid * GCELL, GY0 + mid * GCELL, GCELL, GCELL), 0, None, fade(T["text"], 0.45), 0.6)
        p.setPen(Qt.NoPen)
        p.setBrush(T["accent"])
        for i in self.grid_cells():
            p.drawRect(QRectF(GX0 + (i % GRID) * GCELL, GY0 + (i // GRID) * GCELL, GCELL, GCELL))
        self.label(p, 206, 426, "Pixel size")
        self.slider(p, "cell_px", 206, 316, 442, c["cell_px"], *RANGES["cell_px"], lambda v: c.set("cell_px", v))
        self.toggle_row_at(p, 206, 464, "Symmetry", "tog:sym", 350)
        self.button(p, "draw:clear", QRectF(206, 480, 68, 18), "Clear")
        self.button(p, "draw:center", QRectF(280, 480, 68, 18), "Center dot")
        self.txt(p, 206, 504, 150, 30, "Click or drag to draw, right-click to erase.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        box = QRectF(376, 418, 122, 58)
        rr(p, box, 4, None, fade(T["text"], 0.5), 0.8)
        self.crosshair_preview(p, box.center().x(), box.center().y())
        self.txt(p, 376, 484, 124, 52, "The drawing is saved with the crosshair — store it in Profiles. Color, opacity and outline still apply.",
                 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))

    def grid_cells(self):
        """Что сейчас показано в сетке: рисунок или растеризованный готовый прицел."""
        return set(shape_cells(self.cfg)[0])

    def _to_custom(self, **kw):
        """Переход на свой прицел: если рисовать начали с готовой формы, она остаётся в сетке и правится дальше
        (Size/Gap сбрасываются: 16 / 0 = рисунок 1:1)."""
        if self.cfg["shape"] != "custom":
            kw.update(shape="custom", size=16, gap=0, cell_px=shape_cells(self.cfg)[1])
        return kw

    def _grid_apply(self, pt, value):
        gx, gy = int((pt.x() - GX0) // GCELL), int((pt.y() + self._sc - GY0) // GCELL)
        if not (0 <= gx < GRID and 0 <= gy < GRID):
            return
        pts = {(gx, gy)}
        if self.draw_sym:
            pts |= {(GRID - 1 - gx, gy), (gx, GRID - 1 - gy), (GRID - 1 - gx, GRID - 1 - gy)}
        idx = {y * GRID + x for x, y in pts}
        cells = self.grid_cells()
        self.cfg.set_many(**self._to_custom(cells=sorted(cells | idx if value else cells - idx)))

    def toggle_row_at(self, p, x, cy, title, hid, x1):
        self.label(p, x, cy, title)
        self.toggle(p, hid, x1 - 26, cy - 6.5)

    # ── Display ──
    def tw(self, text, size, weight=50):
        return QFontMetricsF(ui_font(size * self.s, weight)).horizontalAdvance(text) / self.s

    @staticmethod
    def dp_fmt(name, val):
        if name in ("bright", "contrast"):
            return f"{val}%"
        if name == "gamma":
            return f"{val / 100:.2f}"
        return str(val).replace("-", "−")

    def dp_looks(self):
        """Строки списка сцен: (название, значения, сцена)."""
        if self.cfg["dp_set"] == "My looks":
            return [(l["name"], l, "balanced") for l in self.cfg["dp_looks"]]
        return DP_PRESETS[self.cfg["dp_set"]]

    def draw_scene(self, p, rect, scene, sat):
        top, mid, g0, g1 = [sat_color(QColor(h), sat) for h in SCENES[scene]]
        clip = QPainterPath()
        clip.addRoundedRect(rect, 3, 3)
        hz = rect.y() + rect.height() * 0.55
        p.save()
        p.setClipPath(clip)
        p.fillRect(QRectF(rect.x(), rect.y(), rect.width(), hz - rect.y()), QBrush(vgrad(rect.y(), hz, top, mid)))
        p.fillRect(QRectF(rect.x(), hz, rect.width(), rect.bottom() - hz), QBrush(vgrad(hz, rect.bottom(), g0, g1)))
        if scene == "forest":
            for k in range(4):
                x = rect.x() + 4 + k * 7
                tree = QPainterPath()
                tree.addPolygon(QPolygonF([QPointF(x, hz - 6), QPointF(x - 3.5, hz + 4), QPointF(x + 3.5, hz + 4)]))
                tree.closeSubpath()
                fill_path(p, tree, g1)
        elif scene == "desert":
            fill_path(p, circle_path(rect.right() - 7, rect.y() + 5, 2.6), QColor("#fff3c2"))
            fill_path(p, circle_path(rect.x() + 10, hz + 8, 10), g1)
        else:
            fill_path(p, circle_path(rect.x() + rect.width() * 0.35, hz + 9, 13), g1)
        p.restore()
        rr(p, rect, 3, None, fade(T["text"], 0.25), 0.6)

    def sat_bar(self, p, x, y, w, val):
        rr(p, QRectF(x, y, w, 2.4), 1.2, fade(T["text"], 0.18))
        wh = w * min(val, 100) / 300.0
        rr(p, QRectF(x, y, wh, 2.4), 1.2, T["accent"])
        if val > 100:
            rr(p, QRectF(x + wh, y, w * (val - 100) / 300.0, 2.4), 1.2, rainbow(x + wh, x + w * val / 300.0))

    def page_display(self, p):
        c = self.cfg
        self.sect(p, 1.5)
        for card, name, title, note, marks in (
                (SAT_CARD, "sat", "Saturation", "100 is the game as it ships", (0, 100, 200, 300)),
                (VIB_CARD, "vib", "Vibrance", "100 is neutral", (0, 100, 350))):
            key = "dp_" + name
            val, (lo, hi) = c[key], RANGES[key]
            self.card(p, card, title, note)
            self.txt(p, card.x() + 10, card.y() + 17, 150, 28, str(val), 17, T["text"], 75)
            self.txt(p, card.x() + 11 + self.tw(str(val), 17, 75), card.y() + 28, 20, 16, "%", 9, T["muted"], 57)
            x0, x1, cy = card.x() + 10, card.right() - 10, card.y() + 52
            self.slider(p, "dp" + name, x0, x1, cy, val, lo, hi, lambda v, k=key: c.set(k, v),
                        mark=100, rainbow_fill=(name == "sat"), show_text=False)
            for m in marks:
                mx = x0 + HANDLE_R + (m - lo) / float(hi - lo) * (x1 - x0 - 2 * HANDLE_R)
                al = Qt.AlignCenter if 0 < m < hi else (Qt.AlignLeft if m == lo else Qt.AlignRight)
                bx = mx - 15 if al == Qt.AlignCenter else (x0 if al == Qt.AlignLeft else x1 - 30)
                self.txt(p, bx, cy + 6, 30, 10, str(m), 5.6, T["muted"], 50, al | Qt.AlignVCenter)

        self.sect(p, 2.5)
        self.card(p, FINE_CARD, "Fine tune")
        self.button(p, "dp:cmp", QRectF(208, 162, 56, 15), "Compare", self.v("dp:cmp"), 5.8)
        self.button(p, "dp:reset", QRectF(268, 162, 54, 15), "Reset", 0.0, 5.8)
        self.txt(p, 78, 179, 244, 20, "Contrast, highlights and shadows also change how dark it looks, not just gamma.",
                 5.6, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        cols = ((78.0, (("bright", "Brightness"), ("contrast", "Contrast"), ("high", "Highlights"),
                        ("blacks", "Blacks"), ("stint", "Shadow tint"))),
                (206.0, (("gamma", "Gamma"), ("temp", "Temperature"), ("shad", "Shadows"),
                         ("whites", "Whites"), ("htint", "Highlight tint"))))
        for x, items in cols:
            for i, (name, title) in enumerate(items):
                y, key = 210 + 27 * i, "dp_" + name
                val, (lo, hi) = c[key], RANGES[key]
                self.txt(p, x, y - 6, 74, 12, title, 6.5, T["muted"], 50)
                self.txt(p, x + 54, y - 6, 60, 12, self.dp_fmt(name, val), 6.8, T["text"], 75, Qt.AlignVCenter | Qt.AlignRight)
                self.slider(p, "dp" + name, x, x + 114, y + 11, val, lo, hi, lambda v, k=key: c.set(k, v),
                            mark=DP_DEFAULT[name], bipolar=True, show_text=False)

        self.sect(p, 3.2)
        self.card(p, SCENE_CARD, "Scene presets")
        self.button(p, "dp:save", QRectF(436, 162, 64, 15), "Save look", 0.0, 5.8)
        box = QRectF(344, 182, 154, 18)
        self.reg("dp:set", box.x(), box.y(), box.width(), box.height())
        h = self.hov("dp:set")
        rr(p, box, 4, fade(T["text"], 0.05 + 0.06 * h), fade(T["text"], 0.45), 0.8)
        self.txt(p, 352, 182, 120, 18, c["dp_set"], 6.6, T["text"], 57)
        p.setPen(QPen(T["text"], 1.0, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawPolyline(QPolygonF([QPointF(484, 189.5), QPointF(487, 192.5), QPointF(490, 189.5)]))
        looks = self.dp_looks()
        if not looks:
            self.txt(p, 344, 210, 154, 40, "No saved looks yet. Set the sliders and press Save look.", 5.9, T["muted"], 50,
                     int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        mine = c["dp_set"] == "My looks"
        for i, (name, vals, scene) in enumerate(looks[:MAX_LOOKS]):
            y = 206 + 24 * i
            full = {k: vals.get(k, DP_DEFAULT[k]) for k in DP_NAMES}
            hid = f"dp:look:{i}"
            self.reg(hid, 340, y, 164, 22)
            hv = self.hov(hid)
            active = all(c["dp_" + k] == full[k] for k in DP_NAMES)
            rr(p, QRectF(340, y, 164, 22), 4, fade(T["text"], 0.07 if active else 0.05 * hv))
            if active:
                rr(p, QRectF(337, y + 5, 2, 12), 1, T["accent"])
            self.draw_scene(p, QRectF(344, y + 2.5, 28, 17), scene, min(2.6, dp_sat_factor(full)))
            self.txt(p, 378, y + 1, 70, 11, name, 6.6, T["text"], 63 if active else 57)
            self.txt(p, 448, y + 1, 38, 11, f"{full['sat']}%", 6.2, T["muted"], 50, Qt.AlignVCenter | Qt.AlignRight)
            self.sat_bar(p, 378, y + 15, 108, full["sat"])
            if mine:
                self.small_button(p, f"dp:del:{i}", QRectF(489, y + 4, 12, 12), draw_close)

    def draw_macro_status(self, p):
        """Справа в заголовке вкладки Macro: включён ли макрос и какой режим выбран."""
        green = QColor("#3ddc84")
        state = self.macro.state if self.macro else "off"
        text, col = {"ready": ("Ready", green), "running": ("Running", green), "off": ("Off", T["muted"]),
                     "unsupported": ("Windows only", T["danger"])}[state]
        p.setPen(QPen(col, 1.1, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QPointF(414, 54), 5.2, 5.2)
        if col == green:
            p.drawPolyline(QPolygonF([QPointF(411.6, 54.2), QPointF(413.4, 56.0), QPointF(416.6, 52.2)]))
        else:
            p.drawLine(QPointF(411.8, 54), QPointF(416.2, 54))
        self.txt(p, 424, 44, 80, 10, text, 7.2, T["text"], 75)
        self.txt(p, 424, 55, 82, 9, MACRO_NAMES[self.cfg["macro_mode"]], 5.8, T["muted"], 50)

    # ── Macro ──
    def page_macro(self, p):
        c = self.cfg
        state = self.macro.state if self.macro else "off"
        self.sect(p, 1.5)
        for i, m in enumerate(MACRO_MODES):                                       # четыре режима
            hid = f"mac:mode:{m}"
            self.button(p, hid, QRectF(68 + 111.5 * i, 80, 105.5, 24), MACRO_NAMES[m], self.v(hid), 6.8)
        self.sect(p, 2.0)
        act = QRectF(68, 110, 218, 46)                                            # активный режим
        self.card(p, act)
        self.txt(p, 78, 115, 200, 10, "Active mode", 5.8, T["muted"], 50)
        self.txt(p, 78, 124, 200, 14, MACRO_NAMES[c["macro_mode"]], 9.6, T["text"], 75)
        self.txt(p, 78, 140, 200, 12, MACRO_HINTS[c["macro_mode"]], 5.5, T["muted"], 50)
        key = QRectF(290, 110, 104, 46)                                           # клавиша включения
        self.card(p, key)
        self.txt(p, 300, 115, 90, 10, "Toggle key", 5.8, T["muted"], 50)
        self.hotkey_pill(p, "macro_toggle", 294, 130, c["macro_toggle"])
        st = QRectF(398, 110, 110, 46)                                            # статус (клик — вкл/выкл)
        self.reg("mac:toggle", st.x(), st.y(), st.width(), st.height())
        rr(p, st, 6, mixc(T["card"], T["text"], 0.05 * self.hov("mac:toggle")), T["card_border"])
        text, col = {"ready": ("Ready", QColor("#3ddc84")), "running": ("Running", QColor("#3ddc84")),
                     "off": ("Off", T["muted"]), "unsupported": ("Windows only", T["danger"])}[state]
        self.txt(p, 408, 115, 94, 10, "Status", 5.8, T["muted"], 50)
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawEllipse(QPointF(411.5, 133), 3.0, 3.0)
        self.txt(p, 418, 127, 86, 12, text, 8.6, T["text"], 75)
        self.txt(p, 408, 141, 96, 10, "click to switch", 5.4, T["muted"], 50)
        self.sect(p, 3.0)
        self.card(p, QRectF(68, 162, 440, 118), "Quick settings",
                  None if self.hk_err else "set to your Fortnite edit key · Auto Confirm Edits: Edit")
        if self.hk_err:
            self.txt(p, 78, 167, 420, 12, self.hk_err, 5.8, T["danger"], 57, Qt.AlignVCenter | Qt.AlignRight)
        self.label(p, 78, 191, "Edit key", 6.6)
        self.hotkey_pill(p, "macro_key1", 124, 182, c["macro_key1"])
        self.toggle_row_at(p, 78, 208, "Hold repeat", "tog:mrep", 180)
        self.sect(p, 3.5)
        for cy, name, hid, key_ in ((229, "Edit speed", "mdl", "macro_delay"), (248, "Click hold", "mhd", "macro_hold"),
                                    (267, "Drag start", "mdr", "macro_drag")):
            self.label(p, 78, cy, name, 6.6)
            self.slider(p, hid, 150, 430, cy, c[key_], *RANGES[key_], lambda v, k=key_: c.set(k, v),
                        f"{c[key_]} ms", mark=DEFAULTS[key_])

    def page_zoom(self, p):
        c = self.cfg
        z = c["zoom_level"]
        self.sect(p, 1.5)
        self.card(p, LEFT, "Zoom level", "2× · 4× · 8× · 16×")
        for i, lvl in enumerate(ZOOM_LEVELS):
            self.button(p, f"zl:{lvl}", QRectF(78 + 69 * i, 100, 63, 24), f"{lvl}×", self.v(f"zl:{lvl}"), 7.6)
        self.toggle_row(p, 146, "Smooth image", "tog:zsmooth")
        self.sect(p, 2.5)
        self.button(p, "zoom:toggle", QRectF(78, 164, 130, 20), "Show / hide window")
        self.button(p, "zoom:reset", QRectF(214, 164, 100, 20), "Reset position")
        self.txt(p, 78, 192, 274, 36, "Drag the window to move it, pull its edges to resize, use the mouse wheel to change the zoom.",
                 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.sect(p, 3.0)
        self.card(p, RIGHT, "Magnifier")
        p.setPen(QPen(T["text"], 2.6))
        p.setBrush(fade(T["text"], 0.08))
        p.drawEllipse(QPointF(432, 130), 19, 19)
        p.setPen(QPen(T["text"], 4.0, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(QPointF(446, 144), QPointF(458, 156))
        self.txt(p, 413, 121, 38, 18, f"{z}×", 10, T["text"], 75, Qt.AlignCenter)
        self.toggle_row_at(p, 376, 196, "Enabled", "tog:zoom", 498)
        self.sect(p, 3.8)
        self.card(p, BOTTOM)
        self.label(p, 78, 259, "Hotkey")
        self.hotkey_pill(p, "zoom_hotkey", 130, 250, c["zoom_hotkey"])
        self.txt(p, 236, 246, 260, 26, "Shows the center of the screen enlarged. Needs Windows 10 2004 or newer to hide itself from the capture.",
                 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignVCenter) | int(Qt.TextWordWrap))
        if self.hk_err:
            self.txt(p, 130, 268, 270, 9, self.hk_err, 5.8, T["danger"], 57)

    # ── Motion Blur ──
    def showEvent(self, e):
        super().showEvent(e)
        self._mb_sync_timer()

    def hideEvent(self, e):
        super().hideEvent(e)
        self._mb_sync_timer()

    def _mb_sync_timer(self):
        on = self.page == MB_PAGE and self.isVisible() and not self.isMinimized()
        if on and not self.mb_timer.isActive():
            self._mb_last = time.perf_counter()
            self.mb_prev.advance(0.016, self.cfg)          # первый кадр предпросмотра готов сразу
            self.mb_timer.start()
        elif not on and self.mb_timer.isActive():
            self.mb_timer.stop()

    def _mb_tick(self):
        now = time.perf_counter()
        self.mb_prev.advance(now - self._mb_last, self.cfg)
        self._mb_last = now
        self.update()

    @staticmethod
    def mb_status_text(state, strength):
        if state == "running":
            return "Active", QColor("#3ddc84")
        if state == "paused":
            return "Paused · intensity 0", T["muted"]
        if state == "starting":
            return "Starting…", QColor("#3ddc84")
        if state == "unsupported":
            return "Not supported here", T["danger"]
        if state == "error":
            return "Capture unavailable", T["danger"]
        return "Off", T["muted"]

    def page_motion_blur(self, p):
        c = self.cfg
        state, strength, fps, ms = self.blur.status() if self.blur else ("off", 0.0, 0.0, 0.0)
        self.sect(p, 1.5)
        self.card(p, LEFT, "Motion blur", "frame blending · only where the image moves")
        self.toggle_row(p, 106, "Enabled", "tog:mb")
        self.sect(p, 2.0)
        self.label(p, 78, 128, "Intensity")
        self.slider(p, "mbi", 130, 322, 128, c["mb_intensity"], *RANGES["mb_intensity"],
                    lambda v: c.set("mb_intensity", v), f"{c['mb_intensity']}%")
        self.label(p, 78, 148, "Reaction")
        self.slider(p, "mbs", 130, 322, 148, c["mb_sensitivity"], *RANGES["mb_sensitivity"],
                    lambda v: c.set("mb_sensitivity", v), f"{c['mb_sensitivity']}%")
        self.label(p, 78, 168, "Smoothness")
        self.slider(p, "mbf", 130, 322, 168, c["mb_fade"], *RANGES["mb_fade"],
                    lambda v: c.set("mb_fade", v), f"{c['mb_fade']}%")
        self.sect(p, 2.6)
        self.label(p, 78, 199, "Update rate")
        for i, r in enumerate(MB_RATES):
            self.button(p, f"mr:{r}", QRectF(138 + 37 * i, 190, 34, 18), f"{r} Hz", self.v(f"mr:{r}"), 6.2)
        self.sect(p, 3.0)
        self.card(p, RIGHT, "Live preview")
        box = QRectF(376, 100, 122, 52)
        clip = QPainterPath()
        clip.addRoundedRect(box, 4, 4)
        p.save()
        p.setClipPath(clip)
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        p.drawImage(box, self.mb_prev.out)
        p.restore()
        rr(p, box, 4, None, fade(T["text"], 0.5), 0.8)
        text, col = self.mb_status_text(state, strength)
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawEllipse(QPointF(380.5, 169), 3.0, 3.0)
        self.txt(p, 388, 163, 112, 12, text, 6.8, T["text"], 63)
        if state == "running":
            self.txt(p, 376, 175, 122, 10, f"{fps:.0f} fps · {ms:.1f} ms per frame", 5.6, T["muted"], 50)
        self.txt(p, 376, 190, 124, 36, "The preview shows your settings on a test pattern.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.sect(p, 3.8)
        self.card(p, BOTTOM)
        if state == "unsupported":
            note, ncol = "Windows 10 2004 or newer is required: the effect must hide its own window from the capture.", T["danger"]
        else:
            note, ncol = ("Blends the last few screen frames, only where the image changes; the rest stays untouched. "
                          "Nothing is injected into the game. Use Windowed Fullscreen. Moving areas are ~1–2 frames behind. "
                          "Intensity 0 or switching off stops screen capture completely.", T["muted"])
        self.txt(p, 78, 244, 424, 30, note, 5.9, ncol, 50, int(Qt.AlignLeft) | int(Qt.AlignVCenter) | int(Qt.TextWordWrap))

    def page_profiles(self, p):
        c = self.cfg
        profs = c["profiles"]
        self.sect(p, 1.5)
        self.card(p, LEFT, "Saved crosshairs", f"{len(profs)} of {MAX_PROFILES}")
        if not profs:
            self.txt(p, 78, 104, 274, 100, "No profiles yet.\nPress “New profile” to save the current crosshair.",
                     6.8, T["muted"], 50, Qt.AlignCenter)
        active = c.active_profile()
        for i, pr in enumerate(profs):
            self.sect(p, 1.8 + min(i, 5) * 0.35)
            y = 103 + 21 * i                                     # ниже заголовка карточки (он занимает y 85–97)
            rect = QRectF(76, y, 276, 19)
            hid = f"pf:apply:{i}"
            self.reg(hid, 76, y, 276, 19)
            h, on = self.hov(hid), i == active
            rr(p, rect, 3.5, fade(T["text"], 0.08 * h + (0.10 if on else 0)), T["accent"] if on else fade(T["text"], 0.3), 0.9 if on else 0.7)
            p.setPen(QPen(T["swatch_border"], 0.7))
            p.setBrush(QColor(pr["color"]))
            p.drawEllipse(QPointF(86, y + 9.5), 3.4, 3.4)
            self.txt(p, 95, y, 100, 19, pr["name"], 6.9, T["text"], 63)
            self.txt(p, 192, y, 84, 19, f"{SHAPES[pr['shape']]} · {pr['size']} · {pr['thickness']}", 5.8, T["muted"], 50)
            if on:
                self.txt(p, 270, y, 40, 19, "Active", 5.9, T["text"], 75, Qt.AlignVCenter | Qt.AlignRight)
            self.small_button(p, f"pf:save:{i}", QRectF(316, y + 1.5, 16, 16), draw_save)
            self.small_button(p, f"pf:del:{i}", QRectF(334, y + 1.5, 16, 16), draw_close)
        self.sect(p, 3.0)
        self.card(p, RIGHT, "Manage")
        can_add = len(profs) < MAX_PROFILES
        if can_add:
            self.button(p, "pf:new", QRectF(376, 102, 122, 22), "+  New profile")
        else:
            rr(p, QRectF(376, 102, 122, 22), 3.5, None, fade(T["text"], 0.25), 0.8)
            self.txt(p, 376, 102, 122, 22, "Limit reached", 6.4, T["muted"], 57, Qt.AlignCenter)
        self.txt(p, 376, 132, 124, 90, "Click a profile to apply it. Double-click to rename. "
                 "The disk icon overwrites it with the current crosshair.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.sect(p, 3.8)
        self.card(p, BOTTOM)
        self.label(p, 78, 259, "Next profile hotkey")
        self.hotkey_pill(p, "hotkey_next", 200, 250, c["hotkey_next"])
        self.txt(p, 306, 246, 190, 26, "Cycles through your saved profiles, also in games.", 5.9, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignVCenter) | int(Qt.TextWordWrap))
        if self.hk_err:
            self.txt(p, 200, 268, 270, 9, self.hk_err, 5.8, T["danger"], 57)

    def theme_tile(self, p, name, rect):
        hid = "thm:" + name
        self.reg(hid, rect.x(), rect.y(), rect.width(), rect.height() + 12)
        k, hv = self.v(hid), self.hov(hid)
        th = theme_for(name, self.cfg)
        r = rect.translated(0, -1.0 * hv)
        clip = QPainterPath()
        clip.addRoundedRect(r, 4, 4)
        p.save()
        p.setClipPath(clip)
        p.fillRect(r, th["bg_mid"])
        p.fillRect(QRectF(r.x(), r.y(), 12, r.height()), rgba(0, 0, 0, 50) if th["dark"] else rgba(0, 0, 0, 14))
        rr(p, QRectF(r.x() + 16, r.y() + 5, r.width() - 21, r.height() - 10), 3, th["card"], th["card_border"], 0.4)
        rr(p, QRectF(r.x() + 20, r.y() + 10, r.width() * 0.4, 3), 1.5, fade(th["text"], 0.85))
        rr(p, QRectF(r.x() + 20, r.y() + 19, r.width() - 29, 3), 1.5, th["track"])
        rr(p, QRectF(r.x() + 20, r.y() + 19, (r.width() - 29) * 0.55, 3), 1.5, th["accent"])
        p.restore()
        rr(p, r, 4, None, mixc(fade(T["text"], 0.45), T["accent"], k), 0.8 + 0.9 * k)
        self.txt(p, rect.x(), rect.bottom() + 1, rect.width(), 10, THEMES[name][0], 6.2,
                 mixc(T["muted"], T["text"], max(k, hv)), 57, Qt.AlignCenter)

    def page_customize(self, p):
        c = self.cfg
        self.sect(p, 1.5)
        self.card(p, QRectF(LEFT.x(), LEFT.y(), LEFT.width(), 144), "Theme", "4 themes")
        for i, name in enumerate(THEMES):
            self.theme_tile(p, name, QRectF(78 + 70 * i, 100, 64, 36))
        self.sect(p, 2.5)
        self.label(p, 78, 160, "Custom colors", 6.6, T["muted"], 57)
        for i, (key, title) in enumerate((("custom_accent", "Accent"), ("custom_bg", "Background"), ("custom_text", "Text"))):
            cy = 178 + 18 * i
            self.label(p, 78, cy, title)
            self.color_pill(p, 160, cy, c[key], key, 84)
        self.sect(p, 3.0)
        self.card(p, QRectF(RIGHT.x(), RIGHT.y(), RIGHT.width(), 144), "Preview")
        r = QRectF(376, 102, 122, 64)
        rr(p, r, 4, T["bg_mid"], fade(T["text"], 0.4), 0.7)
        p.fillRect(QRectF(r.x() + 0.5, r.y() + 0.5, 14, r.height() - 1), rgba(0, 0, 0, 50) if T["dark"] else rgba(0, 0, 0, 14))
        rr(p, QRectF(r.x() + 20, r.y() + 7, r.width() - 26, r.height() - 14), 3, T["card"], T["card_border"], 0.5)
        rr(p, QRectF(r.x() + 25, r.y() + 14, 44, 3.5), 1.7, fade(T["text"], 0.85))
        rr(p, QRectF(r.x() + 25, r.y() + 26, r.width() - 36, 3), 1.5, T["track"])
        rr(p, QRectF(r.x() + 25, r.y() + 26, (r.width() - 36) * 0.6, 3), 1.5, T["accent"])
        rr(p, QRectF(r.x() + 25, r.y() + 38, 38, 12), 3, T["accent"])
        self.txt(p, 376, 172, 122, 14, THEMES[c["theme"]][0], 9, T["text"], 75)
        self.button(p, "reset:theme", QRectF(376, 196, 122, 22), "Reset theme")
        self.sect(p, 3.8)
        self.card(p, QRectF(BOTTOM.x(), 230, BOTTOM.width(), 50))
        self.label(p, 78, 245, "Tab animation")
        for i, mode in enumerate(PAGE_ANIMS):
            self.button(p, f"pa:{mode}", QRectF(168 + 66 * i, 236, 62, 18), PAGE_ANIM_NAMES[i], self.v("pa:" + mode))
        self.label(p, 78, 267, "Animation speed")
        self.slider(p, "anis", 168, 452, 267, c["anim_speed"], *RANGES["anim_speed"],
                    lambda v: c.set("anim_speed", v), f"{c['anim_speed'] / 100.0:.1f}x")

    def page_more(self, p):
        self.sect(p, 1.5)
        self.card(p, LEFT, "About")
        self.txt(p, 78, 98, 270, 14, f"{BRAND} Overlay  {VERSION}", 8.4, T["text"], 75)
        body = ("A transparent, click-through window drawn above everything else. It never takes input, "
                "does not touch other programs and uses no game APIs or process injection.")
        self.txt(p, 78, 114, 274, 36, body, 6.3, T["text"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.txt(p, 78, 156, 274, 24, f"Settings file:\n{CONFIG_PATH}", 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop))
        self.txt(p, 78, 188, 274, 24, f"Error log (debug.bat shows errors live):\n{LOG_PATH}", 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignTop))
        self.sect(p, 2.5)
        self.card(p, RIGHT, "Startup & updates")
        self.label(p, 376, 112, "Launch with Windows", 6.5)
        self.toggle(p, "tog:auto", 472, 105.5)
        self.txt(p, 376, 120, 122, 20, "Starts minimized in the tray", 5.8, T["muted"], 50)
        self.label(p, 376, 156, "Auto-update", 6.5)
        self.toggle(p, "tog:upd", 472, 149.5)
        self.button(p, "act:update", QRectF(376, 171, 124, 15), "Checking…" if self.upd_busy else "Check for updates", 0.0, 6.2)
        self.txt(p, 376, 189, 124, 38, self.upd_text, 5.6, T["muted"], 50,
                 int(Qt.AlignLeft) | int(Qt.AlignTop) | int(Qt.TextWordWrap))
        self.sect(p, 3.8)
        self.card(p, BOTTOM)
        self.label(p, 78, 259, "Menu hotkey")
        self.hotkey_pill(p, "menu_hotkey", 150, 250, self.cfg["menu_hotkey"])
        self.txt(p, 256, 246, 244, 26, "Opens this window when it is closed (hides it when it is in front) — also in a game.",
                 5.9, T["muted"], 50, int(Qt.AlignLeft) | int(Qt.AlignVCenter) | int(Qt.TextWordWrap))
        if self.hk_err:
            self.txt(p, 150, 268, 270, 9, self.hk_err, 5.8, T["danger"], 57)

    # ── Отрисовка ──
    def _draw_content(self, p):
        self._sc = 0.0
        if self.page in SCROLL_MAX:
            self._sc = self.v("scroll")                          # заголовок прокручивается вместе с содержимым
            p.setTransform(self._base)
            p.setClipRect(VIEW, Qt.IntersectClip)                # не заходит на кнопки окна сверху
        self.sect(p, 1)
        self.draw_header(p)
        (self.page_overview, self.page_crosshair, self.page_zoom, self.page_motion_blur, self.page_display,
         self.page_macro, self.page_profiles, self.page_customize, self.page_more)[self.page](p)

    def _paint_zoom(self, p, clip, t):
        """Zoom: страница один раз рисуется в QPixmap, дальше кадры анимации — масштаб и прозрачность картинки.
        Так текст не растеризуется заново в дробном масштабе на каждом кадре (это и давало лаг)."""
        if self._zoom_pm is None:
            dpr = self.devicePixelRatioF()
            pm = QPixmap(round(self.width() * dpr), round(self.height() * dpr))
            pm.setDevicePixelRatio(dpr)
            pm.fill(Qt.transparent)
            q = QPainter(pm)
            q.setRenderHint(QPainter.Antialiasing)
            q.scale(self.s, self.s)
            q.translate(0, -TOP)
            q.setClipPath(clip)
            saved_base, n0, sl0 = self._base, len(self.hits), set(self._sl)
            self._base, self._snap = q.transform(), True
            try:
                self._draw_content(q)
            finally:
                self._base, self._snap = saved_base, False
                q.end()
            self._zoom_pm = pm
            self._zoom_hits = self.hits[n0:]
            self._zoom_sl = {k: v for k, v in self._sl.items() if k not in sl0}
            self._zoom_sc = self._sc
        else:
            self.hits.extend(self._zoom_hits)
            self._sl.update(self._zoom_sl)
            self._sc = self._zoom_sc
        lt = 1 - (1 - t) ** 3
        k = 0.93 + 0.07 * lt
        p.save()
        p.resetTransform()
        p.setOpacity(lt)
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        cx, cy = 288 * self.s, (158 - TOP) * self.s
        p.translate(cx, cy)
        p.scale(k, k)
        p.translate(-cx, -cy)
        p.drawPixmap(0, 0, self._zoom_pm)
        p.restore()
        p.setTransform(self._base)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        self.hits, self._sl = [], {}
        self._sc = 0.0                        # боковая панель и кнопки окна не зависят от прокрутки
        p.scale(self.s, self.s)
        p.translate(0, -TOP)
        clip = QPainterPath()
        clip.addRoundedRect(WIN, 8, 8)
        p.save()
        p.setClipPath(clip)
        p.fillRect(WIN, T["bg_mid"])
        p.fillRect(QRectF(WIN.left(), WIN.top(), SIDE_R - WIN.left(), WIN.height()), rgba(0, 0, 0, 48) if T["dark"] else rgba(0, 0, 0, 10))
        p.fillRect(QRectF(SIDE_R, WIN.top(), 0.7, WIN.height()), T["line"])
        p.restore()
        rr(p, WIN, 8, None, fade(T["text"], 0.16), 0.8)
        self._base = p.transform()
        self.draw_window_buttons(p)
        self.draw_sidebar(p)
        p.setClipPath(clip)                                     # при анимации содержимое не выходит за окно
        t = self.v("page", 1.0)
        if self.cfg["page_anim"] == "zoom" and t < 0.999:
            self._paint_zoom(p, clip, t)                        # быстрый путь: кадр страницы рисуется один раз
        else:
            self._zoom_pm = None
            self._draw_content(p)
        if self.page in SCROLL_MAX:                              # тонкая полоса прокрутки справа
            mx = SCROLL_MAX[self.page]
            p.setTransform(self._base)
            p.setOpacity(1.0)
            th = 198.0 * 202.0 / (202.0 + mx)
            rr(p, QRectF(510.2, 82 + (198.0 - th) * self._sc / mx, 1.8, th), 0.9, fade(T["text"], 0.30))
        p.resetTransform()
        p.setOpacity(1.0)
        f = self.v("fade", 0.0)
        if self._fade_pm is not None and f > 0.01:
            p.setOpacity(f)
            p.drawPixmap(0, 0, self._fade_pm)

    # ── Мышь и клавиатура ──
    def _pt(self, e):
        return QPointF(e.x() / self.s, e.y() / self.s + TOP)

    def _hit(self, pt):
        for rect, hid in reversed(self.hits):
            if rect.contains(pt):
                return hid
        return None

    def _set_slider(self, sid, x):
        info = self._sl.get(sid.split(":", 1)[1])
        if not info:
            return
        x0, x1, lo, hi, setter = info
        frac = max(0.0, min(1.0, (x - x0 - HANDLE_R) / (x1 - x0 - 2 * HANDLE_R)))
        setter(int(round(lo + frac * (hi - lo))))

    def mouseMoveEvent(self, e):
        pt = self._pt(e)
        if self.drag == "grid":
            self._grid_apply(pt, self._paint_val)
        elif self.drag:
            self._set_slider(self.drag, pt.x())
        hid = self._hit(pt)
        if hid != self.hover:
            if self.hover:
                self.go("hov:" + self.hover, 0.0, 0.0)
            if hid:
                self.go("hov:" + hid, 1.0, 0.0)
            self.hover = hid
            self.setCursor(Qt.PointingHandCursor if hid else Qt.ArrowCursor)

    def leaveEvent(self, e):
        if self.hover:
            self.go("hov:" + self.hover, 0.0, 0.0)
            self.hover = None
        super().leaveEvent(e)

    def mousePressEvent(self, e):
        if self.capturing in ("macro_toggle", "macro_key1", "macro_key2", "macro_confirm"):
            token = {Qt.LeftButton: "Mouse1", Qt.RightButton: "Mouse2", Qt.MiddleButton: "Mouse3",
                     Qt.XButton1: "Mouse4", Qt.XButton2: "Mouse5"}.get(e.button())
            # любая кнопка мыши привязывается; левая — повторным кликом по той же кнопке (клик мимо отменяет выбор)
            if token and (e.button() != Qt.LeftButton or self._hit(self._pt(e)) == self.capturing):
                target = self.capturing
                self._end_capture()
                if target == "macro_toggle":
                    self._apply_hotkey(target, token)
                else:
                    self.cfg.set(target, token)
                return
        if e.button() == Qt.RightButton:                         # ПКМ по сетке — стирать
            pt = self._pt(e)
            if self._hit(pt) == "grid:draw":
                self._paint_val, self.drag = False, "grid"
                self._grid_apply(pt, False)
            return
        if e.button() != Qt.LeftButton:
            return
        self.setFocus()
        pt = self._pt(e)
        hid = self._hit(pt)
        c = self.cfg
        if self.capturing and hid != self.capturing:
            self._end_capture()
        if hid is None:
            handle = self.windowHandle()
            if pt.y() < 34 and handle is not None and hasattr(handle, "startSystemMove"):
                handle.startSystemMove()
            return
        kind, _, arg = hid.partition(":")
        if hid == "win:min":
            self.showMinimized()
        elif hid == "win:close":
            self.dismiss()
        elif kind == "nav":
            self.set_page(int(arg))
        elif kind == "dp":
            self._display_click(arg)
        elif kind == "mac":
            if arg == "toggle":
                if self.macro:
                    self.macro.toggle()
            elif arg.startswith("mode:") and arg[5:] in MACRO_MODES:
                c.set("macro_mode", arg[5:])
        elif hid in TOGGLE_KEYS:
            key = TOGGLE_KEYS[hid]
            c.set(key, not c[key])
        elif kind == "lib":
            if arg.isdigit() and int(arg) < len(LIBRARY):
                c.set_many(**copy.deepcopy(LIBRARY[int(arg)][1]))
        elif hid == "grid:draw":
            cell = (int((pt.x() - GX0) // GCELL), int((pt.y() + self._sc - GY0) // GCELL))
            self._paint_val = (cell[1] * GRID + cell[0]) not in self.grid_cells()
            self.drag = "grid"
            self._grid_apply(pt, self._paint_val)
        elif hid == "tog:sym":
            self.draw_sym = not self.draw_sym
            self.refresh()
        elif hid == "draw:clear":
            c.set_many(**self._to_custom(cells=[]))
        elif hid == "draw:center":
            mid = (GRID // 2) * GRID + GRID // 2
            cells = self.grid_cells()
            c.set_many(**self._to_custom(cells=sorted(cells - {mid} if mid in cells else cells | {mid})))
        elif hid == "tog:auto":
            new = not c["autostart"]
            if set_autostart(new):
                c.set("autostart", new)
        elif hid == "act:update":
            self.check_updates()
        elif hid in ("hotkey", "hotkey_next", "zoom_hotkey", "menu_hotkey", "macro_toggle", "macro_key1", "macro_key2", "macro_confirm"):
            self._begin_capture(hid)
        elif kind == "pa":
            c.set("page_anim", arg)
            self.replay_page_anim()                              # сразу показываем выбранную анимацию
        elif kind == "sty":
            c.set("shape", arg)
        elif kind == "thm":
            c.set("theme", arg)
        elif kind == "zl":
            c.set("zoom_level", int(arg))
        elif kind == "mr":
            c.set("mb_fps", int(arg))
        elif kind == "slider":
            self.drag = hid
            self._set_slider(hid, pt.x())
        elif kind == "sw":
            self.pick_color(self.color_get(arg), lambda col, k=arg: self.color_set(k, col))
        elif kind == "pip":
            self.start_eyedropper(lambda col, k=arg: self.color_set(k, col))
        elif kind == "hex":
            self.begin_edit(arg)
        elif hid == "act:overlay":
            c.set("visible", not c["visible"])
        elif hid == "act:next":
            c.next_profile()
        elif hid == "act:zoom":
            if self.zoom:
                self.zoom.toggle()
        elif hid == "reset:fx":
            c.reset()
        elif hid == "reset:theme":
            c.set_many(theme="black", custom_accent=DEFAULTS["custom_accent"], custom_bg=DEFAULTS["custom_bg"],
                       custom_text=DEFAULTS["custom_text"])
        elif hid == "zoom:toggle":
            if self.zoom:
                self.zoom.toggle()
        elif hid == "zoom:reset":
            c.set_many(zoom_x=ZOOM_AUTO, zoom_y=ZOOM_AUTO, zoom_w=300, zoom_h=300)
        elif kind == "pf":
            action, _, idx = arg.partition(":")
            if action == "new":
                c.add_profile()
            elif idx.isdigit() and int(idx) < len(c["profiles"]):
                i = int(idx)
                if action == "apply":
                    c.apply_profile(i)
                elif action == "save":
                    c.save_profile(i)
                elif action == "del":
                    name = c["profiles"][i]["name"]
                    if confirm_dialog(self, "Delete profile", f"Delete “{name}”?", "Delete", "Cancel"):
                        c.delete_profile(i)

    def wheelEvent(self, e):
        mx = SCROLL_MAX.get(self.page)
        if not mx:
            return super().wheelEvent(e)
        self.end_edit()
        self.scroll_t = max(0.0, min(mx, self.scroll_t - e.angleDelta().y() / 120.0 * 36))
        self.go("scroll", self.scroll_t)

    def _display_click(self, arg):
        c = self.cfg
        act, _, idx = arg.partition(":")
        if act == "reset":
            c.reset_display()
            if self.display:
                self.display.bypass = False
                self.display.force_reset()                       # вернёт цвета, даже если их оставил прошлый запуск
                self.refresh()
        elif act == "cmp":
            if self.display:
                self.display.toggle_bypass()
                self.refresh()
        elif act == "save":
            c.save_look()
        elif act == "set":
            menu = QMenu(self)
            menu.setStyleSheet(menu_qss())
            for name in DP_SETS:
                act_ = menu.addAction(name)
                act_.setCheckable(True)
                act_.setChecked(name == c["dp_set"])
            chosen = menu.exec_(self.mapToGlobal(QPoint(round(344 * self.s), round((200 - self._sc - TOP) * self.s))))
            if chosen is not None:
                c.set("dp_set", chosen.text())
        elif act == "look" and idx.isdigit():
            looks = self.dp_looks()
            if int(idx) < len(looks):
                c.set_many(**{"dp_" + k: looks[int(idx)][1].get(k, DP_DEFAULT[k]) for k in DP_NAMES})
        elif act == "del" and idx.isdigit():
            c.delete_look(int(idx))

    # ── обновления ──
    def _set_upd_text(self, text):
        self.upd_text = text
        self._zoom_pm = None
        self.update()

    def check_updates(self):
        if self.upd_busy:
            return
        if not update_source_ok():
            self._set_upd_text("Update source is not configured in this build")
            return
        self.upd_busy = True
        self._set_upd_text("Checking for updates…")
        w = self.upd_worker = UpdateWorker()
        w.finished.connect(self._check_done)
        w.start()

    def _check_done(self):
        w = self.upd_worker
        self.upd_busy = False
        if w.error:
            self._set_upd_text(w.error)
        elif w.result is None:
            self.upd_info = None
            self._set_upd_text(f"Crosshair is up to date ({VERSION})")
        else:
            self.upd_info = w.result
            self._set_upd_text(f"Update {w.result['version']} is available")
            self.offer_update(w.result)

    def offer_update(self, info):
        block = update_blocker()
        if block:
            self._set_upd_text(block)
            return
        if not ask_install(info):
            return
        splash = SplashScreen(self.cfg)
        splash.show()
        ok, err = perform_update(info, splash)
        if ok:
            if _LOCK is not None:
                _LOCK.unlock()
            QApplication.quit()                              # установщик ждёт завершения этого процесса
            return
        splash.end_update()
        self._set_upd_text(f"Update failed: {err}")
        QMessageBox.warning(self, "Crosshair update", f"The update could not be installed:\n{err}\n\nThe installed version keeps working.")

    def mouseReleaseEvent(self, e):
        self.drag = None

    def mouseDoubleClickEvent(self, e):
        pt = self._pt(e)
        hid = self._hit(pt)
        if hid and hid.startswith("pf:apply:"):
            i, profs = int(hid.split(":")[2]), self.cfg["profiles"]
            if i < len(profs):
                dlg = QInputDialog(self, Qt.Dialog | Qt.WindowTitleHint | Qt.WindowSystemMenuHint | Qt.WindowCloseButtonHint)  # без «?»
                dlg.setStyleSheet(dialog_qss())
                dlg.setWindowIcon(make_tray_icon())
                dlg.setWindowTitle("Rename profile")
                dark_titlebar(dlg, T.get("dialog"), T.get("text"))   # заголовок в цвет темы приложения
                dlg.setLabelText("Profile name:")
                dlg.setTextValue(profs[i]["name"])
                if dlg.exec_() == QDialog.Accepted:
                    self.cfg.rename_profile(i, dlg.textValue())
        elif hid is None and pt.y() < 34:
            self.toggle_size()                                  # двойной клик по заголовку — увеличить/вернуть
        else:
            super().mouseDoubleClickEvent(e)

    def _begin_capture(self, name):
        self.capturing = name
        self.setFocus()
        self.grabKeyboard()
        self.update()

    def _end_capture(self):
        if self.capturing:
            self.releaseKeyboard()
            self.capturing = None
            self.update()

    def focusOutEvent(self, e):
        self._end_capture()
        super().focusOutEvent(e)

    def keyPressEvent(self, e):
        if not self.capturing:
            return super().keyPressEvent(e)
        key = e.key()
        if key == Qt.Key_Escape:
            return self._end_capture()
        mods_now = bool(e.modifiers() & (Qt.ControlModifier | Qt.ShiftModifier | Qt.AltModifier | Qt.MetaModifier))
        single = self.capturing in ("macro_key1", "macro_key2", "macro_confirm") or (
            self.capturing == "macro_toggle" and not (mods_now and key not in (Qt.Key_Shift, Qt.Key_Control, Qt.Key_Alt, Qt.Key_Meta)))
        if single:                                               # одна любая клавиша без сочетаний
            if self.capturing == "macro_toggle" and key in (Qt.Key_Shift, Qt.Key_Control, Qt.Key_Alt, Qt.Key_Meta):
                return                                           # для Toggle Ctrl/Shift/Alt — начало сочетания
            vk = e.nativeVirtualKey() if IS_WIN else 0
            if vk:
                name = macro_name(vk)
            elif Qt.Key_A <= key <= Qt.Key_Z or Qt.Key_0 <= key <= Qt.Key_9:
                name = chr(key)
            elif Qt.Key_F1 <= key <= Qt.Key_F24:
                name = f"F{key - Qt.Key_F1 + 1}"
            else:
                name = {Qt.Key_Space: "Space", Qt.Key_Shift: "Shift", Qt.Key_Control: "Ctrl", Qt.Key_Alt: "Alt"}.get(key)
            if name is None or macro_vk(name) is None:
                return
            target = self.capturing
            self._end_capture()
            if target == "macro_toggle":
                self._apply_hotkey(target, name)
            else:
                self.cfg.set(target, name)
            return
        if Qt.Key_A <= key <= Qt.Key_Z or Qt.Key_0 <= key <= Qt.Key_9:
            name = chr(key)
        elif Qt.Key_F1 <= key <= Qt.Key_F24:
            name = f"F{key - Qt.Key_F1 + 1}"
        else:
            return  # сами по себе Ctrl/Shift/Alt не считаются — ждём основную клавишу
        m = e.modifiers()
        parts = [n for flag, n in ((Qt.ControlModifier, "Ctrl"), (Qt.ShiftModifier, "Shift"),
                                   (Qt.AltModifier, "Alt"), (Qt.MetaModifier, "Win")) if m & flag]
        text = "+".join(parts + [name])
        if parse_hotkey(text) is None:
            return
        target = self.capturing
        self._end_capture()
        self._apply_hotkey(target, text)


# ───────────────────────────── Трей и запуск ─────────────────────────────
def make_tray_icon() -> QIcon:
    pm = QPixmap(128, 128)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing)
    draw_app_icon(p, 0, 0, 128)
    p.end()
    return QIcon(pm)


_SEEN = set()


def install_crash_handler():
    """Любая ошибка попадает в ~/crosshair_error.log и показывается окном (через pythonw она иначе невидима)."""
    def hook(exc_type, exc, tb):
        text = "".join(traceback.format_exception(exc_type, exc, tb))
        try:
            with open(LOG_PATH, "a", encoding="utf-8") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + text + "\n")
        except OSError:
            pass
        key = text.strip().splitlines()[-1] if text.strip() else ""
        if key not in _SEEN and len(_SEEN) < 3:          # одно окно на тип ошибки, без лавины
            _SEEN.add(key)
            try:
                QMessageBox.critical(None, "Crosshair — error", text[-1500:] + f"\n\nLog: {LOG_PATH}")
            except Exception:
                pass
        sys.__excepthook__(exc_type, exc, tb)
    sys.excepthook = hook


def notify_running_instance():
    """Если программа уже запущена — просим её показать окно."""
    sock = QLocalSocket()
    sock.connectToServer(SERVER_NAME)
    if sock.waitForConnected(400):
        sock.write(b"show")
        sock.flush()
        sock.waitForBytesWritten(400)
        sock.disconnectFromServer()
        return True
    return False


_FAULT_LOG = None
_LOCK = None


def main():
    global _FAULT_LOG, _LOCK
    install_crash_handler()
    try:                                                     # вылеты на уровне Qt/драйвера тоже попадут в журнал
        import faulthandler
        _FAULT_LOG = open(LOG_PATH, "a", encoding="utf-8")
        faulthandler.enable(_FAULT_LOG, all_threads=True)
    except Exception:
        pass
    # DPI: включаем масштабирование до создания QApplication.
    try:
        QApplication.setHighDpiScaleFactorRoundingPolicy(Qt.HighDpiScaleFactorRoundingPolicy.PassThrough)
    except AttributeError:
        pass
    QApplication.setAttribute(Qt.AA_EnableHighDpiScaling, True)
    QApplication.setAttribute(Qt.AA_UseHighDpiPixmaps, True)

    app = QApplication(sys.argv)
    app.setApplicationName("Crosshair Overlay")
    app.setFont(QFont("Segoe UI", 10))
    app.setQuitOnLastWindowClosed(False)

    lock = QLockFile(os.path.join(tempfile.gettempdir(), "crosshair_overlay.lock"))
    if not lock.tryLock(100):
        if not notify_running_instance():
            QMessageBox.information(None, "Crosshair",
                                    "The program is already running — look for its icon in the tray (near the clock).\n"
                                    "If you updated it, quit the old copy from the tray menu and start again.")
        sys.exit(0)
    _LOCK = lock

    if not QSystemTrayIcon.isSystemTrayAvailable():
        QMessageBox.critical(None, "Crosshair", "System tray is not available.")
        sys.exit(1)

    cfg = Config()
    apply_theme(cfg)
    splash = None
    if "--hidden" not in sys.argv:                           # при автозапуске в трей экран загрузки не нужен
        splash = SplashScreen(cfg)
        splash.show()
    cleanup_update_dir()
    splash = license_gate(cfg, splash)                       # без лицензии, подтверждённой сервером, программа не стартует
    check = None
    if cfg["auto_update"] and update_source_ok():            # проверка идёт в отдельном потоке, интерфейс не ждёт
        check = UpdateWorker()
        check.start()

    def stage(frac, text, pump=True):
        if splash is not None:
            splash.step(frac, text, pump)

    stage(0.10, "Загрузка настроек…")
    stage(0.25, "Подготовка оверлея…")
    overlay = Overlay(cfg)
    stage(0.45, "Загрузка окна лупы…")
    zoom = ZoomWindow(cfg)
    stage(0.60, "Загрузка Motion Blur…")
    blur = MotionBlur(cfg)
    blur.others = (overlay, zoom)
    display = DisplayFX(cfg)
    macro = MacroEngine(cfg)
    pending, upd_text = None, "Automatic checks are off" if not cfg["auto_update"] else "Not checked yet"
    if check is not None:
        stage(0.62, "Checking for updates…")
        end = time.monotonic() + UPDATE_CHECK_TIMEOUT + 1.0
        while not check.isFinished() and time.monotonic() < end:
            QApplication.processEvents()
            check.wait(15)
        if not check.isFinished():
            upd_text = "Update check timed out"
        elif check.error:
            upd_text = "Could not check for updates (offline?)"
        elif check.result is None:
            upd_text = f"Crosshair is up to date ({VERSION})"
        else:
            pending, upd_text = check.result, f"Update {check.result['version']} is available"
            if update_failures(pending["version"]) >= UPDATE_MAX_FAILS:     # защита от бесконечных неудачных попыток
                upd_text += " (earlier installs failed — use Check for updates)"
                pending = None
    if pending is not None and "--hidden" not in sys.argv:
        splash = splash or SplashScreen(cfg)             # без вопроса: сразу качаем, прогресс — на экране загрузки
        splash.show()
        ok, err = perform_update(pending, splash)
        if ok:
            for fn in (zoom.shutdown, blur.shutdown, display.shutdown, macro.shutdown):
                try:
                    fn()
                except Exception:
                    pass
            lock.unlock()
            sys.exit(0)
        splash.set_status(f"Update failed: {err}")
        splash.end_update()
        splash = None
        upd_text = f"Update failed: {err}"
        QMessageBox.warning(None, "Crosshair update", f"The update could not be installed:\n{err}\n\nStarting the installed version.")
    stage(0.75, "Регистрация горячих клавиш…", False)
    hotkeys = HotkeyManager()
    hotkeys.bind("hotkey", lambda: cfg.set("visible", not cfg["visible"]))
    hotkeys.bind("hotkey_next", lambda: cfg.next_profile())
    hotkeys.bind("zoom_hotkey", lambda: zoom.toggle())
    hotkeys.bind("menu_hotkey", lambda: window.toggle_menu())
    hotkeys.bind("macro_toggle", lambda: macro.toggle())
    app.installNativeEventFilter(hotkeys)
    ok_toggle = hotkeys.register("hotkey", cfg["hotkey"])
    ok_next = hotkeys.register("hotkey_next", cfg["hotkey_next"])
    ok_zoom = hotkeys.register("zoom_hotkey", cfg["zoom_hotkey"])
    ok_menu = hotkeys.register("menu_hotkey", cfg["menu_hotkey"])
    ok_macro = hotkeys.register("macro_toggle", cfg["macro_toggle"])
    hotkey_ok = ok_toggle and ok_next and ok_zoom and ok_menu and ok_macro
    if cfg["autostart"]:
        set_autostart(True)                      # обновляем путь, если программу перенесли
    app.aboutToQuit.connect(hotkeys.unregister)
    app.aboutToQuit.connect(cfg.save)
    app.aboutToQuit.connect(zoom.shutdown)
    app.aboutToQuit.connect(blur.shutdown)
    app.aboutToQuit.connect(display.shutdown)
    app.aboutToQuit.connect(macro.shutdown)
    app.aboutToQuit.connect(stop_update_workers)

    stage(0.88, "Создание интерфейса…", False)
    window = MainWindow(cfg, hotkeys)
    window.zoom = zoom
    window.blur = blur
    window.display = display
    window.macro = macro
    hotkeys.block = lambda: bool(window.capturing)
    hotkeys.busy = lambda: macro.running
    macro.state_changed.connect(window.update)
    window.upd_info, window.upd_text = pending, upd_text
    blur.sync()                                          # включённый ранее эффект стартует сам
    display.sync()                                       # сохранённая цветокоррекция применяется сразу
    window.set_hotkey_error(not hotkey_ok)
    QLocalServer.removeServer(SERVER_NAME)
    server = QLocalServer()                              # повторный запуск открывает окно, а не молча закрывается
    server.listen(SERVER_NAME)
    server.newConnection.connect(lambda: (server.nextPendingConnection(), window.open()))

    stage(0.95, "Запуск в трее…", False)
    tray = QSystemTrayIcon(make_tray_icon(), app)
    tray.setToolTip(BRAND)
    menu = QMenu()
    menu.setStyleSheet(menu_qss())
    window.theme_changed.connect(lambda: (menu.setStyleSheet(menu_qss()), tray.setIcon(make_tray_icon())))
    act_toggle = QAction("Show crosshair", menu, checkable=True)
    act_next = QAction("Next profile", menu)
    act_zoom = QAction("Zoom window", menu)
    act_settings = QAction("Settings…", menu)
    act_quit = QAction("Quit", menu)
    for a in (act_toggle, act_next, act_zoom, act_settings):
        menu.addAction(a)
    menu.addSeparator()
    menu.addAction(act_quit)
    tray.setContextMenu(menu)

    def sync_overlay():
        visible = cfg["visible"]
        if overlay.isVisible() != visible:
            overlay.setVisible(visible)
        act_toggle.blockSignals(True)
        act_toggle.setChecked(visible)
        act_toggle.blockSignals(False)

    def on_tray(reason):
        if reason == QSystemTrayIcon.Trigger:            # левый клик — вкл/выкл
            cfg.set("visible", not cfg["visible"])
        elif reason == QSystemTrayIcon.DoubleClick:
            window.open()

    cfg.changed.connect(sync_overlay)
    act_toggle.triggered.connect(lambda v: cfg.set("visible", v))
    act_next.triggered.connect(lambda: cfg.next_profile())
    act_zoom.triggered.connect(lambda: zoom.toggle())
    act_settings.triggered.connect(window.open)
    act_quit.triggered.connect(app.quit)
    tray.activated.connect(on_tray)
    tray.show()
    if pending is not None and "--hidden" in sys.argv:       # тихий запуск: только уведомление, без окон
        tray.messageClicked.connect(window.open)
        tray.showMessage("Crosshair update", f"Version {pending['version']} is available. Open Settings → More → Check for updates to install.",
                         QSystemTrayIcon.Information, 10000)

    sync_overlay()
    if splash is not None:
        splash.finish(lambda: (window.move(splash.pos()), window.open()))                       # окно меню появляется, пока загрузочный экран гаснет
    elif "--hidden" not in sys.argv:
        window.open()
    sys.exit(app.exec_())


# ───────────────────────────── Встроенный логотип (маски PNG, base64) ─────────────────────────────
_MASKS = {}
_LOGO_B64 = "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"
_WORD_B64 = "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"


if __name__ == "__main__":
    if "--apply-update" in sys.argv:                         # режим установщика: без Qt и без окон
        sys.exit(apply_update_main(sys.argv))
    main()
