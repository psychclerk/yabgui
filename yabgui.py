"""
yabgui.py - Professional Declarative GUI API for wxPython.

A comprehensive, real-world-ready widget toolkit built on top of wxPython.
Every widget is created declaratively by name and wired up with a uniform,
string-based property and event system so you can build complete desktop
applications without touching wx directly.

Highlights
----------
* Declarative widget creation with keyword args (name, text, owner, ...)
* String-based event binding:  bind("btn", "buttonclick", handler)
* Universal property system:   set_prop / get_prop across widget types
* Rich layout primitives: vertical, horizontal, grid, form, flexgrid,
  gridbag, splitter, scrolled, staticbox, wrap, spacer
* Menus (with submenus, check/radio items, recent files, context menus),
  toolbars, status bars, accelerators / keyboard shortcuts
* Notebooks, listbooks, choicebooks, splitters, collapsibles, accordions
* Trees, treelists (tree + columns + checkboxes), grids, listviews,
  dataview lists, folder/directory views, file drop targets
* Rich text, HTML viewer (with history + link handling + find),
  Markdown editor (split live preview), Markdown->HTML converter,
  image viewer (zoom / pan / fit)
* Date / time widgets: datepicker, timepicker, calendar,
  datetime combo, date-range, time spinner
* Pickers: colour, font, file (open/save), directory
* Inbuilt Find / Replace dialog (wx.FindReplaceDialog) bound to any text
  widget; yes/no/cancel, password, number, multi-input, list-choice,
  wizard, about, splash, progress, modal builder dialogs
* Property grid, data tables (sort / filter), steppers, rating stars,
  toggle switch, badges, status lights, activity spinner, hyperlinks
* System-tray icon, toast notifications, clipboard helpers,
  drag & drop of files, busy cursor
* Timers, worker threads with UI-safe dispatch, idle hooks
* Window geometry persistence + widget value snapshots + settings store
* Theme system (light / dark / custom) with one-call apply
* App lifecycle hooks: on_start, on_close, on_idle
* High-DPI aware; works on Windows / macOS / Linux

Usage
-----
    import yabgui as g

    g.window_open(name="Main", title="Demo", size=(900, 600))
    g.statusbar(owner="Main", fields=2)
    g.text(name="lbl", owner="Main", text="Hello", border=8)
    g.button(name="btn", owner="Main", text="Go", on_click=lambda e: g.alert("Hi"))
    g.run()

See the bottom of this file for a much larger demo application that
exercises most of the API.
"""

from __future__ import annotations
__version__ = "1.1.0"

import json
import os
import re
import sys
import html as _html
import inspect
import threading
import time
import traceback
import ctypes
import functools
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple, Union

# --- wx -------------------------------------------------------------------
import wx
import wx.adv
import wx.richtext
import wx.grid
import wx.html
import wx.lib.scrolledpanel
import wx.lib.splitter

# Optional / platform-dependent sub-modules. Each is guarded so the module
# still imports on a minimal wx build.
try:
    import wx.lib.agw.aui as _aui  # noqa: F401
    _HAS_AUI = True
except Exception:  # pragma: no cover
    _HAS_AUI = False

try:
    import wx.html2 as _html2  # modern WebView (Chromium / WebKit)
    _HAS_WEBVIEW = True
except Exception:  # pragma: no cover
    _HAS_WEBVIEW = False

try:
    import wx.dataview as _dataview  # TreeListCtrl / DataViewListCtrl
    _HAS_DATAVIEW = True
except Exception:  # pragma: no cover
    _HAS_DATAVIEW = False

try:
    import wx.propgrid as _propgrid  # PropertyGrid
    _HAS_PROPGRID = True
except Exception:  # pragma: no cover
    _HAS_PROPGRID = False

try:
    import markdown as _markdown  # pip install markdown
    _HAS_MARKDOWN = True
except Exception:  # pragma: no cover
    _HAS_MARKDOWN = False

try:
    import wx.lib.agw.buttonpanel as _buttonpanel  # noqa: F401
    _HAS_BUTTONPANEL = True
except Exception:  # pragma: no cover
    _HAS_BUTTONPANEL = False

try:
    import wx.stc as _stc  # Scintilla code editor (StyledTextCtrl)
    _HAS_STC = True
except Exception:  # pragma: no cover
    _HAS_STC = False


# ==============================================================================
# Engine
# ==============================================================================

class _Engine:
    """Global application registry. One instance lives at module scope."""

    def __init__(self) -> None:
        self.app: Optional[wx.App] = None
        self.frames: Dict[str, wx.Frame] = {}
        self.views: Dict[str, wx.Window] = {}
        self.sizers: Dict[str, Any] = {}  # wx.Sizer or None for splitter panes
        self.widgets: Dict[str, Any] = {}
        self.menus: Dict[str, wx.Menu] = {}
        self.menubars: Dict[str, wx.MenuBar] = {}
        self.toolbars: Dict[str, wx.ToolBar] = {}
        self.statusbars: Dict[str, wx.StatusBar] = {}
        self.timers: Dict[str, wx.Timer] = {}
        self.threads: List[threading.Thread] = []
        self.app_state: Dict[str, Any] = {}
        self.settings: Dict[str, Any] = {}
        self.on_start: List[Callable[[], None]] = []
        self.on_close: List[Callable[[], None]] = []
        self.on_idle: List[Callable[[], None]] = []
        self.recent_files: List[str] = []
        self.recent_max: int = 10
        self.recent_menu: Optional[str] = None
        self.recent_owner: Optional[str] = None
        self.accelerators: Dict[str, List[Tuple[int, int, int, Callable]]] = {}
        self.find_data: Dict[str, wx.FindReplaceData] = {}
        self.tray_icons: Dict[str, wx.adv.TaskBarIcon] = {}
        self.drop_targets: Dict[str, wx.FileDropTarget] = {}
        self.images: Dict[str, Any] = {}
        self.html_history: Dict[str, List[str]] = {}
        self.html_history_pos: Dict[str, int] = {}
        self.theme: str = "light"
        self._idle_bound = False
        self._next_timer_id = 1000
        self._image_lists: Dict[str, wx.ImageList] = {}

    # ---------------------------------------------------------------- app
    def ensure_app(self) -> wx.App:
        if self.app is None:
            _setup_dpi()
            self.app = wx.App(False)
            self._bind_idle()
        # PATCHED: install set_prop refresh on first app creation
        try:
            _install_set_prop_refresh()
        except Exception:
            pass
        return self.app

    def _bind_idle(self) -> None:
        if self._idle_bound or self.app is None:
            return
        self._idle_bound = True

        def _idle(evt: wx.IdleEvent) -> None:
            for fn in list(self.on_idle):
                try:
                    fn()
                except Exception:
                    traceback.print_exc()
            if self.on_idle:
                evt.RequestMore()

        self.app.Bind(wx.EVT_IDLE, _idle)

    def fire_on_close(self) -> None:
        if getattr(self, "_close_fired", False):
            return
        self._close_fired = True
        for fn in self.on_close:
            try:
                fn()
            except Exception:
                traceback.print_exc()


_engine = _Engine()


def _setup_dpi() -> None:
    if sys.platform != "win32":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


# ==============================================================================
# Event map
# ==============================================================================

EVENT_MAP: Dict[str, Any] = {
    # buttons / toggles
    "buttonclick": wx.EVT_BUTTON,
    "click": wx.EVT_BUTTON,
    "togglebutton": wx.EVT_TOGGLEBUTTON,
    "bitmapbutton": wx.EVT_BUTTON,
    # text
    "textchange": wx.EVT_TEXT,
    "change": wx.EVT_TEXT,
    "textenter": wx.EVT_TEXT_ENTER,
    "enter": wx.EVT_TEXT_ENTER,
    "textmaxlen": wx.EVT_TEXT_MAXLEN,
    # check / radio
    "checkbox": wx.EVT_CHECKBOX,
    "radiobutton": wx.EVT_RADIOBUTTON,
    # list / choice / combo
    "select": wx.EVT_LISTBOX,
    "listbox_dclick": wx.EVT_LISTBOX_DCLICK,
    "choice": wx.EVT_CHOICE,
    "combobox": wx.EVT_COMBOBOX,
    "combobox_edit": getattr(wx, "EVT_COMBOBOX_EDIT_TEXT", wx.EVT_TEXT),
    # tree
    "tree_select": wx.EVT_TREE_SEL_CHANGED,
    "tree_item_activated": wx.EVT_TREE_ITEM_ACTIVATED,
    "tree_item_expanding": wx.EVT_TREE_ITEM_EXPANDING,
    "tree_item_expanded": wx.EVT_TREE_ITEM_EXPANDED,
    "tree_item_collapsed": wx.EVT_TREE_ITEM_COLLAPSED,
    "tree_item_right_click": wx.EVT_TREE_ITEM_RIGHT_CLICK,
    "tree_begin_drag": wx.EVT_TREE_BEGIN_DRAG,
    # grid
    "grid_cell_changed": wx.grid.EVT_GRID_CELL_CHANGED,
    "grid_cell_changing": wx.grid.EVT_GRID_CELL_CHANGING,
    "grid_select_cell": wx.grid.EVT_GRID_SELECT_CELL,
    "grid_dclick": wx.grid.EVT_GRID_CELL_LEFT_DCLICK,
    "grid_col_size": wx.grid.EVT_GRID_COL_SIZE,
    "grid_label_click": wx.grid.EVT_GRID_LABEL_LEFT_CLICK,
    # list control
    "list_select": wx.EVT_LIST_ITEM_SELECTED,
    "list_deselect": wx.EVT_LIST_ITEM_DESELECTED,
    "list_activated": wx.EVT_LIST_ITEM_ACTIVATED,
    "list_column_click": wx.EVT_LIST_COL_CLICK,
    "list_insert": wx.EVT_LIST_INSERT_ITEM,
    "list_delete": wx.EVT_LIST_DELETE_ITEM,
    # sliders / spin
    "slider": wx.EVT_SLIDER,
    "spin": wx.EVT_SPIN,
    "spin_ctrl": wx.EVT_SPINCTRL,
    "spin_ctrl_double": getattr(wx, "EVT_SPINCTRLDOUBLE", wx.EVT_SPINCTRL),
    # date / time
    "date_changed": wx.adv.EVT_DATE_CHANGED,
    "time_changed": wx.adv.EVT_TIME_CHANGED,
    "calendar": wx.adv.EVT_CALENDAR,
    "calendar_sel": wx.adv.EVT_CALENDAR_SEL_CHANGED,
    "calendar_page": wx.adv.EVT_CALENDAR_PAGE_CHANGED,
    # colour / font / pickers
    "colorpicker": wx.EVT_COLOURPICKER_CHANGED,
    "fontpicker": wx.EVT_FONTPICKER_CHANGED,
    "filepicker": wx.EVT_FILEPICKER_CHANGED,
    "dirpicker": wx.EVT_DIRPICKER_CHANGED,
    # notebook / book controls
    "page_changed": wx.EVT_NOTEBOOK_PAGE_CHANGED,
    "page_changing": wx.EVT_NOTEBOOK_PAGE_CHANGING,
    "listbook_page_changed": getattr(wx, "EVT_LISTBOOK_PAGE_CHANGED", wx.EVT_NOTEBOOK_PAGE_CHANGED),
    "choicebook_page_changed": getattr(wx, "EVT_CHOICEBOOK_PAGE_CHANGED", wx.EVT_NOTEBOOK_PAGE_CHANGED),
    # dataview
    "dataview_selection": getattr(wx.dataview, "EVT_DATAVIEW_SELECTION_CHANGED", None) if _HAS_DATAVIEW else None,
    "dataview_item_activated": getattr(wx.dataview, "EVT_DATAVIEW_ITEM_ACTIVATED", None) if _HAS_DATAVIEW else None,
    "dataview_item_context": getattr(wx.dataview, "EVT_DATAVIEW_ITEM_CONTEXT_MENU", None) if _HAS_DATAVIEW else None,
    # hyperlink
    "hyperlink": wx.adv.EVT_HYPERLINK,
    # keyboard
    "key_down": wx.EVT_KEY_DOWN,
    "key_up": wx.EVT_KEY_UP,
    "char": wx.EVT_CHAR,
    # focus / mouse
    "focus": wx.EVT_SET_FOCUS,
    "kill_focus": wx.EVT_KILL_FOCUS,
    "mouse_enter": wx.EVT_ENTER_WINDOW,
    "mouse_leave": wx.EVT_LEAVE_WINDOW,
    "mouse_motion": wx.EVT_MOTION,
    "left_down": wx.EVT_LEFT_DOWN,
    "left_up": wx.EVT_LEFT_UP,
    "right_down": wx.EVT_RIGHT_DOWN,
    "right_up": wx.EVT_RIGHT_UP,
    "middle_down": wx.EVT_MIDDLE_DOWN,
    "dclick": wx.EVT_LEFT_DCLICK,
    "mouse_wheel": wx.EVT_MOUSEWHEEL,
    # window
    "size": wx.EVT_SIZE,
    "move": wx.EVT_MOVE,
    "close": wx.EVT_CLOSE,
    "activate": wx.EVT_ACTIVATE,
    "show": wx.EVT_SHOW,
    "iconize": wx.EVT_ICONIZE,
    "maximize": wx.EVT_MAXIMIZE,
    "paint": wx.EVT_PAINT,
    "erase": wx.EVT_ERASE_BACKGROUND,
    # menu / toolbar / timer
    "menu": wx.EVT_MENU,
    "tool": wx.EVT_TOOL,
    "timer": wx.EVT_TIMER,
    # find/replace
    "find": getattr(wx, "EVT_FIND", None),
    "find_next": getattr(wx, "EVT_FIND_NEXT", None),
    "find_replace": getattr(wx, "EVT_FIND_REPLACE", None),
    "find_replace_all": getattr(wx, "EVT_FIND_REPLACE_ALL", None),
    "find_close": getattr(wx, "EVT_FIND_CLOSE", None),
    # task bar
    "tray_left_down": wx.adv.EVT_TASKBAR_LEFT_DOWN,
    "tray_left_dclick": wx.adv.EVT_TASKBAR_LEFT_DCLICK,
    "tray_right_down": wx.adv.EVT_TASKBAR_RIGHT_DOWN,
    # splitter
    "splitter_sash": wx.EVT_SPLITTER_SASH_POS_CHANGED,
    "splitter_dclick": wx.EVT_SPLITTER_DCLICK,
    # scroll
    "scrollwin": wx.EVT_SCROLLWIN,
    # context menu
    "context_menu": wx.EVT_CONTEXT_MENU,
    # custom app event
    "user": wx.PyEventBinder(wx.NewEventType(), 1),
}


# ==============================================================================
# Helpers
# ==============================================================================

def _resolve_flags(expand: bool = False, align: Optional[str] = None,
                   fixed: bool = False) -> int:
    flags = 0
    if expand:
        flags |= wx.EXPAND
    if fixed:
        flags |= wx.FIXED_MINSIZE
    if align and not expand:
        # wxEXPAND overrides alignment flags: combining them trips wx's
        # sizer consistency assertion, so alignment only applies when not
        # expanding.
        m = {
            "center": wx.ALIGN_CENTER,
            "center_h": wx.ALIGN_CENTER_HORIZONTAL,
            "center_v": wx.ALIGN_CENTER_VERTICAL,
            "left": wx.ALIGN_LEFT,
            "right": wx.ALIGN_RIGHT,
            "top": wx.ALIGN_TOP,
            "bottom": wx.ALIGN_BOTTOM,
        }
        flags |= m.get(align.lower(), 0)
    return flags


def _sizer_is_horizontal(sizer) -> bool:
    """True if ``sizer`` lays its children out left-to-right (a horizontal
    BoxSizer / StaticBoxSizer). Falls back to False (vertical) for grid/flex
    sizers or anything without an Orientation attribute."""
    try:
        return int(getattr(sizer, "Orientation", wx.VERTICAL)) == int(wx.HORIZONTAL)
    except Exception:
        return False


def _add_widget(widget: Union[wx.Window, wx.Sizer], owner: str, proportion: int = 0,
                expand: bool = False, border: int = 0,
                align: Optional[str] = None, fixed: bool = False,
                padx: Optional[int] = None, pady: Optional[int] = None) -> Union[wx.Window, wx.Sizer]:
    """Add ``widget`` to its owner's sizer.

    External padding is per-axis and Tkinter-flavoured: ``padx`` is the
    left/right margin, ``pady`` the top/bottom margin. Either overrides
    ``border`` for its own axis; ``border`` alone is uniform (all four sides).
    So ``border=6`` == ``padx=6, pady=6``, while ``padx=10, pady=4`` gives
    10px horizontal and 4px vertical.

    wx's ``sizer.Add`` takes a single border value applied to whichever sides
    are named in the flags, so the equal case is one ``Add`` with ``wx.ALL``.
    The unequal case cannot be done in one ``Add`` -- it is realised with a
    perpendicular wrapper ``BoxSizer``: the widget takes ``padx`` on its
    left/right inside the wrapper and the wrapper takes ``pady`` on its
    top/bottom in the parent (swapped when the parent sizer is horizontal).
    """
    sizer = _engine.sizers.get(owner)
    if sizer is None:
        # Auto-create a vertical sizer if owner is a bare panel/window w/o layout
        owner_win = _engine.views.get(owner) or _engine.frames.get(owner)
        if owner_win is None:
            raise ValueError(f"Owner '{owner}' not found.")
        sizer = wx.BoxSizer(wx.VERTICAL)
        owner_win.SetSizer(sizer)
        _engine.sizers[owner] = sizer
        _engine.views.setdefault(owner, owner_win)
    hx = padx if padx is not None else border
    vy = pady if pady is not None else border
    # DPI-scale the padding so layouts stay consistent on HiDPI displays.
    hx = _scale(hx)
    vy = _scale(vy)
    base = _resolve_flags(expand, align, fixed)
    fixed_flag = wx.FIXED_MINSIZE if fixed else 0
    if isinstance(sizer, wx.GridBagSizer):
        # GridBagSizer.Add has no (widget, proportion, ...) overload: place at
        # the next free row; gridbag_add() can reposition afterwards.
        maxrow = -1
        try:
            for item in sizer.GetChildren():
                p = item.GetPos()
                maxrow = max(maxrow, p.GetRow())
        except Exception:
            pass
        sizer.Add(widget, wx.GBPosition(maxrow + 1, 0), wx.GBSpan(1, 1),
                  base | (wx.ALL if hx else 0), hx)
        _layout_parent(sizer, widget)
        return widget
    if hx == vy:
        # Uniform padding (the common case, incl. plain `border=`): one Add.
        sizer.Add(widget, proportion, base | ((wx.ALL) if hx else 0), hx)
    elif _sizer_is_horizontal(sizer):
        # Parent stacks horizontally: wrap vertically so pady is top/bottom of
        # the wrapper and padx is left/right of the widget inside it.
        wrap = wx.BoxSizer(wx.VERTICAL)
        wrap.Add(widget, 1, wx.EXPAND | fixed_flag | ((wx.TOP | wx.BOTTOM) if vy else 0), vy)
        sizer.Add(wrap, proportion, base | ((wx.LEFT | wx.RIGHT) if hx else 0), hx)
    else:
        # Parent stacks vertically (the usual case): wrap horizontally.
        wrap = wx.BoxSizer(wx.HORIZONTAL)
        wrap.Add(widget, 1, wx.EXPAND | fixed_flag | ((wx.LEFT | wx.RIGHT) if hx else 0), hx)
        sizer.Add(wrap, proportion, base | ((wx.TOP | wx.BOTTOM) if vy else 0), vy)
    _layout_parent(sizer, widget)
    return widget


def _layout_parent(sizer: wx.Sizer, widget: Any) -> None:
    try:
        # PATCHED: layout the parent, not the child. Layouting
        # the child only re-lays the widget's own sizer; the
        # parent's sizer is what positions the child after a
        # frame resize.
        _parent = sizer.GetContainingWindow()
        if _parent is not None:
            _parent.Layout()
        else:
            widget.Layout()
    except Exception:
        pass
    try:
        _top = _top_level_of(widget) if hasattr(widget, "GetParent") else None
        if _top is None:
            _parent = sizer.GetContainingWindow()
            if _parent is not None:
                _top = _top_level_of(_parent)
        if _top is not None and getattr(_top, "_yab_autofit", False):
            wx.CallAfter(_autofit_tracked, _top)
    except Exception:
        pass


# --- DPI scaling + liveness + arity-safe callback (ported from pybasic_gui) --

def _scale(value: Any) -> Any:
    """DPI-scale a single integer pixel value.

    Returns ``value`` unchanged for None/non-numeric inputs so callers can
    pass through optional sizes safely. On non-HiDPI displays the scale
    factor is 1.0 and the value is returned as-is (the int is preserved).
    Mirrors pybasic_gui's ``_scale``.
    """
    if value is None:
        return value
    try:
        f = float(value)
    except (TypeError, ValueError):
        return value
    if f != f:  # NaN
        return value
    try:
        factor = wx.GetDPIScaleFactor() if _engine.app is not None else 1.0
    except Exception:
        factor = 1.0
    if factor in (None, 0):
        factor = 1.0
    return int(round(f * factor))


def _is_alive(w: Any) -> bool:
    """Best-effort liveness probe for a wx object whose C++ peer may have been
    destroyed (closed window, removed tab, ...). Calls a cheap no-op method
    inside try/except; a dead peer raises RuntimeError. Returns False on
    anything but a live wx.Window/Sizer/Menu/MenuItem."""
    if w is None:
        return False
    probe = None
    if hasattr(w, "IsShown"):  # wx.Window
        probe = w.IsShown
    elif hasattr(w, "GetItemCount"):  # wx.Sizer / wx.MenuBar
        probe = w.GetItemCount
    elif hasattr(w, "GetMenuItemCount"):  # wx.Menu
        probe = w.GetMenuItemCount
    elif hasattr(w, "IsOk"):  # wx.MenuItem / tree item
        probe = w.IsOk
    if probe is None:
        return True  # unknown object type -- assume live
    try:
        probe()
        return True
    except (RuntimeError, AttributeError):
        return False


def _accepted_positional(cb: Callable) -> int:
    """Max number of positional args ``cb`` will accept, or -1 for *args.

    Handles plain callables, bound methods, functools.partial, lambdas, and
    pybasic FUNCTION/SUB objects which expose ``.params`` / ``.star_param``.
    """
    try:
        if hasattr(cb, "params") and isinstance(getattr(cb, "params"), (list, tuple)):
            # pybasic function object
            if getattr(cb, "star_param", False):
                return -1
            return len(cb.params)
        if isinstance(cb, functools.partial):
            # partial already binds leading args
            return _accepted_positional(cb.func) - len(cb.args)
        spec = inspect.signature(cb)
        n = 0
        for p in spec.parameters.values():
            if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD):
                n += 1
            elif p.kind == p.VAR_POSITIONAL:
                return -1
        return n
    except (TypeError, ValueError):
        # builtins / C callables we can't introspect -- assume 1 arg (event)
        return 1


def _safe_callback(cb: Callable, *args) -> Any:
    """Invoke ``cb`` with trailing args trimmed to its accepted arity, fully
    exception-isolated so a handler error never crashes wx.

    wx event handlers are always called with ``(event,)`` (or ``(widget,
    event)`` for some helpers), but pybasic SUB/FUNCTION callbacks are usually
    zero-arg. Calling such a handler with the raw wx args raises TypeError and
    breaks the event loop. This trims the trailing args to what ``cb`` accepts
    and logs any exception instead of propagating it.
    """
    if cb is None:
        return None
    n = _accepted_positional(cb)
    call_args = args if n < 0 else args[:n]
    try:
        return cb(*call_args)
    except Exception:
        traceback.print_exc()
        return None


def _apply_colors(w, fgcolor=None, bgcolor=None):
    """Apply foreground/background colours to a freshly made widget."""
    try:
        if fgcolor is not None:
            w.SetForegroundColour(_wx_colour(fgcolor))
        if bgcolor is not None:
            w.SetBackgroundColour(_wx_colour(bgcolor))
    except Exception:
        pass
    return w


def _wrap_cb(cb: Callable) -> Optional[Callable]:
    """Return a wx-callable wrapper around ``cb``.

    ``_safe_callback(cb)`` *invokes* the callback (it is for direct, manual
    calls, e.g. canvas click handlers). Using it at ``widget.Bind(evt, ...)``
    is a bug: it runs the handler once at bind time and binds the (None) return
    value as the event handler, so the handler never fires on the event and can
    crash if it needs an argument. ``_wrap_cb`` instead returns a closure that
    calls ``_safe_callback(cb, event)`` only when wx actually fires the event,
    passing the wx event and letting ``_safe_callback`` trim it to the handler's
    arity (so a zero-arg pybasic SUB gets no args, a one-arg handler gets the
    event, and a *args handler gets everything).
    """
    if cb is None:
        return None
    return lambda *a: _safe_callback(cb, *a)


def _create_view(parent: wx.Window, name: str, sizer: wx.Sizer) -> None:
    parent.SetSizer(sizer)
    _engine.views[name] = parent
    _engine.sizers[name] = sizer


def _get_frame_for(owner: str) -> Optional[wx.Frame]:
    if owner in _engine.frames:
        return _engine.frames[owner]
    win = _engine.views.get(owner) or _engine.widgets.get(owner)
    while win is not None:
        if isinstance(win, wx.Frame):
            return win
        win = win.GetParent() if hasattr(win, "GetParent") else None
    # fall back to the first frame, if any (handy for dialogs without owner)
    if not owner and _engine.frames:
        return next(iter(_engine.frames.values()))
    return None


# ---------------------------------------------------------------------------
# Named colour constants - usable as G.RED, G.COLORS["sky"], etc. Any of
# these names (and standard CSS colour names) also work directly as strings.
COLORS = {
    "red": "#ff0000", "green": "#008000", "lime": "#00ff00",
    "blue": "#0000ff", "yellow": "#ffff00", "orange": "#ffa500",
    "purple": "#800080", "pink": "#ffc0cb", "brown": "#a52a2a",
    "black": "#000000", "white": "#ffffff",
    "gray": "#808080", "grey": "#808080",
    "lightgray": "#d3d3d3", "darkgray": "#a9a9a9",
    "cyan": "#00ffff", "magenta": "#ff00ff",
    "navy": "#000080", "teal": "#008080", "olive": "#808000",
    "maroon": "#800000",
    "gold": "#ffd700", "silver": "#c0c0c0",
    "crimson": "#dc143c", "indigo": "#4b0082", "violet": "#ee82ee",
    "turquoise": "#40e0d0", "salmon": "#fa8072", "coral": "#ff7f50",
    "khaki": "#f0e68c", "chocolate": "#d2691e",
    "darkred": "#8b0000", "darkgreen": "#006400", "darkblue": "#00008b",
    "lightyellow": "#ffffe0", "lightgreen": "#90ee90",
    "lightblue": "#add8e6", "lightpink": "#ffb6c1",
    "sky": "#87ceeb", "mint": "#98ff98", "cream": "#fffdd0",
}

for _n, _v in COLORS.items():
    globals()[_n.upper()] = _v

def _wx_colour(value: Any) -> wx.Colour:
    if isinstance(value, wx.Colour):
        return value
    if isinstance(value, (tuple, list)) and len(value) >= 3:
        a = int(value[3]) if len(value) > 3 else 255
        return wx.Colour(int(value[0]), int(value[1]), int(value[2]), a)
    if isinstance(value, str):
        named = COLORS.get(value.strip().lower())
        if named:
            return wx.Colour(named)
        return wx.Colour(value)
    return wx.NullColour


def _wx_font(value: Any) -> wx.Font:
    if isinstance(value, wx.Font):
        return value
    if isinstance(value, dict):
        pt = int(value.get("size", 10))
        family = value.get("family", wx.FONTFAMILY_DEFAULT)
        style = value.get("style", wx.FONTSTYLE_NORMAL)
        weight = value.get("weight", wx.FONTWEIGHT_NORMAL)
        face = value.get("face", "")
        return wx.Font(pt, family, style, weight, underline=False, faceName=face)
    if isinstance(value, int):
        return wx.Font(value, wx.FONTFAMILY_DEFAULT, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL)
    return wx.NullFont


def _parse_date(value: Any) -> wx.DateTime:
    dt = wx.DateTime()
    if value is None or value == "":
        dt.SetToCurrent()
        return dt
    if isinstance(value, wx.DateTime):
        return value
    if isinstance(value, (int, float)):
        # treat as epoch seconds
        try:
            dt.Set(value)
            return dt
        except Exception:
            pass
    s = str(value)
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M",
                "%Y-%m-%d", "%d/%m/%Y", "%m/%d/%Y", "%Y/%m/%d",
                "%d-%m-%Y", "%Y-%m-%d", "%d %b %Y", "%d %B %Y"):
        try:
            # ParseFormat returns a truthy result (bool or chars consumed) on success
            res = dt.ParseFormat(s, fmt)
            if res and dt.IsValid():
                return dt
        except Exception:
            pass
    # last resort: let wx try its native parser
    try:
        dt.ParseDateTime(s)
        if dt.IsValid():
            return dt
    except Exception:
        pass
    dt.SetToCurrent()
    return dt


def _load_json(path: str) -> Dict[str, Any]:
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def _save_json(path: str, data: Dict[str, Any]) -> bool:
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
        return True
    except Exception:
        return False


def _new_id() -> int:
    return int(wx.NewIdRef())


def _bmp_from_path(path: str, size: Optional[Tuple[int, int]] = None) -> wx.Bitmap:
    if path and os.path.exists(path):
        try:
            bmp = wx.Bitmap(path, wx.BITMAP_TYPE_ANY)
            if size and bmp.IsOk():
                img = bmp.ConvertToImage()
                img.Rescale(size[0], size[1], wx.IMAGE_QUALITY_HIGH)
                bmp = wx.Bitmap(img)
            return bmp
        except Exception:
            pass
    return wx.NullBitmap


def _art_bitmap(kind: str, size: Tuple[int, int] = (16, 16)) -> wx.Bitmap:
    """Resolve a friendly bitmap-kind name to a stock wx ArtProvider bitmap.

    Every art id is resolved through ``getattr`` so that a constant which is
    not present on a given wx build (``ART_REMOVE``, ``ART_EDIT``, ``ART_ADD``,
    ``ART_PRINT_PREVIEW`` are not universal) degrades gracefully instead of
    raising ``AttributeError`` while constructing the lookup table.
    """
    def _art(name: str):
        """Return the wx.ART_* constant by name, or None if absent on this build."""
        return getattr(wx, name, None)

    art_map = {
        "execute": _art("ART_EXECUTABLE_FILE"), "run": _art("ART_EXECUTABLE_FILE"),
        "stop": _art("ART_QUIT"), "open": _art("ART_FILE_OPEN"),
        "save": _art("ART_FILE_SAVE"), "saveas": _art("ART_FILE_SAVE_AS"),
        "new": _art("ART_NEW"), "print": _art("ART_PRINT"), "help": _art("ART_HELP"),
        "plus": _art("ART_PLUS"), "minus": _art("ART_MINUS"),
        "refresh": _art("ART_REDO"), "undo": _art("ART_UNDO"), "redo": _art("ART_REDO"),
        "quit": _art("ART_QUIT"), "exit": _art("ART_QUIT"),
        "info": _art("ART_INFORMATION"), "warning": _art("ART_WARNING"),
        "error": _art("ART_ERROR"), "question": _art("ART_QUESTION"),
        "config": _art("ART_LIST_VIEW"), "settings": _art("ART_LIST_VIEW"),
        "find": _art("ART_FIND"), "replace": _art("ART_FIND_AND_REPLACE"),
        "copy": _art("ART_COPY"), "cut": _art("ART_CUT"), "paste": _art("ART_PASTE"),
        "delete": _art("ART_DELETE"), "edit": _art("ART_EDIT"),
        "folder": _art("ART_FOLDER"), "folder_open": _art("ART_FOLDER_OPEN"),
        "file": _art("ART_NORMAL_FILE"), "dir": _art("ART_FOLDER"),
        "home": _art("ART_GO_HOME"), "back": _art("ART_GO_BACK"),
        "forward": _art("ART_GO_FORWARD"), "up": _art("ART_GO_UP"),
        "down": _art("ART_GO_DOWN"), "tick": _art("ART_TICK_MARK"),
        "cross": _art("ART_CROSS_MARK"), "list": _art("ART_LIST_VIEW"),
        "report": _art("ART_REPORT_VIEW"), "tip": _art("ART_TIP"),
        "cdrom": _art("ART_CDROM"), "hard": _art("ART_HARDDISK"),
        "floppy": _art("ART_FLOPPY"),
        # No universal stock id for "remove"; reuse delete. "add" prefers
        # ART_ADD and falls back to ART_PLUS when it is unavailable.
        "remove": _art("ART_DELETE"),
        "add": _art("ART_ADD") or _art("ART_PLUS"),
        "print_preview": _art("ART_PRINT_PREVIEW"),
    }
    art_id = art_map.get(kind.lower(), _art("ART_EXECUTABLE_FILE"))
    # Degrade: unknown/absent id -> stock "missing image" icon -> drawn swatch.
    if art_id is None:
        art_id = _art("ART_MISSING_IMAGE")
    if art_id is None:
        return _draw_colour_swatch("#cccccc", size)
    client = _art("ART_TOOLBAR") or _art("ART_OTHER")
    try:
        bmp = wx.ArtProvider.GetBitmap(art_id, client, size)
    except Exception:
        bmp = None
    if bmp is None or not getattr(bmp, "IsOk", lambda: False)():
        return _draw_colour_swatch("#cccccc", size)
    return bmp


def _draw_colour_swatch(colour: Any, size: Tuple[int, int] = (16, 16)) -> wx.Bitmap:
    """Render a small solid-colour bitmap (for LED lights, swatches)."""
    bmp = wx.Bitmap(size[0], size[1])
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(_wx_colour(colour)))
    dc.Clear()
    dc.SelectObject(wx.NullBitmap)
    return bmp


def _accent_bitmap(shape: str = "circle", colour: Any = "#22c55e",
                   size: Tuple[int, int] = (14, 14)) -> wx.Bitmap:
    """Draw a small status light (circle / square / triangle)."""
    bmp = wx.Bitmap(size[0], size[1])
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    col = _wx_colour(colour)
    dc.SetBrush(wx.Brush(col))
    dc.SetPen(wx.Pen(col, 1))
    w, h = size
    if shape == "square":
        dc.DrawRectangle(1, 1, w - 2, h - 2)
    elif shape == "triangle":
        dc.DrawPolygon([(w // 2, 1), (w - 1, h - 1), (1, h - 1)])
    else:
        dc.DrawCircle(w // 2, h // 2, min(w, h) // 2 - 1)
    dc.SelectObject(wx.NullBitmap)
    return bmp


# ---- Markdown conversion ----------------------------------------------------

_MD_ESCAPE_RE = re.compile(r'([\\`*_{}\[\]()#+\-.!~|<>])')


def _md_escape(text: str) -> str:
    return _html.escape(text, quote=True)


def _md_inline(text: str) -> str:
    """Render inline markdown (bold, italic, code, links, strikethrough)."""
    # code spans first so their contents aren't mangled
    placeholders: List[str] = []

    def _stash_code(m: "re.Match[str]") -> str:
        placeholders.append(m.group(1))
        return f"\x00{len(placeholders) - 1}\x00"

    text = re.sub(r'`([^`]+)`', _stash_code, text)
    text = _md_escape(text)
    # images: ![alt](src "title")
    def _img(m: "re.Match[str]") -> str:
        alt, src = m.group(1), m.group(2)
        title = m.group(3)
        title_attr = ' title="%s"' % title if title else ""
        return '<img src="%s" alt="%s"%s/>' % (src, alt, title_attr)
    text = re.sub(r'!\[([^\]]*)\]\(([^)\s]+)(?:\s+"([^"]*)")?\)', _img, text)
    # links: [text](href)
    text = re.sub(r'\[([^\]]+)\]\(([^)\s]+)\)',
                  lambda m: f'<a href="{m.group(2)}">{m.group(1)}</a>', text)
    # bold + italic combinations
    text = re.sub(r'\*\*\*(.+?)\*\*\*', r'<strong><em>\1</em></strong>', text)
    text = re.sub(r'___(.+?)___', r'<strong><em>\1</em></strong>', text)
    text = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', text)
    text = re.sub(r'__(.+?)__', r'<strong>\1</strong>', text)
    text = re.sub(r'(?<!\*)\*([^*\n]+?)\*(?!\*)', r'<em>\1</em>', text)
    text = re.sub(r'(?<!_)_([^_\n]+?)_(?!_)', r'<em>\1</em>', text)
    text = re.sub(r'~~(.+?)~~', r'<del>\1</del>', text)
    # autolink bare urls
    text = re.sub(r'(?<!["\'>])(https?://[^\s<]+)',
                  lambda m: f'<a href="{m.group(1)}">{m.group(1)}</a>', text)
    # restore code spans
    text = re.sub(r'\x00(\d+)\x00',
                  lambda m: f'<code>{placeholders[int(m.group(1))]}</code>', text)
    return text


def _md_to_html(text: str) -> str:
    """Convert CommonMark-ish markdown to an HTML string.

    Uses the ``markdown`` package when available (full GFM + tables + fenced
    code). Falls back to a compact built-in renderer otherwise so the feature
    works with no extra dependencies.
    """
    if _HAS_MARKDOWN:
        try:
            return _markdown.markdown(
                text,
                extensions=["extra", "tables", "fenced_code", "sane_lists",
                            "codehilite", "toc", "nl2br"],
                output_format="html5",
            )
        except Exception:
            pass

    # ---- built-in fallback renderer -------------------------------------
    lines = text.replace("\r\n", "\n").split("\n")
    out: List[str] = []
    i = 0
    n = len(lines)
    in_code = False
    code_lang = ""
    list_stack: List[str] = []  # "ul"/"ol"

    def close_lists() -> None:
        while list_stack:
            out.append(f"</{list_stack.pop()}>")

    while i < n:
        line = lines[i]
        stripped = line.strip()

        # fenced code blocks
        if stripped.startswith("```"):
            if in_code:
                out.append("</code></pre>")
                in_code = False
                code_lang = ""
            else:
                in_code = True
                code_lang = stripped[3:].strip()
                cls = f' class="language-{code_lang}"' if code_lang else ""
                out.append(f"<pre><code{cls}>")
            i += 1
            continue
        if in_code:
            out.append(_md_escape(line))
            i += 1
            continue

        # horizontal rule
        if re.match(r'^(\*\*\*|---|___)\s*$', stripped):
            close_lists()
            out.append("<hr/>")
            i += 1
            continue

        # blank line ends paragraphs / lists
        if stripped == "":
            close_lists()
            i += 1
            continue

        # ATX headings
        m = re.match(r'^(#{1,6})\s+(.*)$', stripped)
        if m:
            close_lists()
            level = len(m.group(1))
            out.append(f"<h{level}>{_md_inline(m.group(2))}</h{level}>")
            i += 1
            continue

        # setext heading: === / ---
        if i + 1 < n and re.match(r'^=+\s*$', lines[i + 1].strip()) and stripped:
            close_lists()
            out.append(f"<h1>{_md_inline(stripped)}</h1>")
            i += 2
            continue
        if i + 1 < n and re.match(r'^-+\s*$', lines[i + 1].strip()) and stripped \
                and not list_stack:
            close_lists()
            out.append(f"<h2>{_md_inline(stripped)}</h2>")
            i += 2
            continue

        # blockquote
        m = re.match(r'^>\s?(.*)$', line)
        if m:
            close_lists()
            block: List[str] = [_md_inline(m.group(1))]
            j = i + 1
            while j < n and re.match(r'^>\s?(.*)$', lines[j]):
                block.append(_md_inline(re.match(r'^>\s?(.*)$', lines[j]).group(1)))
                j += 1
            out.append("<blockquote>" + "<br/>".join(block) + "</blockquote>")
            i = j
            continue

        # unordered list
        m = re.match(r'^\s*[-*+]\s+(.*)$', line)
        if m:
            if not list_stack or list_stack[-1] != "ul":
                close_lists()
                list_stack.append("ul")
                out.append("<ul>")
            out.append(f"<li>{_md_inline(m.group(1))}</li>")
            i += 1
            continue

        # ordered list
        m = re.match(r'^\s*(\d+)\.\s+(.*)$', line)
        if m:
            if not list_stack or list_stack[-1] != "ol":
                close_lists()
                list_stack.append("ol")
                out.append("<ol>")
            out.append(f"<li>{_md_inline(m.group(2))}</li>")
            i += 1
            continue

        # table (GFM-ish)
        if "|" in stripped and i + 1 < n and re.match(r'^[\s|:-]+$', lines[i + 1].strip()):
            close_lists()
            header = [c.strip() for c in stripped.strip("|").split("|")]
            aligns = []
            for cell in lines[i + 1].strip().strip("|").split("|"):
                cell = cell.strip()
                if cell.startswith(":") and cell.endswith(":"):
                    aligns.append("center")
                elif cell.endswith(":"):
                    aligns.append("right")
                else:
                    aligns.append("left")
            out.append("<table><thead><tr>")
            for c in header:
                out.append(f"<th>{_md_inline(c)}</th>")
            out.append("</tr></thead><tbody>")
            j = i + 2
            while j < n and "|" in lines[j].strip():
                cells = [c.strip() for c in lines[j].strip().strip("|").split("|")]
                out.append("<tr>")
                for k, c in enumerate(cells):
                    style = f' style="text-align:{aligns[k]}"' if k < len(aligns) else ""
                    out.append(f"<td{style}>{_md_inline(c)}</td>")
                out.append("</tr>")
                j += 1
            out.append("</tbody></table>")
            i = j
            continue

        # normal paragraph line
        if not list_stack:
            out.append(f"<p>{_md_inline(stripped)}</p>")
        else:
            out.append(_md_inline(stripped) + "<br/>")
        i += 1

    if in_code:
        out.append("</code></pre>")
    close_lists()
    return "\n".join(out)


# ==============================================================================
# Application lifecycle
# ==============================================================================

def on_start(fn: Callable[[], None]) -> None:
    """Register a callback fired just before MainLoop starts."""
    _engine.on_start.append(fn)


def on_close(fn: Callable[[], None]) -> None:
    """Register a callback fired when the app shuts down."""
    _engine.on_close.append(fn)


def on_idle(fn: Callable[[], None]) -> None:
    """Register a callback fired on every idle event (use sparingly)."""
    _engine.on_idle.append(fn)


def run() -> None:
    """Start the main loop. Fires on_start hooks and forces layout."""
    app = _engine.ensure_app()
    for fr in list(_engine.frames.values()):
        if getattr(fr, "_yab_autofit", False):
            _autofit_tracked(fr)
    refresh()
    for fn in list(_engine.on_start):
        try:
            fn()
        except Exception:
            traceback.print_exc()
    try:
        app.MainLoop()
    finally:
        _engine.fire_on_close()


def quit_app() -> None:
    """Stop the main loop gracefully."""
    if _engine.app:
        _engine.app.ExitMainLoop()


def exit_app(code: int = 0) -> None:
    """Close all frames and exit the interpreter."""
    for fr in list(_engine.frames.values()):
        try:
            fr.Close()
        except Exception:
            pass
    _engine.fire_on_close()
    if _engine.app:
        _engine.app.ExitMainLoop()
    sys.exit(code)


def app_set_icon(path: str) -> bool:
    """Set the default icon for all top-level windows."""
    if not (path and os.path.exists(path)):
        return False
    try:
        icon = wx.Icon(path)
        for fr in _engine.frames.values():
            fr.SetIcon(icon)
        return True
    except Exception:
        return False


def app_name() -> str:
    return _engine.app.GetAppName() if _engine.app else "yabgui"


# ==============================================================================
# Windows
# ==============================================================================

def _top_level_of(win):
    """Walk up from a window to its top-level frame (or None)."""
    top = win
    try:
        while top is not None and not top.IsTopLevel():
            top = top.GetParent()
    except Exception:
        return None
    return top


def _autofit_frame(fr, grow_only: bool = True) -> bool:
    """Size a frame so its content fits (grow-only by default: a window
    already large enough is left alone; grow_only=False fits it exactly,
    growing or shrinking)."""
    if fr is None:
        return False
    panel = None
    for n, f in _engine.frames.items():
        if f is fr:
            panel = _engine.views.get(n)
            break
    sizer = None
    if panel is not None and hasattr(panel, "GetSizer"):
        sizer = panel.GetSizer()
    if sizer is None:
        sizer = fr.GetSizer()
    if sizer is None:
        return False
    try:
        needed = fr.ClientToWindowSize(sizer.GetMinSize())
    except Exception:
        return False
    cur = fr.GetSize()
    if needed.x <= 0 or needed.y <= 0:
        return False
    if grow_only and cur.x >= needed.x and cur.y >= needed.y:
        return False
    fr.SetSize(needed)
    try:
        fr._yab_autofit_size = (needed.x, needed.y)
    except Exception:
        pass
    return True


def _autofit_tracked(fr) -> bool:
    """Automatic refit for autofit=true frames: fit the window to its
    content both ways (grow when too small, shrink when the content
    shrinks), but respect a manual enlargement past the last autofit
    size (grow-only in that case)."""
    if fr is None:
        return False
    try:
        last = getattr(fr, "_yab_autofit_size", None)
        cur = fr.GetSize()
        if last is not None and (cur.x > last[0] or cur.y > last[1]):
            return _autofit_frame(fr, True)
        return _autofit_frame(fr, False)
    except Exception:
        return _autofit_frame(fr, True)


def window_autofit(name: str, grow_only: bool = False) -> bool:
    """Autofit a window to the size of its GUI elements. By default the
    window is resized to fit its content exactly (grown when too small and
    shrunk when too large); pass grow_only=true to only enlarge it, never
    shrink. Frames created with window_open(..., autofit=true) fit
    themselves automatically whenever their content changes, and a manual
    enlargement by the user is respected (only grown afterwards)."""
    fr = _engine.frames.get(name)
    if fr is None:
        return False
    return _autofit_frame(fr, grow_only)


def window_open(name: str, title: str = "", size: Tuple[int, int] = (800, 600),
                pos: Optional[Tuple[int, int]] = None,
                orientation: str = "vertical",
                resizable: bool = True,
                min_size: Optional[Tuple[int, int]] = None,
                icon: Optional[str] = None,
                center: bool = False,
                on_close_handler: Optional[Callable] = None,
                always_on_top: bool = False,
                no_taskbar: bool = False,
                autofit: bool = False,
                style: Optional[int] = None) -> str:
    """Create a top-level window with a vertical (default) or horizontal root sizer."""
    _engine.ensure_app()
    if style is None:
        frame_style = wx.DEFAULT_FRAME_STYLE
        if not resizable:
            frame_style &= ~(wx.RESIZE_BORDER | wx.MAXIMIZE_BOX)
        if always_on_top:
            frame_style |= wx.STAY_ON_TOP
        if no_taskbar:
            frame_style |= wx.FRAME_NO_TASKBAR
    else:
        frame_style = style
    frame = wx.Frame(None, title=title,
                     size=(_scale(size[0]), _scale(size[1])),
                     pos=pos or wx.DefaultPosition, style=frame_style)
    if min_size:
        frame.SetMinSize((_scale(min_size[0]), _scale(min_size[1])))
    if icon and os.path.exists(icon):
        try:
            frame.SetIcon(wx.Icon(icon))
        except Exception:
            pass
    panel = wx.Panel(frame)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(panel, name, wx.BoxSizer(direction))
    _engine.frames[name] = frame
    frame._yab_autofit = bool(autofit)
    if center:
        frame.Centre()
    if on_close_handler is not None:
        def _on_close(evt):
            try:
                _safe_callback(on_close_handler, evt)
            finally:
                evt.Skip()
        frame.Bind(wx.EVT_CLOSE, _on_close)
    frame.Show()
    return name


def child_window(name: str, owner: str, title: str = "",
                 size: Tuple[int, int] = (400, 300),
                 orientation: str = "vertical",
                 center: bool = True,
                 autofit: bool = False) -> str:
    """Create a child frame tied to an owner window (closes with parent)."""
    parent = _engine.frames.get(owner)
    if parent is None:
        parent = _get_frame_for(owner)
    frame = wx.Frame(parent, title=title, size=size,
                     style=wx.DEFAULT_FRAME_STYLE | wx.FRAME_FLOAT_ON_PARENT)
    panel = wx.Panel(frame)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(panel, name, wx.BoxSizer(direction))
    _engine.frames[name] = frame
    frame._yab_autofit = bool(autofit)
    if center:
        frame.Centre()
    frame.Show()
    return name


def window_show(name: str) -> None:
    fr = _engine.frames.get(name)
    if fr:
        fr.Show()
        fr.Raise()


def window_hide(name: str) -> None:
    fr = _engine.frames.get(name)
    if fr:
        fr.Hide()


def window_close(name: str) -> None:
    fr = _engine.frames.get(name)
    if fr:
        fr.Close()


def window_raise(name: str) -> None:
    fr = _engine.frames.get(name)
    if fr:
        fr.Raise()


def window_set(name: str, prop: str, value: Any) -> bool:
    """Window-specific property setter (title, size, pos, icon, fullscreen, ...)."""
    fr = _engine.frames.get(name)
    if not fr:
        return False
    p = prop.lower()
    try:
        if p in ("title", "text"):
            fr.SetTitle(str(value))
        elif p == "size":
            fr.SetSize(value)
        elif p == "pos":
            fr.SetPosition(value)
        elif p == "fullscreen":
            fr.ShowFullScreen(bool(value))
        elif p == "maximized":
            fr.Maximize(bool(value))
        elif p == "iconized":
            fr.Iconize(bool(value))
        elif p == "min_size":
            fr.SetMinSize(value)
        elif p == "max_size":
            fr.SetMaxSize(value)
        elif p == "background" or p in ("bg", "bg_color"):
            fr.SetBackgroundColour(_wx_colour(value))
            fr.Refresh()
        elif p == "transparent":
            fr.SetTransparent(int(value))
        elif p == "always_on_top":
            fr.SetWindowStyleFlag(fr.GetWindowStyleFlag() | wx.STAY_ON_TOP
                                  if value else fr.GetWindowStyleFlag() & ~wx.STAY_ON_TOP)
        elif p == "icon" and isinstance(value, str) and os.path.exists(value):
            fr.SetIcon(wx.Icon(value))
        elif p == "enabled":
            fr.Enable(bool(value))
        else:
            return False
        return True
    except Exception:
        return False


def window_get(name: str, prop: str) -> Any:
    fr = _engine.frames.get(name)
    if not fr:
        return None
    p = prop.lower()
    try:
        if p in ("title", "text"):
            return fr.GetTitle()
        if p == "size":
            return fr.GetSize().Get()
        if p == "pos":
            return fr.GetPosition().Get()
        if p == "fullscreen":
            return fr.IsFullScreen()
        if p == "maximized":
            return fr.IsMaximized()
        if p == "iconized":
            return fr.IsIconized()
        if p == "enabled":
            return fr.IsEnabled()
        if p == "visible":
            return fr.IsShown()
        if p == "transparent":
            return fr.GetTransparent() if hasattr(fr, "GetTransparent") else None
    except Exception:
        pass
    return None


def window_save_geometry(name: str, path: str = "window_geometry.json") -> bool:
    """Persist window size/position/maximized state to disk."""
    fr = _engine.frames.get(name)
    if not fr:
        return False
    data = _load_json(path)
    pos, size = fr.GetPosition().Get(), fr.GetSize().Get()
    data[name] = {"pos": list(pos), "size": list(size),
                  "maximized": fr.IsMaximized()}
    return _save_json(path, data)


def window_restore_geometry(name: str, path: str = "window_geometry.json") -> bool:
    fr = _engine.frames.get(name)
    if not fr:
        return False
    data = _load_json(path).get(name)
    if not data:
        return False
    try:
        fr.SetPosition(tuple(data["pos"]))
        fr.SetSize(tuple(data["size"]))
        if data.get("maximized"):
            fr.Maximize(True)
        return True
    except Exception:
        return False


# ==============================================================================
# Layout primitives
# ==============================================================================

def panel(name: str, owner: str = "", orientation: str = "vertical",
          proportion: int = 0, expand: bool = False, border: int = 0,
          align: Optional[str] = None, fixed: bool = False,
          bg: Optional[Any] = None, padx=None, pady=None,
           fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    if bg is not None:
        p.SetBackgroundColour(_wx_colour(bg))
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(p, name, wx.BoxSizer(direction))
    # PATCHED (#B-panel): lay the panel out now so its sizer positions
    # any later children correctly; the parent sizer also lays it out
    # via #17 (_add_widget layouts the parent).
    try:
        p.Layout()
    except Exception:
        pass
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def box(name: str, owner: str = "", orientation: str = "vertical",
       proportion: int = 0, expand: bool = False, border: int = 0,
       align: Optional[str] = None, padx=None, pady=None) -> Optional[wx.Panel]:
    """Alias for panel() with a horizontal/vertical box sizer."""
    return panel(name, owner, orientation, proportion, expand, border, align,
                 padx=padx, pady=pady)


def panel_scrolled(name, owner="", orientation="vertical",
                   proportion=1, expand=True, border=0, align=None,
                   fixed=False, rate=20, padx=None, pady=None,
                    fgcolor=None, bgcolor=None):
    """Scrolled container panel."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.lib.scrolledpanel.ScrolledPanel(parent)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    sz = wx.BoxSizer(direction)
    p.SetSizer(sz)
    p.SetupScrolling(scroll_x=True, scroll_y=True, rate_x=rate, rate_y=rate)
    _engine.views[name] = p
    _engine.sizers[name] = sz
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def grid_layout(name, owner="", rows=0, cols=2,
                hgap=5, vgap=5, proportion=1, expand=True,
                border=0, align=None, fixed=False, padx=None, pady=None,
                 fgcolor=None, bgcolor=None):
    """Fixed grid layout panel."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sizer = wx.GridSizer(rows, cols, vgap, hgap)
    p.SetSizer(sizer)
    _engine.views[name] = p
    _engine.sizers[name] = sizer
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def flex_grid(name, owner="", rows=0, cols=2, hgap=5, vgap=5,
              growable: Optional[Sequence[int]] = None,
              growable_rows: Optional[Sequence[int]] = None,
              proportion=1, expand=True, border=0, align=None, fixed=False, padx=None, pady=None,
               fgcolor=None, bgcolor=None):
    """FlexGridSizer panel; growable/growable_rows list column/row indices to grow."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sizer = wx.FlexGridSizer(rows=rows, cols=cols, vgap=vgap, hgap=hgap)
    for gi in (growable or []):
        if 0 <= gi < cols:
            sizer.AddGrowableCol(gi)
    for gi in (growable_rows or []):
        if rows <= 0 or 0 <= gi < rows:
            sizer.AddGrowableRow(gi)
    p.SetSizer(sizer)
    _engine.views[name] = p
    _engine.sizers[name] = sizer
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def gridbag(name, owner="", proportion=1, expand=True, border=0,
            align=None, fixed=False, padx=None, pady=None,
             fgcolor=None, bgcolor=None):
    """GridBagSizer panel - precise positioning via gridbag_add()."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sizer = wx.GridBagSizer(hgap=5, vgap=5)
    p.SetSizer(sizer)
    _engine.views[name] = p
    _engine.sizers[name] = sizer
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def gridbag_add(name: str, widget, row: int, col: int,
                rowspan: int = 1, colspan: int = 1,
                expand: bool = False, border: int = 0,
                align: Optional[str] = None) -> Any:
    """Place an already-created widget into a gridbag at (row, col)."""
    sizer = _engine.sizers.get(name)
    if sizer is None or not isinstance(sizer, wx.GridBagSizer):
        return None
    flags = _resolve_flags(expand, align)
    if border:
        flags |= wx.ALL
    item = wx.GBPosition(row, col)
    span = wx.GBSpan(rowspan, colspan)
    if sizer.GetItem(widget) is not None:
        # Already placed via owner=<gridbag>: move it instead of double-adding.
        sizer.SetItemPosition(widget, item)
        sizer.SetItemSpan(widget, span)
        _layout_parent(sizer, widget)
        return widget
    sizer.Add(widget, item, span, flags, border)
    try:
        _parent = sizer.GetContainingWindow()
        if _parent is not None:
            _parent.Layout()
    except Exception:
        pass
    return widget


def wrap_layout(name, owner="", orientation="horizontal",
                proportion=1, expand=True, border=0, align=None, fixed=False, padx=None, pady=None,
                 fgcolor=None, bgcolor=None):
    """Wrap sizer: items flow and wrap to next line when out of space."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    direction = wx.HORIZONTAL if orientation.lower() == "horizontal" else wx.VERTICAL
    # REMOVE_LEADING_WHITE_SPACE may be named differently across wx builds; guard it.
    wrap_flags = getattr(wx, "REMOVE_LEADING_WHITE_SPACE", 0)
    sizer = wx.WrapSizer(direction, flags=wrap_flags)
    p.SetSizer(sizer)
    _engine.views[name] = p
    _engine.sizers[name] = sizer
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def static_box(name, owner="", label="", orientation="vertical",
               proportion=0, expand=False, border=0, align=None, fixed=False, padx=None, pady=None,
                fgcolor=None, bgcolor=None):
    """A panel framed by a titled static box (group box)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    box_outer = wx.StaticBox(parent, label=label)
    sizer = wx.StaticBoxSizer(box_outer,
                              wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL)
    # A StaticBoxSizer already owns (and internally lays out) the static-box
    # window, so do NOT call box_outer.SetSizer(sizer) and do NOT add the box
    # *window* to the parent sizer. Either triggers wx's "!m_containingSizer"
    # assertion: "Adding a window already in a sizer, detach it first!". The
    # canonical usage is to add the SIZER itself to the parent sizer.
    _engine.views[name] = box_outer
    _engine.sizers[name] = sizer
    _apply_colors(box_outer, fgcolor, bgcolor)
    _add_widget(sizer, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)
    return box_outer


def grid_add(name: str, widget_fn: Callable[..., Any], *args, **kwargs) -> Any:
    """Add a widget to a grid_layout at the next free cell."""
    kwargs.pop("owner", None)
    widget = widget_fn(*args, owner=name, **kwargs)
    return widget


def splitter(name: str, owner: str = "", orientation: str = "horizontal",
             proportion: int = 1, expand: bool = True,
             min_pane: int = 50, border: int = 0, align: Optional[str] = None,
             fixed: bool = False, padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.SplitterWindow]:
    """Splitter: add panes with splitter_add(name, owner, orientation)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.SP_LIVE_UPDATE | wx.SP_3DSASH
    sp = wx.SplitterWindow(parent, style=style)
    try:
        sp.SetMinimumPaneSize(min_pane)
    except Exception:
        pass
    _engine.widgets[name] = sp
    _engine.sizers[name] = None
    _apply_colors(sp, fgcolor, bgcolor)
    return _add_widget(sp, owner, proportion, expand, border, align, fixed,
                       padx=padx, pady=pady)


def splitter_add(name: str, owner: str, orientation: str = "vertical") -> Optional[wx.Panel]:
    """Add a pane (a panel with its own sizer) to splitter `owner`; the pane
    itself is registered as `name` (cascading ownership)."""
    sp = _engine.widgets.get(owner)
    if not isinstance(sp, wx.SplitterWindow):
        return None
    p = wx.Panel(sp)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(p, name, wx.BoxSizer(direction))
    if sp.GetWindow1() is None:
        sp.Initialize(p)
    else:
        w1 = sp.GetWindow1()
        w2 = sp.GetWindow2()
        if w2 is None:
            if direction == wx.VERTICAL:
                sp.SplitVertically(w1, p)
            else:
                sp.SplitHorizontally(w1, p)
        else:
            # Already split - replace window2
            sp.ReplaceWindow(w2, p)
    # PATCHED (#B-split): layout the pane and the splitter so the pane's
    # children are positioned immediately on GTK.
    try:
        p.Layout()
    except Exception:
        pass
    try:
        sp.Layout()
    except Exception:
        pass
    return p


def splitter_split(name: str, sash_position: int = 200,
                   mode: str = "vertical") -> None:
    sp = _engine.widgets.get(name)
    if isinstance(sp, wx.SplitterWindow):
        if not sp.IsSplit():
            hidden = getattr(sp, "_yabgui_hidden_pane", "second")
            if hidden == "first":
                w1 = getattr(sp, "_yabgui_last_pane1", None)
                w2 = sp.GetWindow1()
            else:
                w1 = sp.GetWindow1()
                w2 = getattr(sp, "_yabgui_last_pane2", None)
            if w1 and w2:
                if mode == "vertical":
                    sp.SplitVertically(w1, w2, sash_position)
                else:
                    sp.SplitHorizontally(w1, w2, sash_position)
        else:
            sp.SetSashPosition(sash_position)


def splitter_sash(name: str, position: int) -> None:
    sp = _engine.widgets.get(name)
    if isinstance(sp, wx.SplitterWindow):
        sp.SetSashPosition(position)


def splitter_unsplit(name: str, pane: str = "second") -> None:
    sp = _engine.widgets.get(name)
    if isinstance(sp, wx.SplitterWindow) and sp.IsSplit():
        if pane == "first":
            try:
                sp._yabgui_last_pane1 = sp.GetWindow1()
            except Exception:
                pass
            sp._yabgui_hidden_pane = "first"
            sp.Unsplit(sp.GetWindow1())
        else:
            try:
                sp._yabgui_last_pane2 = sp.GetWindow2()
            except Exception:
                pass
            sp._yabgui_hidden_pane = "second"
            sp.Unsplit()


def splitter_ratio(name: str, ratio: float = 0.8) -> bool:
    """Keep the splitter's first pane at a fixed fraction of the width/height
    when the window is resized (the rest goes to the second pane)."""
    sp = _engine.widgets.get(name)
    if not isinstance(sp, wx.SplitterWindow):
        return False

    def _apply():
        try:
            cw = sp.GetClientSize().GetWidth()
            if cw > 50:
                sp.SetSashPosition(int(cw * float(ratio)))
        except Exception:
            pass

    def _on_size(evt):
        _apply()
        evt.Skip()

    sp.Bind(wx.EVT_SIZE, _on_size)
    _apply()
    wx.CallAfter(_apply)
    return True


def spacer(name: str, owner: str, size: int = 10, proportion: int = 0) -> None:
    """Insert empty space into a sizer-based container."""
    sizer = _engine.sizers.get(owner)
    if not sizer:
        return
    sizer.AddSpacer(size)


def stretch_spacer(owner: str, proportion: int = 1) -> None:
    """Insert a growing stretch spacer into a sizer-based container."""
    sizer = _engine.sizers.get(owner)
    if not sizer:
        return
    sizer.AddStretchSpacer(proportion)


# ==============================================================================
# Containers: notebook / listbook / choicebook / collapsible
# ==============================================================================

def tabview(name: str, owner: str = "", proportion: int = 1,
            expand: bool = True, border: int = 0,
            align: Optional[str] = None,
            style: str = "top", padx=None, pady=None,
             fgcolor=None, bgcolor=None) -> Optional[wx.Notebook]:
    """Tabbed notebook. style: top|bottom|left|right."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    styles = {"top": wx.NB_TOP, "bottom": wx.NB_BOTTOM,
              "left": wx.NB_LEFT, "right": wx.NB_RIGHT}
    nb = wx.Notebook(parent, style=styles.get(style.lower(), wx.NB_TOP))
    _engine.widgets[name] = nb
    _apply_colors(nb, fgcolor, bgcolor)
    return _add_widget(nb, owner, proportion, expand, border, align, padx=padx, pady=pady)


def tabview_add(name: str, owner: str = "", text: str = "",
                orientation: str = "vertical",
                bitmap: Optional[str] = None) -> str:
    nb = _engine.widgets.get(owner)
    if not isinstance(nb, wx.Notebook):
        return ""
    p = wx.Panel(nb)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(p, name, wx.BoxSizer(direction))
    if bitmap and os.path.exists(bitmap):
        nb.AddPage(p, text, bitmap=wx.Bitmap(bitmap, wx.BITMAP_TYPE_ANY))
    else:
        nb.AddPage(p, text)
    # PATCHED (#B): force a layout pass so the page panel's sizer
    # positions its children immediately. Without this, GTK leaves the
    # page panel at its default small size until the next frame resize
    # re-lays the notebook.
    try:
        p.Layout()
    except Exception:
        pass
    # PATCHED (#C): tell the notebook to recompute the page's minimum
    # size after the page has laid itself out.
    try:
        nb.Layout()
    except Exception:
        pass
    return name


def tabview_remove(name: str, tab_index: int) -> bool:
    nb = _engine.widgets.get(name)
    if isinstance(nb, wx.Notebook) and 0 <= tab_index < nb.GetPageCount():
        nb.DeletePage(tab_index)
        return True
    return False


def tabview_select(name: str, index_or_text) -> bool:
    nb = _engine.widgets.get(name)
    if not isinstance(nb, wx.Notebook):
        return False
    if isinstance(index_or_text, int):
        nb.SetSelection(index_or_text)
        return True
    for i in range(nb.GetPageCount()):
        if nb.GetPageText(i) == index_or_text:
            nb.SetSelection(i)
            return True
    return False


def tabview_count(name: str) -> int:
    nb = _engine.widgets.get(name)
    return nb.GetPageCount() if isinstance(nb, wx.Notebook) else 0


def tabview_current(name: str) -> int:
    nb = _engine.widgets.get(name)
    return nb.GetSelection() if isinstance(nb, wx.Notebook) else -1


def tabview_text(name: str, index: int) -> str:
    nb = _engine.widgets.get(name)
    return nb.GetPageText(index) if isinstance(nb, wx.Notebook) else ""


def tabview_set_text(name: str, index: int, text: str) -> bool:
    """Rename the tab at `index` (e.g. to show a modified marker)."""
    nb = _engine.widgets.get(name)
    if isinstance(nb, wx.Notebook) and 0 <= index < nb.GetPageCount():
        try:
            nb.SetPageText(int(index), str(text))
            return True
        except Exception:
            return False
    return False


def listbook(name: str, owner: str = "", proportion: int = 1,
             expand: bool = True, border: int = 0, padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Notebook variant that shows page list on the left (iconic on some OS)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    nb = wx.Listbook(parent, style=wx.LB_LEFT)
    _engine.widgets[name] = nb
    _apply_colors(nb, fgcolor, bgcolor)
    return _add_widget(nb, owner, proportion, expand, border, padx=padx, pady=pady)


def choicebook(name: str, owner: str = "", proportion: int = 1,
               expand: bool = True, border: int = 0, padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Notebook variant where pages are chosen from a drop-down."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    nb = wx.Choicebook(parent)
    _engine.widgets[name] = nb
    _apply_colors(nb, fgcolor, bgcolor)
    return _add_widget(nb, owner, proportion, expand, border, padx=padx, pady=pady)


def collapsible(name, owner="", label="Details",
                expanded=True, proportion=0, expand=False,
                border=0, align=None, fixed=False, padx=None, pady=None,
                 fgcolor=None, bgcolor=None):
    """Collapsible container."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    cp = wx.CollapsiblePane(parent, label=label)
    cp.Collapse(not expanded)
    inner = cp.GetPane()
    _create_view(inner, name, wx.BoxSizer(wx.VERTICAL))
    _engine.widgets[name + ".__cp"] = cp

    def _on_collapse(evt):
        try:
            cp.GetGrandParent().Layout()
        except Exception:
            pass
        evt.Skip()
    cp.Bind(wx.EVT_COLLAPSIBLEPANE_CHANGED, _on_collapse)
    _apply_colors(cp, fgcolor, bgcolor)
    return _add_widget(cp, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


def accordion(name, owner="", proportion=1, expand=True, border=0):
    """A vertical stack of collapsible sections.

    Add sections with accordion_add(name, title, expanded=True) which returns
    the view name to populate.
    """
    return panel_scrolled(name, owner, orientation="vertical",
                          proportion=proportion, expand=expand, border=border)


def accordion_add(name: str, title: str, expanded: bool = True) -> str:
    """Append a collapsible section to an accordion; returns its inner view name."""
    # PATCHED: use a per-accordion counter instead of id(title).
    counter_key = f"{name}.__sect_counter"
    n = int(_engine.widgets.get(counter_key, 0))
    _engine.widgets[counter_key] = n + 1
    sect_name = f"{name}.sect{n}"
    collapsible(sect_name, owner=name, label=title, expanded=expanded,
                proportion=0, expand=True, border=4)
    return sect_name


# ==============================================================================
# Menus
# ==============================================================================

def menubar(name: str, owner: str,
            fgcolor=None, bgcolor=None) -> Optional[wx.MenuBar]:
    # PATCHED: per-owner default menubar so multiple frames don't
    # share (and clobber) a single '__default__' key.
    fr = _get_frame_for(owner)
    if not fr:
        return None
    key = name if name != "__default__" else f"__default__.{owner}"
    if key not in _engine.menubars:
        bar = wx.MenuBar()
        fr.SetMenuBar(bar)
        _engine.menubars[key] = bar
    _apply_colors(_engine.menubars[key], fgcolor, bgcolor)
    return _engine.menubars[key]


def menu(name: str, owner: str, label: str) -> Optional[wx.Menu]:
    # PATCHED: menu() uses per-owner default bar
    bar = menubar("__default__", owner)
    if bar is None:
        return None
    m = wx.Menu()
    bar.Append(m, label)
    _engine.menus[name] = m
    return m


def submenu(name: str, owner: str, text: str) -> Optional[wx.Menu]:
    """Append a submenu to an existing menu; returns the new menu object."""
    m = _engine.menus.get(owner)
    if m is None:
        return None
    sub = wx.Menu()
    m.AppendSubMenu(sub, text)
    _engine.menus[name] = sub
    return sub


def menu_item(name: str, owner: str, text: str,
              handler: Optional[Callable[[wx.CommandEvent], None]] = None,
              id: Optional[int] = None,
              help: str = "", kind: str = "normal",
              checked: bool = False, enabled: bool = True,
              bitmap: Optional[str] = None,
              fgcolor=None, bgcolor=None) -> int:
    m = _engine.menus.get(owner)
    if m is None:
        return -1
    _id = id if id is not None else wx.NewIdRef()
    if kind == "check":
        item = m.AppendCheckItem(_id, text, help)
        item.Check(checked)
    elif kind == "radio":
        item = m.AppendRadioItem(_id, text, help)
        item.Check(checked)
    elif kind == "separator":
        m.AppendSeparator()
        return -1
    else:
        item = m.Append(_id, text, help)
    item.Enable(enabled)
    if fgcolor is not None:
        try:
            item.SetTextColour(_wx_colour(fgcolor))
        except Exception:
            pass
    if bgcolor is not None:
        try:
            item.SetBackgroundColour(_wx_colour(bgcolor))
        except Exception:
            pass
    if bitmap and os.path.exists(bitmap):
        try:
            item.SetBitmap(wx.Bitmap(bitmap, wx.BITMAP_TYPE_ANY))
        except Exception:
            pass
    if handler:
        fr = None
        for f in _engine.frames.values():
            if f.GetMenuBar() and f.GetMenuBar().FindItemById(_id):
                fr = f
                break
        if fr is None:
            fr = next(iter(_engine.frames.values())) if _engine.frames else None
        if fr:
            fr.Bind(wx.EVT_MENU, _wrap_cb(handler), id=_id)
    _engine.widgets[name] = item
    return int(_id)


def menu_check(name: str, owner: str, checked: bool) -> bool:
    m = _engine.menus.get(owner)
    item = _engine.widgets.get(name)
    if isinstance(item, wx.MenuItem) and hasattr(item, "Check"):
        item.Check(checked)
        return True
    return False


def menu_checked(name: str, owner: str = "") -> bool:
    """Read a checkable menu item's state (False if not found)."""
    item = _engine.widgets.get(name)
    try:
        if isinstance(item, wx.MenuItem):
            return bool(item.IsChecked())
    except Exception:
        pass
    return False


def menu_enable(name: str, owner: str, enabled: bool) -> bool:
    item = _engine.widgets.get(name)
    if isinstance(item, wx.MenuItem):
        item.Enable(enabled)
        return True
    return False


def menu_item_text(name: str, owner: str, text: str) -> bool:
    item = _engine.widgets.get(name)
    if isinstance(item, wx.MenuItem):
        item.SetItemLabel(text)
        return True
    return False


def menubar_attach(name: str, owner: str) -> None:
    """Attach a previously-created menubar (named ``name``) to the frame for
    ``owner``. ``menubar()`` already attaches on creation, so this is mainly
    useful after a detach or to move a bar to a different frame."""
    fr = _get_frame_for(owner)
    if fr and name in _engine.menubars:
        fr.SetMenuBar(_engine.menubars[name])


def menubar_enable(name: str, enabled: bool = True) -> bool:
    """Enable or disable every top-level menu in the menubar named ``name``.

    (Previously this function was misnamed: its body called
    ``fr.SetMenuBar(...)`` -- attaching the bar rather than enabling it --
    and its second argument was an owner string, not a boolean. It now
    genuinely enables/disables; the old attach behaviour lives in
    ``menubar_attach``.)
    """
    bar = _engine.menubars.get(name)
    if bar is None:
        return False
    try:
        for i in range(bar.GetMenuCount()):
            bar.EnableTop(i, enabled)
        return True
    except Exception:
        return False


def menubar_get(name: str, owner: Optional[str] = None) -> Optional[wx.MenuBar]:
    # PATCHED: accept an owner so callers can recover the per-owner
    # default bar created by the per-owner menubar() fix.
    if owner is not None and name == "__default__":
        name = f"__default__.{owner}"
    bar = _engine.menubars.get(name)
    if bar is None and owner is None and name == "__default__":
        for k, v in _engine.menubars.items():
            if k == "__default__" or k.startswith("__default__."):
                return v
    return bar


def recent_files_init(name: str, owner: str, label: str = "Recent Files",
                      max_items: int = 10,
                      on_open: Optional[Callable[[str], None]] = None,
                      path: str = "recent_files.json") -> None:
    """Create a 'Recent Files' submenu; loaded from JSON, rebuilt on change."""
    # PATCHED: create the recent-files menu exactly once, and ensure
    # the per-owner default menubar exists before appending to it.
    if "recent_root" not in _engine.menus:
        _engine.menus["recent_root"] = wx.Menu()
        bar = _engine.menubars.get(f"__default__.{owner}")
        if bar is None:
            bar = menubar("__default__", owner)  # creates + attaches
        if bar:
            bar.Append(_engine.menus["recent_root"], label)
    _engine.recent_menu = name
    _engine.recent_owner = owner
    _engine.recent_max = max_items
    _engine.recent_files = _load_json(path).get("files", [])[:max_items]
    _rebuild_recent_menu(on_open)


def recent_files_add(path: str,
                     on_open: Optional[Callable[[str], None]] = None) -> None:
    """Record a file in the recent list (de-duped, newest first)."""
    if path in _engine.recent_files:
        _engine.recent_files.remove(path)
    _engine.recent_files.insert(0, path)
    _engine.recent_files = _engine.recent_files[:_engine.recent_max]
    _save_json("recent_files.json", {"files": _engine.recent_files})
    if _engine.recent_menu and on_open:
        _rebuild_recent_menu(on_open)


def _rebuild_recent_menu(on_open: Optional[Callable[[str], None]]) -> None:
    m = _engine.menus.get(_engine.recent_menu or "recent_root")
    if m is None:
        return
    for item in list(m.GetMenuItems()):
        m.Delete(item)
    if not _engine.recent_files:
        item = m.Append(wx.ID_ANY, "(empty)")
        item.Enable(False)
        return
    for i, p in enumerate(_engine.recent_files):
        label = f"&{i + 1} {os.path.basename(p)}"
        _id = _new_id()
        m.Append(_id, label, p)
        if on_open:
            # PATCHED: bind to the recent menu's owner frame.
            fr = _get_frame_for(_engine.recent_owner or "") \
                 or (next(iter(_engine.frames.values())) if _engine.frames else None)
            if fr:
                fr.Bind(wx.EVT_MENU, lambda evt, fp=p: on_open(fp), id=_id)


# ==============================================================================
# Context menus / popup menus
# ==============================================================================

def context_menu(name: str, owner: Optional[str] = None) -> Optional[wx.Menu]:
    """Create a context menu by name (not attached to a menu bar)."""
    m = wx.Menu()
    _engine.menus[name] = m
    return m


def context_menu_item(name: str, owner: str, text: str,
                      handler: Optional[Callable] = None, kind: str = "normal",
                      enabled: bool = True, checked: bool = False) -> int:
    return menu_item(name, owner, text, handler=handler,
                     kind=kind, enabled=enabled, checked=checked)


def popup_menu(name: str, owner: Optional[str] = None,
               pos: Optional[Tuple[int, int]] = None) -> bool:
    """Show a context menu at the cursor (or at pos within owner)."""
    m = _engine.menus.get(name)
    if m is None:
        return False
    win = None
    if owner:
        win = _engine.widgets.get(owner) or _engine.views.get(owner) \
            or _engine.frames.get(owner)
    if win is None:
        win = wx.FindFocus() or (next(iter(_engine.frames.values()))
                                 if _engine.frames else None)
    if win is None:
        return False
    if pos is None:
        win.PopupMenu(m)
    else:
        win.PopupMenu(m, pos)
    return True


def bind_context_menu(name: str, owner: str) -> bool:
    """Bind right-click on a widget to show a named context menu."""
    win = _engine.widgets.get(owner) or _engine.views.get(owner)
    if win is None:
        return False

    def _on_ctx(evt):
        evt.Skip()
        popup_menu(name, owner=owner, pos=evt.GetPosition())

    win.Bind(wx.EVT_CONTEXT_MENU, _on_ctx)
    return True


# ==============================================================================
# Keyboard shortcuts (accelerators)
# ==============================================================================

_ACCEL_FLAGS = {
    "ctrl": wx.ACCEL_CTRL, "cmd": wx.ACCEL_CTRL,
    "alt": wx.ACCEL_ALT, "shift": wx.ACCEL_SHIFT,
    "normal": wx.ACCEL_NORMAL, "": wx.ACCEL_NORMAL,
}


def _parse_accel(spec: str) -> Tuple[int, int]:
    """Parse 'Ctrl+S', 'Ctrl+Shift+K', 'F5', 'Alt+F4' into (flags, key)."""
    parts = [p.strip() for p in spec.split("+")]
    flags = 0
    key = ""
    for p in parts:
        low = p.lower()
        if low in _ACCEL_FLAGS:
            flags |= _ACCEL_FLAGS[low]
        else:
            key = p
    if not key:
        return (0, 0)
    # function keys
    m = re.match(r'^F(\d+)$', key, re.I)
    if m:
        return (flags, getattr(wx, f"WXK_{key.upper()}", 0) or
                (wx.WXK_F1 + int(m.group(1)) - 1))
    specials = {"DEL": wx.WXK_DELETE, "INS": wx.WXK_INSERT, "TAB": wx.WXK_TAB,
                "RETURN": wx.WXK_RETURN, "ENTER": wx.WXK_RETURN,
                "HOME": wx.WXK_HOME, "END": wx.WXK_END,
                "PGUP": wx.WXK_PAGEUP, "PGDN": wx.WXK_PAGEDOWN,
                "SPACE": wx.WXK_SPACE, "ESC": wx.WXK_ESCAPE,
                "LEFT": wx.WXK_LEFT, "RIGHT": wx.WXK_RIGHT,
                "UP": wx.WXK_UP, "DOWN": wx.WXK_DOWN,
                "BACK": wx.WXK_BACK,
                # PATCHED: add punctuation keys that ord() can't handle.
                "PLUS": getattr(wx, "WXK_ADD", 0) or ord("+"),
                "MINUS": getattr(wx, "WXK_SUBTRACT", 0) or ord("-"),
                "COMMA": ord(","), "PERIOD": ord("."),
                "SLASH": ord("/"), "BACKSLASH": ord("\\"),
                "SEMICOLON": ord(";"), "QUOTE": ord("'"),
                "LBRACKET": ord("["), "RBRACKET": ord("]")}
    if key.upper() in specials:
        return (flags, specials[key.upper()])
    if len(key) == 1:
        return (flags, ord(key.upper()))
    # PATCHED: unknown multi-char key -> no accelerator, not a crash.
    return (0, 0)


def shortcut(owner: str, spec: str, handler: Callable,
             id: Optional[int] = None) -> int:
    """Register a keyboard shortcut on a frame/window.

    spec examples: 'Ctrl+S', 'Ctrl+Shift+N', 'F5', 'Alt+F4', 'Ctrl+Plus'.
    Returns the accelerator id (also usable with menu_item id=...).
    """
    fr = _get_frame_for(owner) or _engine.frames.get(owner)
    if fr is None:
        return -1
    flags, key = _parse_accel(spec)
    if key == 0:
        return -1
    _id = id if id is not None else _new_id()
    fr.Bind(wx.EVT_MENU, _wrap_cb(handler), id=_id)
    entries = list(_engine.accelerators.get(owner, []))
    entries.append((flags, key, _id, handler))
    _engine.accelerators[owner] = entries
    _apply_accelerators(owner)
    return _id


def _apply_accelerators(owner: str) -> None:
    fr = _get_frame_for(owner) or _engine.frames.get(owner)
    if fr is None:
        return
    entries = _engine.accelerators.get(owner, [])
    if not entries:
        return
    accel = [(e[0], e[1], e[2]) for e in entries]
    try:
        fr.SetAcceleratorTable(wx.AcceleratorTable(accel))
    except Exception:
        pass


# ==============================================================================
# Toolbars
# ==============================================================================

def toolbar(name: str, owner: str, style: str = "flat") -> Optional[wx.ToolBar]:
    fr = _get_frame_for(owner)
    if not fr:
        return None
    styles = {
        "flat": wx.TB_FLAT, "horz": wx.TB_HORIZONTAL, "text": wx.TB_TEXT,
        "icons": wx.TB_DEFAULT_STYLE, "right": wx.TB_RIGHT, "bottom": wx.TB_BOTTOM,
        "noicons": wx.TB_NOICONS, "horz_text": wx.TB_HORZ_LAYOUT | wx.TB_TEXT,
    }
    tb = fr.CreateToolBar(styles.get(style.lower(), wx.TB_FLAT))
    _engine.toolbars[name] = tb
    return tb


def toolbar_button(name: str, owner: str, text: str = "",
                   bitmap_path: Optional[str] = None,
                   handler: Optional[Callable[[wx.CommandEvent], None]] = None,
                   tooltip: str = "", kind: str = "button",
                   bitmap_kind: str = "execute",
                   size: Tuple[int, int] = (16, 16)) -> int:
    """Add a tool to a toolbar.

    If `bitmap_path` is missing or the file doesn't exist, a stock icon
    from wx.ArtProvider is used so Realize() always succeeds on MSW.
    `bitmap_kind` may be 'execute','run','stop','open','save','saveas','new',
    'print','help','plus','minus','refresh','undo','redo','quit','exit',
    'info','warning','error','question','config','find','replace','copy',
    'cut','paste','delete','folder','file','home','back','forward','up',...
    """
    tb = _engine.toolbars.get(owner)
    if tb is None:
        return -1

    if kind == "separator":
        tb.AddSeparator()
        tb.Realize()
        return -1

    _id = wx.NewIdRef()
    # AddTool/AddCheckTool/AddRadioTool require a plain int tool id; some sip
    # bindings reject the WindowIDRef returned by NewIdRef ("argument 1 has
    # unexpected type 'WindowIDRef'").
    _id_int = int(_id)
    bmp = _bmp_from_path(bitmap_path, size) if bitmap_path else wx.NullBitmap
    if not bmp.IsOk():
        bmp = _art_bitmap(bitmap_kind, size)
    _help = tooltip or ""

    if kind == "check":
        tb.AddCheckTool(_id_int, text or "", bmp, bmp, shortHelp=_help)
    elif kind == "radio":
        tb.AddRadioTool(_id_int, text or "", bmp, bmp, shortHelp=_help)
    elif kind == "dropdown":
        # Dropdown tool: ITEM_DROPDOWN kind, with the menu attached via
        # SetDropdownMenu (Phoenix's AddTool has no menu= parameter, and the
        # returned ToolBarToolBase is an opaque handle, not the place to set it).
        m = wx.Menu()
        tb.AddTool(_id_int, text or "", bmp, wx.NullBitmap,
                   kind=wx.ITEM_DROPDOWN, shortHelp=_help, longHelp="")
        try:
            tb.SetDropdownMenu(_id_int, m)
        except Exception:
            pass
        _engine.menus[name + ".__menu"] = m
    else:
        tb.AddTool(_id_int, text or "", bmp, shortHelp=_help)

    tb.Realize()

    # PATCHED: bind toolbar handlers on the toolbar, dispatch by id.
    # Frame-level EVT_TOOL binding depends on the tool id surviving
    # AddTool+Realize unchanged; on GTK it can be remapped, so the
    # frame-level bind misses the event. Bind on the toolbar itself.
    if handler:
        tb.Bind(wx.EVT_TOOL, _wrap_cb(handler), id=_id_int)

    _engine.widgets[name] = _id_int
    return _id_int


def toolbar_label(name: str, owner: str, text: str) -> bool:
    tb = _engine.toolbars.get(owner)
    if tb is None:
        return False
    lbl = wx.StaticText(tb, label=text)
    tb.AddControl(lbl)
    tb.Realize()
    _engine.widgets[name] = lbl
    return True


def toolbar_choice(name: str, owner: str, choices: Sequence[str],
                   on_select: Optional[Callable] = None) -> bool:
    tb = _engine.toolbars.get(owner)
    if tb is None:
        return False
    ch = wx.Choice(tb, choices=list(choices))
    tb.AddControl(ch)
    tb.Realize()
    if on_select:
        ch.Bind(wx.EVT_CHOICE, _wrap_cb(on_select))
    _engine.widgets[name] = ch
    return True


def toolbar_separator(name: str = "", owner: str = "") -> None:
    tb = _engine.toolbars.get(owner)
    if tb:
        tb.AddSeparator()
        tb.Realize()


def toolbar_dropdown_menu(name: str) -> Optional[wx.Menu]:
    return _engine.menus.get(name + ".__menu")


def toolbar_realize(toolbar_name: str) -> None:
    tb = _engine.toolbars.get(toolbar_name)
    if tb:
        tb.Realize()


# ==============================================================================
# Status bars
# ==============================================================================

def statusbar(owner: str, fields: int = 1,
              widths: Optional[Sequence[int]] = None,
              text: str = "", style: str = "raised",
              fgcolor=None, bgcolor=None) -> Optional[wx.StatusBar]:
    fr = _get_frame_for(owner)
    if not fr:
        return None
    sb = fr.GetStatusBar()
    if not sb:
        sb = fr.CreateStatusBar(fields)
    _apply_colors(sb, fgcolor, bgcolor)
    # Pin the field count explicitly. CreateStatusBar's `number` arg is not
    # always honoured in Phoenix, and a pre-existing bar (reused above) may
    # have fewer panes than requested -- either way the caller's `fields` must
    # take effect, or statusbar_set(..., field=N) trips the wx assertion
    # "invalid status bar field index".
    try:
        sb.SetFieldsCount(fields)
    except Exception:
        pass
    if widths:
        sb.SetStatusWidths(list(widths))
    if text:
        sb.SetStatusText(text, 0)
    _engine.statusbars[owner] = sb
    return sb


def statusbar_set(owner: str, text: str, field: int = 0) -> bool:
    sb = _engine.statusbars.get(owner)
    if not sb:
        return False
    # Guard against out-of-range field indices: SetStatusText raises a
    # wxAssertionError ("invalid status bar field index") that would crash the
    # app from inside an event handler if the bar has fewer panes than `field`.
    try:
        nfields = sb.GetFieldsCount()
    except Exception:
        nfields = None
    if isinstance(nfields, int) and (field < 0 or field >= nfields):
        return False
    sb.SetStatusText(text, field)
    return True


def statusbar_set_fields(owner: str, fields: int,
                         widths: Optional[Sequence[int]] = None) -> bool:
    sb = _engine.statusbars.get(owner)
    if not sb:
        return False
    sb.SetFieldsCount(fields)
    if widths:
        sb.SetStatusWidths(list(widths))
    return True


def statusbar_get(owner: str, field: int = 0) -> str:
    sb = _engine.statusbars.get(owner)
    return sb.GetStatusText(field) if sb else ""


def statusbar_icon(owner: str, field: int, bitmap: Any,
                   text: str = "") -> bool:
    """Draw an icon into a status bar field.

    wx.StatusBar does not embed controls natively, so the bitmap is painted
    into the field by a child wx.StaticBitmap positioned over the field's
    rect. The previous implementation ignored ``bitmap`` entirely (it only
    wrote ``text``); this places the bitmap and optionally overlays text.
    """
    sb = _engine.statusbars.get(owner)
    if not sb:
        return False
    bmp = _bmp_from_path(bitmap) if isinstance(bitmap, str) else None
    if bmp is None and isinstance(bitmap, wx.Bitmap):
        bmp = bitmap
    if bmp is None:
        # nothing to draw -- fall back to text-only
        if text:
            sb.SetStatusText(text, field)
        return False
    try:
        rect = sb.GetFieldRect(field)
    except Exception:
        rect = None
    key = f"{owner}.__sbicon_{field}"
    old = _engine.widgets.get(key)
    if old is not None:
        try:
            old.Destroy()
        except Exception:
            pass
    sb_bmp = wx.StaticBitmap(sb, bitmap=bmp)
    if rect is not None:
        try:
            sw, sh = bmp.GetWidth(), bmp.GetHeight()
            x = rect.x + max(0, (rect.width - sw) // 2)
            y = rect.y + max(0, (rect.height - sh) // 2)
            sb_bmp.SetPosition((x, y))
        except Exception:
            pass
    _engine.widgets[key] = sb_bmp
    if text:
        sb.SetStatusText(text, field)
    return True


# ==============================================================================
# Basic widgets
# ==============================================================================

def text(name: str, owner: str = "", text: str = "",
         proportion: int = 0, expand: bool = False, border: int = 0,
         align: Optional[str] = None, fixed: bool = False,
         font_size: Optional[int] = None,
         bold: bool = False, italic: bool = False, underline: bool = False,
         color: Optional[Any] = None, bg: Optional[Any] = None,
         wrap: Optional[int] = None, padx=None, pady=None,
          fgcolor=None, bgcolor=None) -> Optional[wx.StaticText]:
    if fgcolor is None and color is not None:
        fgcolor = color
    if bgcolor is None and bg is not None:
        bgcolor = bg
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = 0
    # PATCHED: only disable auto-resize when we are actually wrapping.
    if wrap is not None and wrap > 0:
        style = wx.ST_NO_AUTORESIZE
    w = wx.StaticText(parent, label=text, style=style)
    f = w.GetFont()
    if font_size:
        f.SetPointSize(int(font_size))
    if bold:
        f.SetWeight(wx.FONTWEIGHT_BOLD)
    if italic:
        f.SetStyle(wx.FONTSTYLE_ITALIC)
    if underline:
        f.SetUnderlined(True)
    if font_size or bold or italic or underline:
        w.SetFont(f)
    if color is not None:
        w.SetForegroundColour(_wx_colour(color))
    if bg is not None:
        w.SetBackgroundColour(_wx_colour(bg))
    if wrap is not None and wrap > 0:
        w.Wrap(wrap)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, fixed, padx=padx, pady=pady)


# Private alias for the text() widget function, so helpers that take a
# parameter named ``text`` (e.g. heading()) can call it without the local
# string shadowing the module-level function name.
_text = text


def heading(name: str, owner: str = "", text: str = "",
            level: int = 1, color: Optional[Any] = None,
            **kw) -> Optional[wx.StaticText]:
    sizes = {1: 22, 2: 17, 3: 14, 4: 12}
    col = color or {1: "#1f2937", 2: "#374151", 3: "#4b5563"}.get(level, "#000000")
    return _text(name, owner, text, font_size=sizes.get(level, 11),
                 bold=True, color=col, **kw)


def button(name: str, owner: str = "", text: str = "",
           on_click: Optional[Callable[[wx.CommandEvent], None]] = None,
           proportion: int = 0, expand: bool = False, border: int = 0,
           align: Optional[str] = None, enabled: bool = True,
           tooltip: str = "", bitmap: Optional[str] = None,
           default: bool = False, bg: Optional[Any] = None,
           fg: Optional[Any] = None, size: Optional[Tuple[int, int]] = None,
           id: Optional[int] = None, padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[wx.Button]:
    if fgcolor is None and fg is not None:
        fgcolor = fg
    if bgcolor is None and bg is not None:
        bgcolor = bg
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.BU_EXACTFIT if not expand else 0
    _id = id if id is not None else wx.ID_ANY
    w = wx.Button(parent, id=_id, label=text, style=style, size=size or wx.DefaultSize)
    w.Enable(enabled)
    if tooltip:
        w.SetToolTip(tooltip)
    if bitmap and os.path.exists(bitmap):
        try:
            w.SetBitmap(wx.Bitmap(bitmap, wx.BITMAP_TYPE_ANY))
        except Exception:
            pass
    if bg is not None:
        w.SetBackgroundColour(_wx_colour(bg))
    if fg is not None:
        w.SetForegroundColour(_wx_colour(fg))
    if on_click:
        w.Bind(wx.EVT_BUTTON, _wrap_cb(on_click))
    if default:
        w.SetDefault()
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def bitmap_button(name: str, owner: str = "", bitmap: Optional[str] = None,
                  art: str = "execute", size: Tuple[int, int] = (24, 24),
                  on_click: Optional[Callable] = None,
                  tooltip: str = "", enabled: bool = True,
                  proportion: int = 0, expand: bool = False, border: int = 0,
                  align: Optional[str] = None, padx=None, pady=None,
                   fgcolor=None, bgcolor=None) -> Optional[wx.BitmapButton]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    bmp = _bmp_from_path(bitmap, size) if bitmap else _art_bitmap(art, size)
    if not bmp.IsOk():
        bmp = wx.Bitmap(size[0], size[1])
    w = wx.BitmapButton(parent, bitmap=bmp, size=size)
    w.Enable(enabled)
    if tooltip:
        w.SetToolTip(tooltip)
    if on_click:
        w.Bind(wx.EVT_BUTTON, _wrap_cb(on_click))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def toggle_button(name: str, owner: str = "", text: str = "",
                  value: bool = False,
                  on_toggle: Optional[Callable[[wx.CommandEvent], None]] = None,
                  proportion: int = 0, expand: bool = False, border: int = 0,
                  align: Optional[str] = None, tooltip: str = "", padx=None, pady=None,
                   fgcolor=None, bgcolor=None) -> Optional[wx.ToggleButton]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.ToggleButton(parent, label=text)
    w.SetValue(value)
    if tooltip:
        w.SetToolTip(tooltip)
    if on_toggle:
        w.Bind(wx.EVT_TOGGLEBUTTON, _wrap_cb(on_toggle))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def checkbox(name: str, owner: str = "", text: str = "",
             value: bool = False,
             on_change: Optional[Callable[[wx.CommandEvent], None]] = None,
             proportion: int = 0, expand: bool = False, border: int = 0,
             align: Optional[str] = None, tooltip: str = "", padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.CheckBox]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.CheckBox(parent, label=text)
    w.SetValue(value)
    if tooltip:
        w.SetToolTip(tooltip)
    if on_change:
        w.Bind(wx.EVT_CHECKBOX, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def radio_group(name: str, owner: str, choices: Sequence[str],
                default: int = 0, orientation: str = "vertical",
                on_change: Optional[Callable[[wx.CommandEvent], None]] = None,
                proportion: int = 0, expand: bool = False,
                border: int = 0, padx=None, pady=None,
                 fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """Radio button group stored under `name` (widgets via name+'.0', name+'.1', ...)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    dir_ = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    sz = wx.BoxSizer(dir_)
    p.SetSizer(sz)
    # Honor the caller's border/padx/pady for the inner buttons (previously a
    # hardcoded 3px on all sides ignored those arguments). wx sizer.Add takes a
    # single border value for all flagged sides, so unequal padx/pady is
    # approximated by the larger of the two on every side -- never less than
    # requested on either axis.
    hx = padx if padx is not None else border
    vy = pady if pady is not None else border
    pad = _scale(max(hx, vy)) if (hx or vy) else 0
    group = []
    for i, label in enumerate(choices):
        rb = wx.RadioButton(p, label=label, style=wx.RB_GROUP if i == 0 else 0)
        if i == default:
            rb.SetValue(True)
        sz.Add(rb, 0, wx.ALL if pad else 0, pad)
        group.append(rb)
        _engine.widgets[f"{name}.{i}"] = rb
        if on_change:
            rb.Bind(wx.EVT_RADIOBUTTON, _wrap_cb(on_change))
    _engine.widgets[name] = group
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def radio_value(name: str) -> Optional[int]:
    """Get the selected index of a radio_group, or None."""
    group = _engine.widgets.get(name)
    if not isinstance(group, list):
        return None
    for i, rb in enumerate(group):
        if rb.GetValue():
            return i
    return None


def radio_set(name: str, index: int) -> bool:
    group = _engine.widgets.get(name)
    if not isinstance(group, list) or not (0 <= index < len(group)):
        return False
    group[index].SetValue(True)
    return True


def hyperlink(name: str, owner: str, label: str = "", url: str = "",
              on_click: Optional[Callable] = None,
              proportion: int = 0, expand: bool = False,
              border: int = 0, align: Optional[str] = None,
              color: Optional[Any] = None, padx=None, pady=None,
               fgcolor=None, bgcolor=None) -> Optional[wx.adv.HyperlinkCtrl]:
    """A clickable hyperlink that opens `url` in the OS browser, or fires on_click."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    hl = wx.adv.HyperlinkCtrl(parent, label=label or url, url=url or "")
    if color is not None:
        try:
            hl.SetNormalColour(_wx_colour(color))
        except Exception:
            pass
    if on_click:
        hl.Bind(wx.adv.EVT_HYPERLINK, _wrap_cb(on_click))
    _engine.widgets[name] = hl
    _apply_colors(hl, fgcolor, bgcolor)
    return _add_widget(hl, owner, proportion, expand, border, align, padx=padx, pady=pady)


def label(name: str, owner: str = "", text_: str = "", **kw) -> Optional[wx.StaticText]:
    """Alias for `text` (kept for readability). Accepts both `text_=` and
    the natural `text=` spelling."""
    if "text" in kw:
        text_ = kw.pop("text")
    return text(name, owner=owner, text=text_, **kw)


def badge(name: str, owner: str, text: str = "", color: str = "#ffffff",
          bg: str = "#3b82f6", proportion: int = 0, expand: bool = False,
          border: int = 0, align: Optional[str] = None, padx=None, pady=None,
           fgcolor=None, bgcolor=None) -> Optional[wx.StaticText]:
    """A small pill/badge with solid background and centered text."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.StaticText(parent, label=f"  {text}  ", style=wx.ALIGN_CENTER)
    w.SetBackgroundColour(_wx_colour(bg))
    w.SetForegroundColour(_wx_colour(color))
    f = w.GetFont()
    f.SetWeight(wx.FONTWEIGHT_BOLD)
    f.SetPointSize(max(8, f.GetPointSize() - 1))
    w.SetFont(f)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border,
                       align or "center", fixed=True, padx=padx, pady=pady)


def separator(name: str, owner: str, orientation: str = "horizontal",
              proportion: int = 0, expand: bool = True,
              border: int = 0, padx=None, pady=None,
               fgcolor=None, bgcolor=None) -> Optional[wx.StaticLine]:
    """A beveled dividing line."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.LI_HORIZONTAL if orientation.lower() == "horizontal" else wx.LI_VERTICAL
    w = wx.StaticLine(parent, style=style)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


# ---- Toggle switch (modern) ------------------------------------------------

def toggle_switch(name: str, owner: str, value: bool = False,
                  on_change: Optional[Callable] = None,
                  proportion: int = 0, expand: bool = False,
                  border: int = 0, align: Optional[str] = None
                  , padx=None, pady=None,
                   fgcolor=None, bgcolor=None) -> Optional[wx.ToggleButton]:
    """A modern-styled on/off switch (uses a wide ToggleButton with colour cues)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.ToggleButton(parent, label="ON" if value else "OFF", size=(56, 24))
    w.SetValue(value)

    def _apply(v: bool) -> None:
        w.SetLabel("ON" if v else "OFF")
        w.SetBackgroundColour(_wx_colour("#22c55e" if v else "#9ca3af"))
        w.SetForegroundColour(wx.WHITE)

    def _on(evt):
        _apply(w.GetValue())
        if on_change:
            _safe_callback(on_change, evt)
        evt.Skip()
    w.Bind(wx.EVT_TOGGLEBUTTON, _on)
    _apply(value)
    _engine.widgets[name] = w
    _engine.widgets[name + ".__apply"] = _apply
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


# ---- Rating stars -----------------------------------------------------------

def rating(name: str, owner: str, max_value: int = 5, value: int = 0,
           on_change: Optional[Callable] = None,
           proportion: int = 0, expand: bool = False,
           border: int = 0, padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """A row of star buttons; value = number of filled stars."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sz = wx.BoxSizer(wx.HORIZONTAL)
    p.SetSizer(sz)
    stars = []

    def _refresh(v: int) -> None:
        for i, b in enumerate(stars):
            b.SetLabel("\u2605" if i < v else "\u2606")
            b.SetForegroundColour(_wx_colour("#f59e0b" if i < v else "#9ca3af"))

    def _make(i: int):
        def _on(evt):
            # PATCHED: read the current value from our own storage
            # (get_prop has no 'value' case for a rating panel, and the
            # original lambda closed over an undefined name `p`).
            cur = int(_engine.widgets.get(name + '.__val', 0))
            new = i + 1
            if new == cur:
                new = i  # click the active star to decrement
            _refresh(new)
            _engine.widgets[name + '.__val'] = new
            if on_change:
                on_change(_RatingEvent(_engine.widgets.get(name), new))
        return _on

    for i in range(max_value):
        b = wx.Button(p, label="\u2605" if i < value else "\u2606",
                      style=wx.BU_EXACTFIT)
        b.SetForegroundColour(_wx_colour("#f59e0b" if i < value else "#9ca3af"))
        b.Bind(wx.EVT_BUTTON, _make(i))
        sz.Add(b, 0, wx.ALL, 0)
        stars.append(b)
    _engine.widgets[name] = p
    _engine.widgets[name + ".__stars"] = stars
    _engine.widgets[name + ".__val"] = value
    _engine.widgets[name + ".__refresh"] = _refresh
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def rating_get(name: str) -> int:
    return int(_engine.widgets.get(name + ".__val", 0))


def rating_set(name: str, value: int) -> bool:
    refresh = _engine.widgets.get(name + ".__refresh")
    if refresh:
        refresh(int(value))
        _engine.widgets[name + ".__val"] = int(value)
        return True
    return False


# ---- Status light (LED) ----------------------------------------------------

def status_light(name: str, owner: str, on: bool = True,
                 on_color: str = "#22c55e", off_color: str = "#9ca3af",
                 label: str = "", shape: str = "circle",
                 proportion: int = 0, expand: bool = False,
                 border: int = 0, align: Optional[str] = None, padx=None, pady=None,
                  fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """A small coloured indicator dot with optional label."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sz = wx.BoxSizer(wx.HORIZONTAL)
    p.SetSizer(sz)
    col = on_color if on else off_color
    dot = wx.StaticBitmap(p, bitmap=_accent_bitmap(shape, col, (14, 14)))
    sz.Add(dot, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 6)
    if label:
        lbl = wx.StaticText(p, label=label)
        sz.Add(lbl, 0, wx.ALIGN_CENTER_VERTICAL)
    _engine.widgets[name] = dot
    _engine.widgets[name + ".__on"] = on
    _engine.widgets[name + ".__on_col"] = on_color
    _engine.widgets[name + ".__off_col"] = off_color
    _engine.widgets[name + ".__shape"] = shape
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, align, padx=padx, pady=pady)


def status_light_set(name: str, on: bool) -> bool:
    dot = _engine.widgets.get(name)
    if not isinstance(dot, wx.StaticBitmap):
        return False
    on_col = _engine.widgets.get(name + ".__on_col", "#22c55e")
    off_col = _engine.widgets.get(name + ".__off_col", "#9ca3af")
    shape = _engine.widgets.get(name + ".__shape", "circle")
    dot.SetBitmap(_accent_bitmap(shape, on_col if on else off_col, (14, 14)))
    _engine.widgets[name + ".__on"] = on
    return True


# ---- Stepper ---------------------------------------------------------------

def stepper(name: str, owner: str, steps: Sequence[str], current: int = 0,
            proportion: int = 0, expand: bool = True,
            border: int = 0, padx=None, pady=None,
             fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """A horizontal step indicator (1. Cart -- 2. Pay -- 3. Done)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sz = wx.BoxSizer(wx.HORIZONTAL)
    p.SetSizer(sz)
    dots = []
    for i, label in enumerate(steps):
        done = i < current
        active = i == current
        col = "#2563eb" if active else ("#22c55e" if done else "#d1d5db")
        num = wx.StaticText(p, label=f" {i + 1} ")
        num.SetBackgroundColour(_wx_colour(col))
        num.SetForegroundColour(wx.WHITE)
        f = num.GetFont(); f.SetWeight(wx.FONTWEIGHT_BOLD); num.SetFont(f)
        lbl = wx.StaticText(p, label=label)
        lbl.SetForegroundColour(_wx_colour("#111827" if active else "#6b7280"))
        sz.Add(num, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
        sz.Add(lbl, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 12)
        if i < len(steps) - 1:
            line = wx.StaticLine(p, style=wx.LI_HORIZONTAL, size=(20, -1))
            sz.Add(line, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 12)
        dots.append((num, lbl))
    _engine.widgets[name] = p
    _engine.widgets[name + ".__dots"] = dots
    _engine.widgets[name + ".__steps"] = list(steps)
    _engine.widgets[name + ".__cur"] = current
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def stepper_set(name: str, current: int) -> bool:
    dots = _engine.widgets.get(name + ".__dots")
    steps = _engine.widgets.get(name + ".__steps")
    if not dots or not steps:
        return False
    for i, (num, lbl) in enumerate(dots):
        done = i < current
        active = i == current
        col = "#2563eb" if active else ("#22c55e" if done else "#d1d5db")
        num.SetBackgroundColour(_wx_colour(col))
        lbl.SetForegroundColour(_wx_colour("#111827" if active else "#6b7280"))
    _engine.widgets[name + ".__cur"] = current
    return True


# ==============================================================================
# Text widgets
# ==============================================================================

def textedit(name: str, owner: str = "", multiline: bool = False,
             value: str = "", placeholder: str = "",
             password: bool = False, readonly: bool = False,
             rich: bool = False, wrap: bool = True,
             on_change: Optional[Callable[[wx.CommandEvent], None]] = None,
             on_enter: Optional[Callable[[wx.CommandEvent], None]] = None,
             proportion: int = -1, expand: Optional[bool] = None, border: int = 0,
             align: Optional[str] = None, font: Optional[Any] = None,
             max_length: Optional[int] = None,
             tab_width: Optional[int] = None, padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.TextCtrl]:
    """Single-line or multi-line text field.

    rich=True uses RichTextCtrl (supports coloured runs, find/replace, tabs).

    Placement default: a *multi-line* editor is expected to fill its container
    vertically, so when ``multiline`` (or ``rich``) is true and the caller did
    not pass explicit values, ``proportion`` defaults to 1 and ``expand`` to
    True. A single-line field keeps the old default (proportion 0, no expand),
    so it hugs its row. Pass ``proportion=0`` / ``expand=False`` explicitly to
    force the old fixed-size behaviour on a multi-line field.
    """
    is_multi = bool(multiline or rich)
    if proportion == -1:
        proportion = 1 if is_multi else 0
    if expand is None:
        expand = True if is_multi else False
    parent = _engine.views.get(owner)
    if not parent:
        return None
    if rich:
        style = wx.richtext.RE_MULTILINE if multiline else 0
        w = wx.richtext.RichTextCtrl(parent, value=value, style=style)
    else:
        style = 0
        if multiline:
            style |= wx.TE_MULTILINE | wx.TE_PROCESS_TAB
            if wrap:
                style |= wx.TE_BESTWRAP
            else:
                style |= wx.TE_DONTWRAP
        if password:
            style |= wx.TE_PASSWORD
        if readonly:
            style |= wx.TE_READONLY
        if on_enter and not multiline:
            style |= wx.TE_PROCESS_ENTER
        w = wx.TextCtrl(parent, value=value, style=style)
    # A multi-line wx.TextCtrl reports a best-size based on its text and grows
    # with content; without a minimum size it ends up tiny when empty. Give it
    # a sensible floor so it fills the tab/panel even before any text is typed.
    if is_multi:
        try:
            w.SetMinSize((_scale(120), _scale(80)))
        except Exception:
            pass
    if placeholder:
        try:
            w.SetHint(placeholder)
        except Exception:
            pass
    if max_length:
        try:
            w.SetMaxLength(int(max_length))
        except Exception:
            pass
    if font is not None:
        w.SetFont(_wx_font(font))
    if on_change:
        w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    if on_enter:
        w.Bind(wx.EVT_TEXT_ENTER, _wrap_cb(on_enter))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def searchbox(name: str, owner: str = "", value: str = "",
              placeholder: str = "Search...",
              on_search: Optional[Callable[[wx.CommandEvent], None]] = None,
              on_change: Optional[Callable[[wx.CommandEvent], None]] = None,
              on_cancel: Optional[Callable[[wx.CommandEvent], None]] = None,
              proportion: int = 0, expand: bool = True, border: int = 0,
              align: Optional[str] = None, padx=None, pady=None,
               fgcolor=None, bgcolor=None) -> Optional[wx.SearchCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.SearchCtrl(parent, value=value)
    w.ShowCancelButton(True)
    try:
        w.SetDescriptiveText(placeholder)
    except Exception:
        pass
    if on_search:
        w.Bind(wx.EVT_SEARCHCTRL_SEARCH_BTN, _wrap_cb(on_search))
        w.Bind(wx.EVT_TEXT_ENTER, _wrap_cb(on_search))
    if on_change:
        w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    if on_cancel:
        w.Bind(wx.EVT_SEARCHCTRL_CANCEL_BTN, _wrap_cb(on_cancel))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def spin(name: str, owner: str = "", min_val: int = 0, max_val: int = 100,
         value: int = 0, on_change=None, proportion: int = 0,
         border: int = 0, expand: bool = False, padx=None, pady=None,
          fgcolor=None, bgcolor=None) -> Optional[wx.SpinCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.SpinCtrl(parent, min=min_val, max=max_val, initial=value)
    if on_change:
        w.Bind(wx.EVT_SPINCTRL, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def spin_double(name: str, owner: str = "", min_val: float = 0.0,
                max_val: float = 100.0, value: float = 0.0,
                inc: float = 0.1, digits: int = 2,
                on_change=None, proportion: int = 0, border: int = 0,
                expand: bool = False, padx=None, pady=None,
                 fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Floating-point spinner."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.SpinCtrlDouble(parent, min=min_val, max=max_val,
                          initial=value, inc=inc)
    try:
        w.SetDigits(digits)
    except Exception:
        pass
    if on_change:
        w.Bind(wx.EVT_SPINCTRLDOUBLE, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, False, border, padx=padx, pady=pady)


def masked_input(name: str, owner: str, mask: str = "",
                 value: str = "", placeholder: str = "",
                 format: str = "",
                 on_change: Optional[Callable] = None,
                 proportion: int = 0, expand: bool = True,
                 border: int = 0, padx=None, pady=None,
                  fgcolor=None, bgcolor=None) -> Optional[wx.TextCtrl]:
    """Masked text input using wx.MaskedTextCtrl when available, else TextCtrl.

    mask uses wx masked-edit conventions (e.g. 'AAA-###' = 3 letters, dash, 3 digits).
    format is a strftime-style template used to validate/parse on read.
    """
    parent = _engine.views.get(owner)
    if not parent:
        return None
    before = set(parent.GetChildren())
    try:
        import wx.lib.masked as _masked
        w = _masked.Ctrl(parent, -1, value=value, mask=mask or "",
                         formatcodes=format or "")
        if placeholder:
            try:
                w.SetHint(placeholder)
            except Exception:
                pass
    except Exception:
        # masked.Ctrl builds its control inside `parent` before validating the
        # mask; on a bad mask it raises and leaves that half-built, empty
        # textbox behind (visibly an extra textbox on the line). Destroy it.
        for orphan in list(parent.GetChildren()):
            if orphan not in before:
                try:
                    orphan.Destroy()
                except Exception:
                    pass
        w = wx.TextCtrl(parent, value=value)
        if placeholder:
            try:
                w.SetHint(placeholder)
            except Exception:
                pass
    if on_change:
        w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _engine.widgets[name + ".__fmt"] = format
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


# ==============================================================================
# Selection widgets
# ==============================================================================

def choice(name: str, owner: str = "", choices: Optional[Sequence[str]] = None,
           on_select: Optional[Callable[[wx.CommandEvent], None]] = None,
           proportion: int = 0, expand: bool = False, border: int = 0,
           align: Optional[str] = None, selection: int = -1,
           tooltip: str = "", padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[wx.Choice]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.Choice(parent, choices=list(choices or []))
    if selection >= 0:
        w.SetSelection(selection)
    if tooltip:
        w.SetToolTip(tooltip)
    if on_select:
        w.Bind(wx.EVT_CHOICE, _wrap_cb(on_select))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def combobox(name: str, owner: str = "", choices: Optional[Sequence[str]] = None,
             value: str = "", readonly: bool = True,
             on_select: Optional[Callable[[wx.CommandEvent], None]] = None,
             on_change: Optional[Callable[[wx.CommandEvent], None]] = None,
             proportion: int = 0, expand: bool = True, border: int = 0,
             align: Optional[str] = None, autocomplete: bool = False
             , padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.ComboBox]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.CB_DROPDOWN
    if readonly:
        style |= wx.CB_READONLY
    w = wx.ComboBox(parent, value=value, choices=list(choices or []), style=style)
    if autocomplete and not readonly:
        try:
            w.AutoComplete(list(choices or []))
        except Exception:
            pass
    if on_select:
        w.Bind(wx.EVT_COMBOBOX, _wrap_cb(on_select))
    if on_change:
        w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def listbox(name: str, owner: str = "", items: Optional[Sequence[str]] = None,
            on_select: Optional[Callable[[wx.CommandEvent], None]] = None,
            on_dclick: Optional[Callable[[wx.CommandEvent], None]] = None,
            multiselect: bool = False,
            proportion: int = 1, expand: bool = True, border: int = 0
            , padx=None, pady=None,
             fgcolor=None, bgcolor=None) -> Optional[wx.ListBox]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.LB_SINGLE if not multiselect else wx.LB_EXTENDED
    w = wx.ListBox(parent, choices=list(items or []), style=style | wx.LB_NEEDED_SB)
    if on_select:
        w.Bind(wx.EVT_LISTBOX, _wrap_cb(on_select))
    if on_dclick:
        w.Bind(wx.EVT_LISTBOX_DCLICK, _wrap_cb(on_dclick))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def check_listbox(name: str, owner: str = "",
                  items: Optional[Sequence[str]] = None,
                  checked: Optional[Sequence[bool]] = None,
                  on_change: Optional[Callable] = None,
                  proportion: int = 1, expand: bool = True,
                  border: int = 0, padx=None, pady=None,
                   fgcolor=None, bgcolor=None) -> Optional[wx.CheckListBox]:
    """A list of checkable items."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.CheckListBox(parent, choices=list(items or []),
                        style=wx.LB_NEEDED_SB)
    if checked:
        for i, c in enumerate(checked):
            if i < len(items or []) and c:
                w.Check(i, True)
    if on_change:
        w.Bind(wx.EVT_CHECKLISTBOX, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def check_listbox_checked(name: str) -> List[int]:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.CheckListBox):
        return []
    return [i for i in range(w.GetCount()) if w.IsChecked(i)]


def check_listbox_set(name: str, indices: Sequence[int], checked: bool = True) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.CheckListBox):
        return False
    for i in indices:
        if 0 <= i < w.GetCount():
            w.Check(i, checked)
    return True


# ---- ListView (enhanced ListCtrl) -----------------------------------------

def listctrl(name: str, owner: str = "", columns: Optional[Sequence[str]] = None,
             proportion: int = 1, expand: bool = True, border: int = 0,
             align: Optional[str] = None, fixed: bool = False,
             on_select: Optional[Callable[[wx.ListEvent], None]] = None,
             on_dclick: Optional[Callable[[wx.ListEvent], None]] = None,
             on_column_click: Optional[Callable[[wx.ListEvent], None]] = None,
             multiselect: bool = False,
             sortable: bool = True,
             style: str = "report", padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.ListCtrl]:
    """Multi-column list (report mode) with optional column-click sorting."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    flags = wx.LC_REPORT | wx.BORDER_SUNKEN
    if not multiselect:
        flags |= wx.LC_SINGLE_SEL
    if style == "icon":
        flags = wx.LC_ICON | wx.BORDER_SUNKEN
    elif style == "list":
        flags = wx.LC_LIST | wx.BORDER_SUNKEN
    w = wx.ListCtrl(parent, style=flags)
    for i, c in enumerate(columns or []):
        w.InsertColumn(i, c, width=140)
    if on_select:
        w.Bind(wx.EVT_LIST_ITEM_SELECTED, _wrap_cb(on_select))
    if on_dclick:
        w.Bind(wx.EVT_LIST_ITEM_ACTIVATED, _wrap_cb(on_dclick))
    if on_column_click:
        w.Bind(wx.EVT_LIST_COL_CLICK, _wrap_cb(on_column_click))
    if sortable:
        _engine.widgets[name + ".__sortable"] = True
        _engine.widgets[name + ".__sortcol"] = -1
        _engine.widgets[name + ".__sortasc"] = True
        _engine.widgets[name + ".__rows"] = []

        def _sort(evt):
            col = evt.GetColumn()
            if col < 0:
                evt.Skip(); return
            cur = _engine.widgets.get(name + ".__sortcol", -1)
            asc = _engine.widgets.get(name + ".__sortasc", True)
            if col == cur:
                asc = not asc
            else:
                cur = col
                asc = True
            _engine.widgets[name + ".__sortcol"] = cur
            _engine.widgets[name + ".__sortasc"] = asc
            listctrl_sort(name, col, asc)
            evt.Skip()
        w.Bind(wx.EVT_LIST_COL_CLICK, _sort)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, fixed,
                       padx=padx, pady=pady)


def listctrl_add(name: str, row: Sequence[str]) -> int:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return -1
    idx = w.InsertItem(w.GetItemCount(), str(row[0]) if row else "")
    for c, val in enumerate(row[1:], start=1):
        w.SetItem(idx, c, str(val))
    _engine.widgets.setdefault(name + ".__rows", []).append(list(row))
    return idx


def listctrl_add_rows(name: str, rows: Sequence[Sequence[str]]) -> int:
    added = 0
    for r in rows:
        if listctrl_add(name, r) >= 0:
            added += 1
    return added


def listctrl_set(name: str, index: int, col: int, value: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ListCtrl) and 0 <= index < w.GetItemCount():
        w.SetItem(index, col, str(value))
        rows = _engine.widgets.get(name + ".__rows")
        if rows and index < len(rows) and col < len(rows[index]):
            rows[index][col] = str(value)
        return True
    return False


def listctrl_get(name: str, index: int, col: int = 0) -> Optional[str]:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ListCtrl) and 0 <= index < w.GetItemCount():
        return w.GetItem(index, col).GetText()
    return None


def listctrl_row(name: str, index: int) -> List[str]:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl) or not (0 <= index < w.GetItemCount()):
        return []
    return [w.GetItem(index, c).GetText() for c in range(w.GetColumnCount())]


def listctrl_clear(name: str) -> None:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ListCtrl):
        w.DeleteAllItems()
        _engine.widgets[name + ".__rows"] = []


def listctrl_count(name: str) -> int:
    w = _engine.widgets.get(name)
    return w.GetItemCount() if isinstance(w, wx.ListCtrl) else 0


def listctrl_remove(name: str, index: int) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ListCtrl) and 0 <= index < w.GetItemCount():
        w.DeleteItem(index)
        rows = _engine.widgets.get(name + ".__rows")
        if rows and index < len(rows):
            rows.pop(index)
        return True
    return False


def listctrl_remove_selected(name: str) -> int:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return 0
    removed = 0
    while True:
        idx = w.GetNextItem(-1, wx.LIST_NEXT_ALL, wx.LIST_STATE_SELECTED)
        if idx < 0:
            break
        w.DeleteItem(idx)
        removed += 1
    rows = _engine.widgets.get(name + ".__rows")
    if rows:
        _engine.widgets[name + ".__rows"] = []
        for i in range(w.GetItemCount()):
            _engine.widgets[name + ".__rows"].append(listctrl_row(name, i))
    return removed


def listctrl_selected(name: str) -> int:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return -1
    return w.GetNextItem(-1, wx.LIST_NEXT_ALL, wx.LIST_STATE_SELECTED)


def listctrl_selected_all(name: str) -> List[int]:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return []
    out, idx = [], -1
    while True:
        idx = w.GetNextItem(idx, wx.LIST_NEXT_ALL, wx.LIST_STATE_SELECTED)
        if idx < 0:
            break
        out.append(idx)
    return out


def listctrl_select(name: str, index: int, focus: bool = True) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ListCtrl) and 0 <= index < w.GetItemCount():
        w.Select(index, True)
        if focus:
            w.Focus(index)
        return True
    return False


def listctrl_sort(name: str, col: int, ascending: bool = True) -> bool:
    """Re-sort the stored rows by `col` and rebuild the listctrl."""
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return False
    rows = _engine.widgets.get(name + ".__rows") or []
    def _key(r):
        v = r[col] if col < len(r) else ""
        try:
            return (0, float(v))
        except (ValueError, TypeError):
            return (1, str(v).lower())
    rows.sort(key=_key, reverse=not ascending)
    # PATCHED: detach __rows before repopulating so listctrl_add's
    # own append doesn't transiently double the stored data.
    _engine.widgets[name + '.__rows'] = []
    w.DeleteAllItems()
    for r in rows:
        listctrl_add(name, r)
    _engine.widgets[name + '.__rows'] = rows
    return True


def listctrl_autosize(name: str, col: Optional[int] = None) -> None:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return
    if col is None:
        for c in range(w.GetColumnCount()):
            w.SetColumnWidth(c, wx.LIST_AUTOSIZE_USEHEADER)
    else:
        w.SetColumnWidth(col, wx.LIST_AUTOSIZE_USEHEADER)


def listctrl_to_csv(name: str, path: str) -> bool:
    import csv as _csv
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return False
    cols = [w.GetColumn(c).GetText() for c in range(w.GetColumnCount())]
    rows = []
    for i in range(w.GetItemCount()):
        rows.append([w.GetItem(i, c).GetText() for c in range(w.GetColumnCount())])
    try:
        with open(path, "w", newline="", encoding="utf-8") as f:
            wr = _csv.writer(f)
            wr.writerow(cols)
            wr.writerows(rows)
        return True
    except Exception:
        return False


# ---- Data table (high-level wrapper over listctrl) ------------------------

def data_table(name: str, owner: str, columns: Sequence[str],
               rows: Optional[Sequence[Sequence[str]]] = None,
               sortable: bool = True, multiselect: bool = False,
               proportion: int = 1, expand: bool = True, border: int = 0,
               align: Optional[str] = None, fixed: bool = False,
               on_select: Optional[Callable] = None,
               on_dclick: Optional[Callable] = None,
               padx=None, pady=None) -> Optional[wx.ListCtrl]:
    """A sortable, filterable data table built on listctrl."""
    lc = listctrl(name, owner, columns=columns, proportion=proportion,
                  expand=expand, border=border, align=align, fixed=fixed,
                  on_select=on_select, on_dclick=on_dclick, sortable=sortable,
                  multiselect=multiselect, padx=padx, pady=pady)
    if lc is None:
        return None
    _engine.widgets[name + ".__columns"] = list(columns)
    _engine.widgets[name + ".__all_rows"] = []
    if rows:
        for r in rows:
            listctrl_add(name, r)
        _engine.widgets[name + ".__all_rows"] = [list(r) for r in rows]
    listctrl_autosize(name)
    return lc


def data_table_filter(name: str, query: str = "",
                      col: Optional[int] = None) -> int:
    """Filter the table rows to those containing `query` (case-insensitive).
    If col is None, matches in any column. Returns the visible count."""
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return 0
    all_rows = _engine.widgets.get(name + ".__all_rows") or []
    q = (query or "").lower()
    # PATCHED: clear the visible-rows cache before repopulating.
    _engine.widgets[name + '.__rows'] = []
    w.DeleteAllItems()
    count = 0
    for r in all_rows:
        if not q:
            listctrl_add(name, r); count += 1; continue
        cells = [str(r[col])] if col is not None and col < len(r) \
            else [str(c) for c in r]
        if any(q in c.lower() for c in cells):
            listctrl_add(name, r); count += 1
    return count


def data_table_clear_filter(name: str) -> int:
    return data_table_filter(name, "")


def data_table_set(name: str, rows: Sequence[Sequence[str]]) -> int:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.ListCtrl):
        return 0
    w.DeleteAllItems()
    _engine.widgets[name + ".__all_rows"] = [list(r) for r in rows]
    for r in rows:
        listctrl_add(name, r)
    listctrl_autosize(name)
    return len(rows)


def data_table_export(name: str, path: str, fmt: str = "csv") -> bool:
    if fmt.lower() == "csv":
        return listctrl_to_csv(name, path)
    return False


# ---- TreeView (classic TreeCtrl) ------------------------------------------

def treebox(name: str, owner: str = "", on_select=None, on_activate=None,
            on_expand=None, on_right_click=None,
            proportion: int = 1, expand: bool = True,
            border: int = 0, hide_root: bool = True,
            root_label: str = "Root",
            editable: bool = False, padx=None, pady=None,
             fgcolor=None, bgcolor=None) -> Optional[wx.TreeCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.TR_DEFAULT_STYLE | (wx.TR_HIDE_ROOT if hide_root else 0)
    if editable:
        style |= wx.TR_EDIT_LABELS
    w = wx.TreeCtrl(parent, style=style)
    root = w.AddRoot(root_label)
    _engine.widgets[f"{name}.__root"] = root
    if on_select:
        w.Bind(wx.EVT_TREE_SEL_CHANGED, _wrap_cb(on_select))
    if on_activate:
        w.Bind(wx.EVT_TREE_ITEM_ACTIVATED, _wrap_cb(on_activate))
    if on_expand:
        w.Bind(wx.EVT_TREE_ITEM_EXPANDED, _wrap_cb(on_expand))
    if on_right_click:
        w.Bind(wx.EVT_TREE_ITEM_RIGHT_CLICK, _wrap_cb(on_right_click))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def tree_add(name: str, owner: str = "", item_name: str = "",
             text: str = "", data: Any = None,
             expanded: bool = False, image: Optional[int] = None) -> Any:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.TreeCtrl):
        return None
    if owner:
        parent_id = _engine.widgets.get(owner)
        if parent_id is None:
            return None
    else:
        parent_id = _engine.widgets.get(f"{name}.__root") or w.GetRootItem()
    new_id = w.AppendItem(parent_id, text)
    if data is not None:
        try:
            w.SetItemData(new_id, _TreeData(data))
        except Exception:
            try:
                w.SetItemData(new_id, data)
            except Exception:
                pass
    if image is not None:
        try:
            w.SetItemImage(new_id, image, wx.TreeItemIcon_Normal)
        except Exception:
            pass
    if item_name:
        _engine.widgets[item_name] = new_id
    if expanded:
        w.Expand(parent_id)
    return new_id


class _TreeData:
    """Stores an arbitrary Python object as tree-item data.

    NOTE: In wxPython Phoenix, ``TreeCtrl.SetItemData``/``GetItemData`` accept
    any Python object directly, so subclassing the sip-wrapped ``wx.TreeItemData``
    is unnecessary — and on some sip builds subclassing it raises
    ``TypeError: function() argument 'code' must be code, not str`` during class
    creation. Keep this a plain class to stay compatible with every build.
    """

    def __init__(self, data: Any) -> None:
        self._data = data

    def GetData(self) -> Any:  # noqa: N802 - wx naming
        return self._data


def tree_set_text(name: str, item_name: str, text: str) -> bool:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        w.SetItemText(item, text)
        return True
    return False


def tree_get_text(name: str, item_name: str) -> str:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        return w.GetItemText(item)
    return ""


def tree_get_data(name: str, item_name: str) -> Any:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        d = w.GetItemData(item)
        if hasattr(d, "GetData"):
            return d.GetData()
        return d
    return None


def tree_get_selected(name: str) -> Optional[Any]:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.TreeCtrl):
        sel = w.GetSelection()
        if sel and sel.IsOk():
            return sel
    return None


def tree_get_selected_text(name: str) -> str:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.TreeCtrl):
        return ""
    try:
        sel = w.GetSelection()
        if sel and sel.IsOk():
            return w.GetItemText(sel)
    except Exception:
        # The wrapped C++ TreeCtrl may have been deleted (e.g. after a
        # splitter/notebook teardown or theme rebuild) while the Python proxy
        # is still referenced in _engine.widgets. Return "" instead of letting
        # a RuntimeError propagate out of an event handler.
        return ""
    return ""


def tree_remove(name: str, item_name: str) -> bool:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        w.Delete(item)
        _engine.widgets.pop(item_name, None)
        return True
    return False


def tree_expand_all(name: str) -> None:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.TreeCtrl):
        w.ExpandAll()


def tree_collapse_all(name: str) -> None:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.TreeCtrl):
        w.CollapseAll()


def tree_expand(name: str, item_name: str) -> bool:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        w.Expand(item)
        return True
    return False


def tree_collapse(name: str, item_name: str) -> bool:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        w.Collapse(item)
        return True
    return False


def tree_select(name: str, item_name: str) -> bool:
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if isinstance(w, wx.TreeCtrl) and item is not None:
        w.SelectItem(item)
        return True
    return False


def tree_clear(name: str) -> None:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.TreeCtrl):
        w.DeleteAllItems()
        root = w.AddRoot("Root")
        _engine.widgets[f"{name}.__root"] = root


def tree_children(name: str, item_name: str = "") -> List[Any]:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.TreeCtrl):
        return []
    parent_id = (_engine.widgets.get(item_name) if item_name
                 else _engine.widgets.get(f"{name}.__root")) or w.GetRootItem()
    out, cookie = [], w.GetFirstChild(parent_id)
    while cookie and cookie[0].IsOk():
        out.append(cookie[0])
        cookie = w.GetNextChild(parent_id, cookie[1])
    return out


def tree_set_image_list(name: str, images: Sequence[str],
                        size: Tuple[int, int] = (16, 16)) -> bool:
    """Attach an image list (from file paths) to a tree for per-node icons."""
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.TreeCtrl):
        return False
    il = wx.ImageList(size[0], size[1])
    for p in images:
        bmp = _bmp_from_path(p, size)
        il.Add(bmp if bmp.IsOk() else _art_bitmap("file", size))
    w.SetImageList(il)
    _engine._image_lists[name] = il
    return True


# ---- TreeView with checkboxes (classic TreeCtrl + state images) -----------

_CHECK_OFF_BMP = None
_CHECK_ON_BMP = None


def _ensure_check_bitmaps() -> None:
    global _CHECK_OFF_BMP, _CHECK_ON_BMP
    if _CHECK_OFF_BMP is not None:
        return
    sz = (16, 16)
    def _draw(checked: bool) -> wx.Bitmap:
        bmp = wx.Bitmap(sz[0], sz[1])
        dc = wx.MemoryDC(bmp)
        dc.SetBackground(wx.Brush(wx.Colour(255, 255, 255, 0)))
        dc.Clear()
        dc.SetPen(wx.Pen(wx.Colour(80, 80, 80), 1))
        dc.SetBrush(wx.Brush(wx.WHITE))
        dc.DrawRectangle(2, 2, sz[0] - 4, sz[1] - 4)
        if checked:
            dc.SetPen(wx.Pen(wx.Colour(20, 120, 20), 2))
            dc.DrawLine(4, 8, 7, 11)
            dc.DrawLine(7, 11, 12, 5)
        dc.SelectObject(wx.NullBitmap)
        return bmp
    _CHECK_OFF_BMP = _draw(False)
    _CHECK_ON_BMP = _draw(True)


def treeview_checkable(name: str, owner: str,
                       on_check: Optional[Callable] = None,
                       proportion: int = 1, expand: bool = True,
                       border: int = 0, hide_root: bool = True
                       ) -> Optional[wx.TreeCtrl]:
    """A TreeCtrl whose nodes carry a checkbox state image (off/on).

    Use tree_add() to add nodes, then tree_set_checked(name, item, True/False).
    """
    _ensure_check_bitmaps()
    w = treebox(name, owner, proportion=proportion, expand=expand,
                border=border, hide_root=hide_root)
    if w is None:
        return None
    il = wx.ImageList(16, 16)
    il.Add(_CHECK_OFF_BMP)
    il.Add(_CHECK_ON_BMP)
    # PATCHED (v3): complete the implementation. TreeCtrl exposes
    # SetStateImageList + SetItemStateImage (AssignStateImage does NOT exist).
    w.SetStateImageList(il)
    try:
        w.SetItemStateImage(w.GetRootItem(), 0)
    except Exception:
        pass
    if on_check:
        def _on_check_state(evt):
            _safe_callback(on_check, evt.GetItem())
            evt.Skip()
        w.Bind(wx.EVT_TREE_STATE_IMAGE_CLICK, _on_check_state)
    _engine.widgets[name + '.__check_il'] = il
    _engine.widgets[name + '.__check_cb'] = on_check
    return w


def tree_set_checked(name: str, item_name: str, checked: bool) -> bool:
    """Toggle a node's checkbox state image (0 = off, 1 = on)."""
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if not isinstance(w, wx.TreeCtrl) or item is None:
        return False
    try:
        w.SetItemStateImage(item, 1 if checked else 0)
        return True
    except Exception:
        return False


def tree_get_checked(name: str, item_name: str) -> bool:
    """Read a node's checkbox state image (1 = on, 0 = off)."""
    w = _engine.widgets.get(name)
    item = _engine.widgets.get(item_name)
    if not isinstance(w, wx.TreeCtrl) or item is None:
        return False
    try:
        return int(w.GetItemStateImage(item)) == 1
    except Exception:
        return False


def tree_is_checked(name: str, item_name: str) -> bool:
    """Alias of tree_get_checked, kept for readability."""
    return tree_get_checked(name, item_name)


def tree_checked_items(name: str) -> List[Any]:
    """Return the list of checked TreeItemIds."""
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.TreeCtrl):
        return []
    out: List[Any] = []

    def walk(item):
        child, cookie = w.GetFirstChild(item)
        while child and child.IsOk():
            try:
                if int(w.GetItemStateImage(child)) == 1:
                    out.append(child)
            except Exception:
                pass
            walk(child)
            child, cookie = w.GetNextChild(item, cookie)
    root = w.GetRootItem()
    if root and root.IsOk():
        walk(root)
    return out


# ---- TreeListCtrl (tree + columns) via wx.dataview ------------------------

def treelist(name: str, owner: str, columns: Sequence[str],
             proportion: int = 1, expand: bool = True, border: int = 0,
             on_select: Optional[Callable] = None, padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[Any]:
    """A tree with multiple columns (file explorer style). Requires wx.dataview."""
    if not _HAS_DATAVIEW:
        return None
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = _dataview.TreeListCtrl(parent)
    for col in columns:
        w.AppendColumn(col)
    if on_select:
        w.Bind(_dataview.EVT_DATAVIEW_SELECTION_CHANGED, _wrap_cb(on_select))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def treelist_add(name: str, parent_item: str = "", item_name: str = "",
                 text: str = "", values: Sequence[str] = (),
                 expanded: bool = False) -> Any:
    w = _engine.widgets.get(name)
    if w is None:
        return None
    if parent_item:
        parent_id = _engine.widgets.get(parent_item)
        if parent_id is None and hasattr(parent_item, "IsOk"):
            parent_id = parent_item  # an item object was passed directly
    else:
        # No parent given: append under the tree's root item if it exists.
        parent_id = w.GetRootItem() if hasattr(w, "GetRootItem") else None
        if parent_id is None or not getattr(parent_id, "IsOk", lambda: False)():
            parent_id = None
    # AppendItem(None) on a TreeListCtrl appends at the root; the previous
    # code had an if/else whose two branches were identical, which made the
    # intent unclear. Collapse it to a single AppendItem call.
    item = w.AppendItem(parent_id, text)
    for i, v in enumerate(values, start=1):
        try:
            w.SetItemText(item, str(v), i)
        except Exception:
            pass
    if item_name:
        _engine.widgets[item_name] = item
    if expanded:
        try:
            w.Expand(item)
        except Exception:
            pass
    return item


def treelist_get_selected(name: str) -> Any:
    w = _engine.widgets.get(name)
    if w is None:
        return None
    try:
        return w.GetSelection()
    except Exception:
        return None


# ---- FolderView (directory tree) ------------------------------------------

def folderview(name: str, owner: str, path: str = "",
               filter: str = "All files (*.*)|*.*",
               on_select: Optional[Callable] = None,
               proportion: int = 1, expand: bool = True,
               border: int = 0, show_hidden: bool = False, padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[Any]:
    """A native directory / file browser tree (wx.GenericDirCtrl)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    # DIRCTRL_* style flags are not exposed consistently across wx/Phoenix
    # builds (some lack wx.DIRCTRL_DIR_FILTER at module level); resolve each
    # defensively so a missing flag degrades to the default style instead of
    # raising AttributeError.
    style = getattr(wx, "DIRCTRL_DIR_FILTER", 0)
    if show_hidden:
        style |= getattr(wx, "DIRCTRL_SHOW_HIDDEN", 0)
    start_dir = path
    if not start_dir:
        try:
            start_dir = wx.StandardPaths.Get().GetDocumentsDir()
        except Exception:
            start_dir = os.getcwd()
    # GenericDirCtrl lives under wx on most builds; some Phoenix builds expose
    # it under wx.adv. Fall back gracefully if neither is present.
    Ctrl = getattr(wx, "GenericDirCtrl", None)
    if Ctrl is None:
        Ctrl = getattr(getattr(wx, "adv", None), "GenericDirCtrl", None)
    if Ctrl is None:
        return None
    w = Ctrl(parent, dir=start_dir, filter=filter, style=style)
    if on_select:
        tree = w.GetTreeCtrl()
        if tree is not None:
            tree.Bind(wx.EVT_TREE_SEL_CHANGED, _wrap_cb(on_select))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def folderview_path(name: str) -> str:
    w = _engine.widgets.get(name)
    if w is None:
        return ""
    try:
        return w.GetPath()
    except Exception:
        return ""


def folderview_set_path(name: str, path: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        w.GoToDir(path)
        return True
    except Exception:
        return False


def folderview_reexpand(name: str) -> None:
    w = _engine.widgets.get(name)
    if w is not None:
        try:
            w.ReExpand()
        except Exception:
            pass


# ==============================================================================
# Date / time widgets
# ==============================================================================

def datepicker(name: str, owner: str = "", value: Optional[str] = None,
               on_change=None, proportion: int = 0, border: int = 0,
               style: str = "dropdown"
               , padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[wx.adv.DatePickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    flags = wx.adv.DP_SHOWCENTURY
    if style == "dropdown":
        flags |= wx.adv.DP_DROPDOWN
    elif style == "spin":
        flags |= wx.adv.DP_SPIN
    elif style == "plain":
        pass
    w = wx.adv.DatePickerCtrl(parent, style=flags)
    if value:
        w.SetValue(_parse_date(value))
    if on_change:
        w.Bind(wx.adv.EVT_DATE_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, False, border, padx=padx, pady=pady)


def datepicker_value(name: str, fmt: str = "%Y-%m-%d") -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.DatePickerCtrl):
        dt = w.GetValue()
        return dt.Format(fmt) if hasattr(dt, "Format") else str(dt)
    return ""


def datepicker_set(name: str, value: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.DatePickerCtrl):
        w.SetValue(_parse_date(value))
        return True
    return False


def timepicker(name: str, owner: str = "", value: Optional[str] = None,
               on_change=None, proportion: int = 0,
               border: int = 0, padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[wx.adv.TimePickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.adv.TimePickerCtrl(parent)
    if value:
        try:
            parts = re.split(r'[:\s]+', value)
            dt = wx.DateTime()
            dt.Set(int(parts[2]) if len(parts) > 2 else 0,
                   int(parts[1]) if len(parts) > 1 else 0,
                   int(parts[0]))
            w.SetValue(dt)
        except Exception:
            pass
    if on_change:
        w.Bind(wx.adv.EVT_TIME_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, False, border, padx=padx, pady=pady)


def timepicker_value(name: str, fmt: str = "%H:%M:%S") -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.TimePickerCtrl):
        dt = w.GetValue()
        return dt.FormatTime() if hasattr(dt, "FormatTime") else str(dt)
    return ""


def timepicker_set(name: str, value: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.TimePickerCtrl):
        try:
            parts = re.split(r'[:\s]+', value)
            dt = wx.DateTime()
            dt.Set(int(parts[2]) if len(parts) > 2 else 0,
                   int(parts[1]) if len(parts) > 1 else 0,
                   int(parts[0]))
            w.SetValue(dt)
            return True
        except Exception:
            return False
    return False


def calendar(name: str, owner: str = "",
             value: Optional[str] = None,
             on_change=None, on_sel=None, on_month_change=None,
             proportion: int = 0, expand: bool = False,
             border: int = 0, style: str = "default", padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.adv.CalendarCtrl]:
    """A full month calendar control."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    flags = wx.adv.CAL_SHOW_HOLIDAYS | wx.adv.CAL_MONDAY_FIRST
    if style == "sunday":
        flags = wx.adv.CAL_SHOW_HOLIDAYS | wx.adv.CAL_SUNDAY_FIRST
    if style == "sequential":
        flags |= wx.adv.CAL_SEQUENTIAL_MONTH_SELECTION
    w = wx.adv.CalendarCtrl(parent, style=flags)
    if value:
        w.SetDate(_parse_date(value))
    if on_change:
        w.Bind(wx.adv.EVT_CALENDAR, _wrap_cb(on_change))
    if on_sel:
        w.Bind(wx.adv.EVT_CALENDAR_SEL_CHANGED, _wrap_cb(on_sel))
    if on_month_change:
        w.Bind(wx.adv.EVT_CALENDAR_PAGE_CHANGED, _wrap_cb(on_month_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def calendar_value(name: str, fmt: str = "%Y-%m-%d") -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.CalendarCtrl):
        dt = w.GetDate()
        return dt.Format(fmt) if hasattr(dt, "Format") else str(dt)
    return ""


def calendar_mark(name: str, date: str, mark: str = "circle") -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.adv.CalendarCtrl):
        try:
            w.MarkDay(_parse_date(date).GetDay(), True)
            return True
        except Exception:
            return False
    return False


def datetime_picker(name: str, owner: str = "",
                    value: Optional[str] = None,
                    on_change: Optional[Callable] = None,
                    proportion: int = 0, expand: bool = True,
                    border: int = 0, padx=None, pady=None,
                     fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """A combined date + time picker in a horizontal panel."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sz = wx.BoxSizer(wx.HORIZONTAL)
    p.SetSizer(sz)
    date_val = ""
    time_val = ""
    if value:
        try:
            date_val, time_val = value.split(" ")[:2] if " " in value else (value, "00:00:00")
        except Exception:
            date_val = value
    dp = wx.adv.DatePickerCtrl(p, style=wx.adv.DP_DROPDOWN | wx.adv.DP_SHOWCENTURY)
    tp = wx.adv.TimePickerCtrl(p)
    if date_val:
        dp.SetValue(_parse_date(date_val))
    sz.Add(dp, 1, wx.EXPAND | wx.RIGHT, 4)
    sz.Add(tp, 0, wx.RIGHT, 4)
    if on_change:
        dp.Bind(wx.adv.EVT_DATE_CHANGED, _wrap_cb(on_change))
        tp.Bind(wx.adv.EVT_TIME_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = p
    _engine.widgets[name + ".__date"] = dp
    _engine.widgets[name + ".__time"] = tp
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def datetime_picker_value(name: str) -> str:
    dp = _engine.widgets.get(name + ".__date")
    tp = _engine.widgets.get(name + ".__time")
    d = dp.GetValue().Format("%Y-%m-%d") if isinstance(dp, wx.adv.DatePickerCtrl) else ""
    t = tp.GetValue().FormatTime() if isinstance(tp, wx.adv.TimePickerCtrl) else "00:00:00"
    return f"{d} {t}"


def date_range_picker(name: str, owner: str,
                      start: Optional[str] = None,
                      end: Optional[str] = None,
                      on_change: Optional[Callable] = None,
                      proportion: int = 0, expand: bool = True,
                      border: int = 0, padx=None, pady=None,
                       fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """Two date pickers labelled 'From' / 'To' in a horizontal panel."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    sz = wx.BoxSizer(wx.HORIZONTAL)
    p.SetSizer(sz)
    lbl_from = wx.StaticText(p, label="From:")
    dp1 = wx.adv.DatePickerCtrl(p, style=wx.adv.DP_DROPDOWN | wx.adv.DP_SHOWCENTURY)
    lbl_to = wx.StaticText(p, label="To:")
    dp2 = wx.adv.DatePickerCtrl(p, style=wx.adv.DP_DROPDOWN | wx.adv.DP_SHOWCENTURY)
    if start:
        dp1.SetValue(_parse_date(start))
    if end:
        dp2.SetValue(_parse_date(end))
    sz.Add(lbl_from, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
    sz.Add(dp1, 1, wx.RIGHT, 8)
    sz.Add(lbl_to, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
    sz.Add(dp2, 1)
    if on_change:
        dp1.Bind(wx.adv.EVT_DATE_CHANGED, _wrap_cb(on_change))
        dp2.Bind(wx.adv.EVT_DATE_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = p
    _engine.widgets[name + ".__start"] = dp1
    _engine.widgets[name + ".__end"] = dp2
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def date_range_value(name: str, fmt: str = "%Y-%m-%d") -> Tuple[str, str]:
    dp1 = _engine.widgets.get(name + ".__start")
    dp2 = _engine.widgets.get(name + ".__end")
    s = dp1.GetValue().Format(fmt) if isinstance(dp1, wx.adv.DatePickerCtrl) else ""
    e = dp2.GetValue().Format(fmt) if isinstance(dp2, wx.adv.DatePickerCtrl) else ""
    return (s, e)


# ==============================================================================
# Pickers
# ==============================================================================

def colorpicker(name: str, owner: str = "", value: Any = "#ffffff",
                on_change=None, proportion: int = 0, border: int = 0
                , padx=None, pady=None,
                 fgcolor=None, bgcolor=None) -> Optional[wx.ColourPickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.ColourPickerCtrl(parent, colour=_wx_colour(value))
    if on_change:
        w.Bind(wx.EVT_COLOURPICKER_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, False, border, padx=padx, pady=pady)


def colorpicker_value(name: str) -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.ColourPickerCtrl):
        c = w.GetColour()
        return c.GetAsString(wx.C2S_HTML_SYNTAX)
    return "#000000"


def fontpicker(name: str, owner: str = "", value: Optional[Any] = None,
               on_change=None, proportion: int = 0, border: int = 0
               , padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[wx.FontPickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    # `font` is the documented kwarg in Phoenix; guard for older builds.
    if value is not None:
        try:
            w = wx.FontPickerCtrl(parent, font=_wx_font(value))
        except Exception:
            w = wx.FontPickerCtrl(parent)
            try:
                w.SetSelectedFont(_wx_font(value))
            except Exception:
                pass
    else:
        w = wx.FontPickerCtrl(parent)
    if on_change:
        w.Bind(wx.EVT_FONTPICKER_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, False, border, padx=padx, pady=pady)


def fontpicker_value(name: str) -> Optional[wx.Font]:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.FontPickerCtrl):
        return w.GetSelectedFont()
    return None


def filepicker(name: str, owner: str = "", kind: str = "open",
               wildcard: str = "All files (*.*)|*.*",
               value: str = "",
               on_change=None, proportion: int = 0, expand: bool = True,
               border: int = 0, padx=None, pady=None,
                fgcolor=None, bgcolor=None) -> Optional[wx.FilePickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = {"open": wx.FLP_OPEN, "save": wx.FLP_SAVE,
             "any": wx.FLP_DEFAULT_STYLE}[kind.lower()] | wx.FLP_USE_TEXTCTRL
    w = wx.FilePickerCtrl(parent, path=value, wildcard=wildcard, style=style)
    if on_change:
        w.Bind(wx.EVT_FILEPICKER_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def filepicker_value(name: str) -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.FilePickerCtrl):
        return w.GetPath()
    return ""


def dirpicker(name: str, owner: str = "", value: str = "",
              on_change=None, proportion: int = 0, expand: bool = True,
              border: int = 0, padx=None, pady=None,
               fgcolor=None, bgcolor=None) -> Optional[wx.DirPickerCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.DirPickerCtrl(parent, path=value, style=wx.DIRP_USE_TEXTCTRL)
    if on_change:
        w.Bind(wx.EVT_DIRPICKER_CHANGED, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def dirpicker_value(name: str) -> str:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.DirPickerCtrl):
        return w.GetPath()
    return ""


# ==============================================================================
# Sliders / gauges / spinners (indicators)
# ==============================================================================

def slider(name: str, owner: str = "", min_val: int = 0, max_val: int = 100,
           value: int = 0, on_change=None, proportion: int = 0,
           expand: bool = True, border: int = 0, tick_freq: int = 0,
           orientation: str = "horizontal",
           show_labels: bool = True, padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[wx.Slider]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    o = wx.SL_HORIZONTAL if orientation.lower() == "horizontal" else wx.SL_VERTICAL
    style = o
    if show_labels:
        style |= wx.SL_LABELS
    if tick_freq:
        style |= wx.SL_AUTOTICKS
    w = wx.Slider(parent, value=value, minValue=min_val, maxValue=max_val, style=style)
    if tick_freq:
        try:
            w.SetTickFreq(tick_freq)
        except Exception:
            pass
    if on_change:
        w.Bind(wx.EVT_SLIDER, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def gauge(name: str, owner: str = "", max_val: int = 100, value: int = 0,
          proportion: int = 0, expand: bool = True, border: int = 0,
          orientation: str = "horizontal", padx=None, pady=None,
           fgcolor=None, bgcolor=None) -> Optional[wx.Gauge]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = (wx.GA_HORIZONTAL if orientation.lower() == "horizontal"
             else wx.GA_VERTICAL) | wx.GA_SMOOTH
    w = wx.Gauge(parent, range=max_val, style=style)
    w.SetValue(value)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def progress_update(name: str, value: int, message: str = "") -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.Gauge):
        w.SetValue(value)
        if message:
            _set_prop_safe(w, "tooltip", message)
        return True
    return False


def gauge_pulse(name: str) -> bool:
    """Indeterminate progress - pulse the gauge."""
    w = _engine.widgets.get(name)
    if isinstance(w, wx.Gauge):
        w.Pulse()
        return True
    return False


def activity_spinner(name: str, owner: str = "",
                     proportion: int = 0, expand: bool = False,
                     border: int = 0, align: Optional[str] = "center"
                     , padx=None, pady=None,
                      fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Native busy spinner (wx.ActivityIndicator) if available, else a pulsing gauge."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    if hasattr(wx, "ActivityIndicator"):
        try:
            w = wx.ActivityIndicator(parent)
            _engine.widgets[name] = w
            _apply_colors(w, fgcolor, bgcolor)
            return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)
        except Exception:
            pass
    # fallback: small pulsing gauge with a timer
    w = wx.Gauge(parent, range=100, style=wx.GA_HORIZONTAL | wx.GA_SMOOTH, size=(120, 12))
    _engine.widgets[name] = w
    val = {"v": 0}

    def _tick():
        val["v"] = (val["v"] + 5) % 100
        w.Pulse()
    t = wx.Timer(w)
    t.Bind(wx.EVT_TIMER, lambda e: _tick())
    t.Start(60)
    _engine.timers[name + ".__pulse"] = t
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def activity_start(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if hasattr(w, "Start"):
        w.Start()
        return True
    t = _engine.timers.get(name + ".__pulse")
    if t:
        t.Start(60)
        return True
    return False


def activity_stop(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if hasattr(w, "Stop"):
        w.Stop()
        return True
    t = _engine.timers.get(name + ".__pulse")
    if t:
        t.Stop()
        return True
    return False


# ---- GridCtrl --------------------------------------------------------------

def grid_ctrl(name: str, owner: str = "", rows: int = 10, cols: int = 5,
              proportion: int = 1, expand: bool = True, border: int = 0,
              align: Optional[str] = None, fixed: bool = False,
              on_cell_changed=None, on_select_cell=None, on_dclick=None,
              col_labels: Optional[Sequence[str]] = None,
              row_labels: Optional[Sequence[str]] = None,
              editable: bool = True,
              grid_lines: bool = True, padx=None, pady=None,
               fgcolor=None, bgcolor=None) -> Optional[wx.grid.Grid]:
    """Editable data grid. Companion helpers: grid_ctrl_* (set/get/row/col/
    count/selection/insert/append/delete/labels/readonly/csv/...)."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = wx.grid.Grid(parent)
    w.CreateGrid(max(0, rows), max(0, cols))
    w.EnableEditing(editable)
    w.EnableGridLines(grid_lines)
    if col_labels:
        for i, lbl in enumerate(col_labels):
            if i < cols:
                w.SetColLabelValue(i, str(lbl))
    if row_labels:
        for i, lbl in enumerate(row_labels):
            if i < rows:
                w.SetRowLabelValue(i, str(lbl))
    if on_cell_changed:
        w.Bind(wx.grid.EVT_GRID_CELL_CHANGED, _wrap_cb(on_cell_changed))
    if on_select_cell:
        w.Bind(wx.grid.EVT_GRID_SELECT_CELL, _wrap_cb(on_select_cell))
    if on_dclick:
        w.Bind(wx.grid.EVT_GRID_CELL_LEFT_DCLICK, _wrap_cb(on_dclick))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, fixed,
                       padx=padx, pady=pady)


def _grid_of(name: str) -> Optional[wx.grid.Grid]:
    w = _engine.widgets.get(name)
    return w if isinstance(w, wx.grid.Grid) else None


def _grid_in_bounds(w: wx.grid.Grid, row: int, col: int) -> bool:
    return 0 <= int(row) < w.GetNumberRows() and 0 <= int(col) < w.GetNumberCols()


def grid_ctrl_set(name: str, row: int, col: int, value: str) -> bool:
    w = _grid_of(name)
    if w is not None and _grid_in_bounds(w, row, col):
        w.SetCellValue(int(row), int(col), str(value))
        return True
    return False


def grid_ctrl_get(name: str, row: int, col: int) -> Optional[str]:
    w = _grid_of(name)
    if w is not None and _grid_in_bounds(w, row, col):
        return w.GetCellValue(int(row), int(col))
    return None


def grid_ctrl_clear(name: str) -> None:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.grid.Grid):
        w.ClearGrid()


def grid_ctrl_append_rows(name: str, n: int = 1) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.grid.Grid):
        w.AppendRows(n)
        return True
    return False


def grid_ctrl_delete_rows(name: str, pos: int, n: int = 1) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.grid.Grid):
        w.DeleteRows(pos, n)
        return True
    return False


def grid_ctrl_to_csv(name: str, path: str) -> bool:
    import csv as _csv
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.grid.Grid):
        return False
    try:
        with open(path, "w", newline="", encoding="utf-8") as f:
            wr = _csv.writer(f)
            for r in range(w.GetNumberRows()):
                wr.writerow([w.GetCellValue(r, c) for c in range(w.GetNumberCols())])
        return True
    except Exception:
        return False


def grid_ctrl_set_data(name: str, data: Sequence[Sequence[str]]) -> int:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.grid.Grid):
        return 0
    need_rows = len(data)
    need_cols = max((len(r) for r in data), default=0)
    cur_rows = w.GetNumberRows()
    cur_cols = w.GetNumberCols()
    if need_rows > cur_rows:
        w.AppendRows(need_rows - cur_rows)
    elif need_rows < cur_rows:
        w.DeleteRows(need_rows, cur_rows - need_rows)
    if need_cols > cur_cols:
        w.AppendCols(need_cols - cur_cols)
    elif need_cols < cur_cols:
        w.DeleteCols(need_cols, cur_cols - need_cols)
    w.ClearGrid()
    for r, row in enumerate(data):
        for c, val in enumerate(row):
            w.SetCellValue(r, c, str(val))
    return need_rows


def grid_ctrl_count(name: str) -> Tuple[int, int]:
    """Return (rows, cols) of the grid, or (0, 0)."""
    w = _grid_of(name)
    return (w.GetNumberRows(), w.GetNumberCols()) if w else (0, 0)


def grid_ctrl_row(name: str, row: int) -> List[str]:
    """Return one row's cell values (empty list if out of range)."""
    w = _grid_of(name)
    if w is None or not _grid_in_bounds(w, row, 0):
        return []
    return [w.GetCellValue(int(row), c) for c in range(w.GetNumberCols())]


def grid_ctrl_col(name: str, col: int) -> List[str]:
    """Return one column's cell values (empty list if out of range)."""
    w = _grid_of(name)
    if w is None or not _grid_in_bounds(w, 0, col):
        return []
    return [w.GetCellValue(r, int(col)) for r in range(w.GetNumberRows())]


def grid_ctrl_get_data(name: str) -> List[List[str]]:
    """Return the whole grid as a list of rows (mirror of grid_ctrl_set_data)."""
    w = _grid_of(name)
    if w is None:
        return []
    return [[w.GetCellValue(r, c) for c in range(w.GetNumberCols())]
            for r in range(w.GetNumberRows())]


def grid_ctrl_select(name: str, row: int, col: int, select_cell: bool = True) -> bool:
    """Move the grid cursor to (row, col); optionally select the cell."""
    w = _grid_of(name)
    if w is None or not _grid_in_bounds(w, row, col):
        return False
    w.SetGridCursor(int(row), int(col))
    if select_cell:
        w.SelectBlock(int(row), int(col), int(row), int(col))
    return True


def grid_ctrl_selected(name: str) -> Optional[Tuple[int, int]]:
    """Return (row, col) of the current cell, or None."""
    w = _grid_of(name)
    if w is None:
        return None
    try:
        return (w.GetGridCursorRow(), w.GetGridCursorCol())
    except Exception:
        return None


def grid_ctrl_selection(name: str) -> Optional[Tuple[int, int, int, int]]:
    """Return the selected block as (top, left, bottom, right), or None."""
    w = _grid_of(name)
    if w is None:
        return None
    try:
        tl = w.GetSelectionBlockTopLeft()
        br = w.GetSelectionBlockBottomRight()
        if tl and br:
            return (tl[0][0], tl[0][1], br[0][0], br[0][1])
        r, c = w.GetGridCursorRow(), w.GetGridCursorCol()
        is_sel = getattr(w, "IsSelected", None)
        if is_sel is not None and is_sel(r, c):
            return (r, c, r, c)
    except Exception:
        pass
    return None


def grid_ctrl_insert_rows(name: str, pos: int, n: int = 1) -> bool:
    w = _grid_of(name)
    if w is None:
        return False
    return bool(w.InsertRows(int(pos), int(n)))


def grid_ctrl_append_cols(name: str, n: int = 1) -> bool:
    w = _grid_of(name)
    if w is None:
        return False
    return bool(w.AppendCols(int(n)))


def grid_ctrl_delete_cols(name: str, pos: int, n: int = 1) -> bool:
    w = _grid_of(name)
    if w is None:
        return False
    return bool(w.DeleteCols(int(pos), int(n)))


def grid_ctrl_set_col_label(name: str, col: int, label: str) -> bool:
    w = _grid_of(name)
    if w is None or not (0 <= int(col) < w.GetNumberCols()):
        return False
    w.SetColLabelValue(int(col), str(label))
    return True


def grid_ctrl_set_row_label(name: str, row: int, label: str) -> bool:
    w = _grid_of(name)
    if w is None or not (0 <= int(row) < w.GetNumberRows()):
        return False
    w.SetRowLabelValue(int(row), str(label))
    return True


def grid_ctrl_get_col_label(name: str, col: int) -> Optional[str]:
    w = _grid_of(name)
    if w is None or not (0 <= int(col) < w.GetNumberCols()):
        return None
    return w.GetColLabelValue(int(col))


def grid_ctrl_get_row_label(name: str, row: int) -> Optional[str]:
    w = _grid_of(name)
    if w is None or not (0 <= int(row) < w.GetNumberRows()):
        return None
    return w.GetRowLabelValue(int(row))


def grid_ctrl_set_col_width(name: str, col: int, width: int) -> bool:
    w = _grid_of(name)
    if w is None or not (0 <= int(col) < w.GetNumberCols()):
        return False
    w.SetColSize(int(col), _scale(int(width)))
    return True


def grid_ctrl_autosize(name: str, col: Optional[int] = None) -> None:
    """AutoSize one column (or label-driven autosize of all columns/rows)."""
    w = _grid_of(name)
    if w is None:
        return
    try:
        if col is None:
            w.AutoSize()
        else:
            w.AutoSizeColumn(int(col))
    except Exception:
        pass


def grid_ctrl_cell_readonly(name: str, row: int, col: int,
                            readonly: bool = True) -> bool:
    w = _grid_of(name)
    if w is None or not _grid_in_bounds(w, row, col):
        return False
    w.SetReadOnly(int(row), int(col), bool(readonly))
    return True


def grid_ctrl_from_csv(name: str, path: str, has_header: bool = False) -> int:
    """Replace the grid contents with a CSV file; returns rows loaded."""
    import csv as _csv
    w = _grid_of(name)
    if w is None:
        return 0
    try:
        with open(path, "r", newline="", encoding="utf-8-sig") as f:
            data = [list(row) for row in _csv.reader(f)]
    except Exception:
        return 0
    header = None
    if has_header and data:
        header, data = data[0], data[1:]
    loaded = grid_ctrl_set_data(name, data)
    if header:
        for i, lbl in enumerate(header):
            if i < w.GetNumberCols():
                w.SetColLabelValue(i, str(lbl))
    return loaded


# ---- Spreadsheet (formula grid) ---------------------------------------------

def _col_letters(i: int) -> str:
    """0 -> 'A', 25 -> 'Z', 26 -> 'AA', ..."""
    s = ""
    i += 1
    while i > 0:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


def _letters_col(s: str) -> int:
    """'A' -> 0, 'Z' -> 25, 'AA' -> 26, ..."""
    n = 0
    for ch in s.upper():
        n = n * 26 + (ord(ch) - 64)
    return n - 1


def _parse_ref(ref) -> Tuple[int, int]:
    """'B3' -> (2, 1) (zero-based row, col); (row, col) passes through."""
    if isinstance(ref, (tuple, list)):
        return int(ref[0]), int(ref[1])
    m = re.fullmatch(r"([A-Za-z]+)([0-9]+)", str(ref).strip())
    if not m:
        raise ValueError(f"bad cell ref: {ref!r}")
    return int(m.group(2)) - 1, _letters_col(m.group(1))


def _sheet_raw_of(name: str) -> Dict[Tuple[int, int], str]:
    return _engine.widgets.setdefault(name + ".__raw", {})


def _sheet_display(name: str, ref) -> str:
    r, c = _parse_ref(ref)
    raw = _sheet_raw_of(name).get((r, c), "")
    if isinstance(raw, str) and raw.startswith("="):
        return _sheet_eval_formula(name, raw[1:])
    return str(raw)


def _sheet_num(name: str, ref) -> float:
    try:
        return float(str(_sheet_display(name, ref)).replace(",", ""))
    except (ValueError, TypeError):
        return 0.0


def _sheet_agg(fn: str, vals: List[float]) -> float:
    fn = fn.upper()
    if fn == "SUM":
        return sum(vals)
    if fn in ("AVG", "AVERAGE"):
        return (sum(vals) / len(vals)) if vals else 0.0
    if fn == "MIN":
        return min(vals) if vals else 0.0
    if fn == "MAX":
        return max(vals) if vals else 0.0
    return 0.0


_SHEET_FUNC_RE = re.compile(
    r"(SUM|AVG|AVERAGE|MIN|MAX|COUNT)\s*\(\s*([A-Za-z]+[0-9]+)"
    r"\s*:\s*([A-Za-z]+[0-9]+)\s*\)", re.IGNORECASE)


def _sheet_eval_formula(name: str, expr: str) -> str:
    depth_key = name + ".__depth"
    depth = _engine.widgets.get(depth_key, 0)
    if depth > 20:
        return "#CYC"
    _engine.widgets[depth_key] = depth + 1
    try:
        e = str(expr)

        def range_cells(a: str, b: str):
            r1, c1 = _parse_ref(a)
            r2, c2 = _parse_ref(b)
            return [(r, c) for r in range(min(r1, r2), max(r1, r2) + 1)
                           for c in range(min(c1, c2), max(c1, c2) + 1)]

        prev = None
        while prev != e:
            prev = e

            def repl_func(m):
                rcs = range_cells(m.group(2), m.group(3))
                if m.group(1).upper() == "COUNT":
                    n = sum(1 for rc in rcs
                            if str(_sheet_display(name, rc)).strip() != "")
                    return repr(float(n))
                return repr(_sheet_agg(m.group(1),
                                       [_sheet_num(name, rc) for rc in rcs]))

            e = _SHEET_FUNC_RE.sub(repl_func, e)

        e = re.sub(r"([A-Za-z]+[0-9]+)",
                   lambda m: repr(_sheet_num(name, m.group(1))), e)
        if not re.fullmatch(r"[-+*/().,0-9eE\s]*", e):
            return "#ERR"
        try:
            val = eval(e, {"__builtins__": {}}, {})
        except ZeroDivisionError:
            return "#DIV/0"
        except Exception:
            return "#ERR"
        if isinstance(val, float) and val.is_integer():
            val = int(val)
        return str(val)
    finally:
        _engine.widgets[depth_key] = depth


def _sheet_refresh(name: str) -> None:
    w = _grid_of(name)
    if w is None:
        return
    guard = _engine.widgets.setdefault(name + ".__guard", {"editing": False})
    guard["editing"] = True
    try:
        raw = _sheet_raw_of(name)
        for (r, c) in list(raw.keys()):
            if 0 <= r < w.GetNumberRows() and 0 <= c < w.GetNumberCols():
                w.SetCellValue(r, c, _sheet_display(name, (r, c)))
    finally:
        guard["editing"] = False


def spreadsheet(name: str, owner: str = "", rows: int = 12, cols: int = 8,
                on_cell_changed=None, on_select_cell=None,
                editable: bool = True, grid_lines: bool = True,
                proportion: int = 1, expand: bool = True, border: int = 0,
                align: Optional[str] = None, fixed: bool = False,
                padx=None, pady=None) -> Optional[wx.grid.Grid]:
    """Excel-style spreadsheet on a wx.grid.Grid.

    Column labels A, B, C, ...; rows 1, 2, 3, ... Cells holding a string that
    starts with '=' are formulas: cell refs (A1), ranges and SUM/AVG/AVERAGE/
    MIN/MAX/COUNT(range), and +-*/() arithmetic (=SUM(A1:A5)*2+B1). Edited and
    programmatic cells recompute all dependent formulas.

    Address cells A1-style via sheet_set/sheet_get/sheet_raw; every grid_ctrl_*
    helper and grid event name also works on it.
    """
    w = grid_ctrl(name, owner, rows=rows, cols=cols, proportion=proportion,
                  expand=expand, border=border, align=align, fixed=fixed,
                  col_labels=[_col_letters(i) for i in range(cols)],
                  editable=editable, grid_lines=grid_lines,
                  padx=padx, pady=pady)
    if w is None:
        return None
    for i in range(w.GetNumberRows()):
        w.SetRowLabelValue(i, str(i + 1))
    _engine.widgets[name + ".__raw"] = {}
    _engine.widgets[name + ".__guard"] = {"editing": False}

    def _on_edit(evt):
        guard = _engine.widgets.get(name + ".__guard") or {}
        if guard.get("editing"):
            evt.Skip()
            return
        r, c = evt.GetRow(), evt.GetCol()
        _sheet_raw_of(name)[(r, c)] = w.GetCellValue(r, c)
        _sheet_refresh(name)
        user_cb = _engine.widgets.get(name + ".__user_changed")
        if user_cb:
            _safe_callback(user_cb, evt)
        evt.Skip()

    def _on_sel(evt):
        if on_select_cell:
            _safe_callback(on_select_cell, evt)
        evt.Skip()

    w.Bind(wx.grid.EVT_GRID_CELL_CHANGED, _on_edit)
    w.Bind(wx.grid.EVT_GRID_SELECT_CELL, _on_sel)
    if on_cell_changed:
        _engine.widgets[name + ".__user_changed"] = on_cell_changed
    return w


def sheet_set(name: str, ref, value) -> bool:
    """Put a literal or '=formula' into a cell, e.g. sheet_set(s, 'B2', '=SUM(A1:A5)'."""
    w = _grid_of(name)
    if w is None:
        return False
    try:
        r, c = _parse_ref(ref)
    except ValueError:
        return False
    rows, cols = w.GetNumberRows(), w.GetNumberCols()
    if not (0 <= r < rows and 0 <= c < cols):
        return False
    _sheet_raw_of(name)[(r, c)] = str(value)
    _sheet_refresh(name)
    return True


def sheet_get(name: str, ref) -> Optional[str]:
    """Evaluated (displayed) value of a cell."""
    w = _grid_of(name)
    if w is None:
        return None
    try:
        r, c = _parse_ref(ref)
    except ValueError:
        return None
    if not (0 <= r < w.GetNumberRows() and 0 <= c < w.GetNumberCols()):
        return None
    return _sheet_display(name, (r, c))


def sheet_raw(name: str, ref) -> Optional[str]:
    """Raw cell content (the formula text for formula cells)."""
    try:
        r, c = _parse_ref(ref)
    except ValueError:
        return None
    return _sheet_raw_of(name).get((r, c))


def sheet_clear(name: str) -> bool:
    raw = _sheet_raw_of(name)
    raw.clear()
    grid_ctrl_clear(name)
    return True


def sheet_to_csv(name: str, path: str) -> bool:
    """Export evaluated cell values (formulas already resolved in the grid)."""
    return grid_ctrl_to_csv(name, path)


# ==============================================================================
# Rich text
# ==============================================================================

def richtext(name: str, owner: str = "", value: str = "",
             proportion: int = 1, expand: bool = True, border: int = 0,
             readonly: bool = False, on_change: Optional[Callable] = None
             , padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.richtext.RichTextCtrl]:
    parent = _engine.views.get(owner)
    if not parent:
        return None
    style = wx.richtext.RE_MULTILINE
    if readonly:
        style |= wx.richtext.RE_READONLY
    w = wx.richtext.RichTextCtrl(parent, value=value, style=style)
    if on_change:
        w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def richtext_append(name: str, text: str, bold: bool = False,
                    color: Any = None, size: Optional[int] = None,
                    italic: bool = False) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.richtext.RichTextCtrl):
        return False
    if bold:
        w.BeginBold()
    if italic:
        w.BeginItalic()
    if color is not None:
        w.BeginTextColour(_wx_colour(color))
    if size is not None:
        try:
            w.BeginFontSize(size)
        except Exception:
            pass
    w.WriteText(text + "\n")
    if size is not None:
        try:
            w.EndFontSize()
        except Exception:
            pass
    if color is not None:
        w.EndTextColour()
    if italic:
        w.EndItalic()
    if bold:
        w.EndBold()
    return True


def richtext_write(name: str, text: str, bold: bool = False,
                   color: Any = None) -> bool:
    return richtext_append(name, text, bold=bold, color=color)


def richtext_clear(name: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.richtext.RichTextCtrl):
        w.Clear()
        return True
    return False


def richtext_load_file(name: str, path: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.richtext.RichTextCtrl):
        try:
            return w.LoadFile(path)
        except Exception:
            return False
    return False


def richtext_save_file(name: str, path: str) -> bool:
    w = _engine.widgets.get(name)
    if isinstance(w, wx.richtext.RichTextCtrl):
        try:
            return w.SaveFile(path)
        except Exception:
            return False
    return False


# ==============================================================================
# Code editor (Scintilla) -- missing feature ported from pybasic_gui
# ==============================================================================
# Falls back to a plain wx.TextCtrl (multiline) when wx.stc is unavailable, so
# scripts that only need get/set text still work on a minimal wx build.

def editor(name: str, owner: str = "", value: str = "",
           proportion: int = 1, expand: bool = True, border: int = 0,
           readonly: bool = False, language: str = "python",
           theme: str = "dark", face: str = "Consolas", size: int = 12,
           line_numbers: bool = True, on_change=None,
           indent: int = 4, fold: bool = True,
           padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Create a Scintilla code editor (wx.stc.StyledTextCtrl) or fall back to a
    multiline wx.TextCtrl when Scintilla is not built into this wx.

    Efficient syntax highlighting: a lexer + per-style colour palette tuned
    per ``language`` (python, basic, c/cpp, javascript, html, xml, css, sql,
    json, pylua, text/plain for no highlighting), a fold margin, current-line highlight, bracket matching, line-number
    margin auto-sized to the document, and ``indent``-space tabbing.
    """
    parent = _engine.views.get(owner)
    if not parent:
        return None
    lang = (language or "python").lower()
    if _HAS_STC:
        w = _stc.StyledTextCtrl(parent, style=wx.BORDER_NONE)
        try:
            w.SetReadOnly(readonly)
        except Exception:
            pass
        # -- lexer (more languages + aliases) ------------------------------
        lex_map = {
            "python": _stc.STC_LEX_PYTHON, "py": _stc.STC_LEX_PYTHON,
            "basic": _stc.STC_LEX_PYTHON,  # no BASIC lexer in stc; use python-ish
            "pylua": _stc.STC_LEX_PYTHON,
            "text": _stc.STC_LEX_NULL, "plain": _stc.STC_LEX_NULL,
            "none": _stc.STC_LEX_NULL,
            "bas": _stc.STC_LEX_PYTHON,
            "c": _stc.STC_LEX_CPP, "cpp": _stc.STC_LEX_CPP, "h": _stc.STC_LEX_CPP,
            "javascript": _stc.STC_LEX_CPP, "js": _stc.STC_LEX_CPP,
            "html": _stc.STC_LEX_HTML, "htm": _stc.STC_LEX_HTML,
            "xml": _stc.STC_LEX_XML,
            "css": _stc.STC_LEX_CSS,
            "sql": _stc.STC_LEX_SQL,
            "json": _stc.STC_LEX_JSON,
        }
        try:
            w.SetLexer(lex_map.get(lang, _stc.STC_LEX_PYTHON))
        except Exception:
            pass
        # -- keywords per language (Scintilla keyword set slots 0..4) ------
        try:
            if lang == "pylua":
                w.SetKeyWords(0, _EDITOR_KW.get("basic", "") + " TRUE FALSE NULL "
                              + _pylua_api_words())
            elif lang in ("text", "plain", "none"):
                w.SetKeyWords(0, "")
            else:
                w.SetKeyWords(0, _EDITOR_KW.get(lang, _EDITOR_KW["python"]))
        except Exception:
            pass
        # -- font for the default style (others inherit it via StyleClearAll) -
        try:
            fnt = wx.Font(_scale(size), wx.FONTFAMILY_MODERN,
                          wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL,
                          faceName=face)
            w.StyleSetFont(_stc.STC_STYLE_DEFAULT, fnt)
        except Exception:
            pass
        # -- palette: theme-aware colours per syntax style ------------------
        if theme == "dark":
            bg, fg = "#1e1e1e", "#d4d4d4"
            pal = {"keyword": "#569cd6", "comment": "#6a9955",
                   "string": "#ce9178", "number": "#b5cea8",
                   "operator": "#d4d4d4", "identifier": "#d4d4d4",
                   "preproc": "#c586c0", "line_hl": "#2a2d2e"}
        else:
            bg, fg = "#ffffff", "#000000"
            pal = {"keyword": "#0000ff", "comment": "#008000",
                   "string": "#a31515", "number": "#098658",
                   "operator": "#000000", "identifier": "#000000",
                   "preproc": "#7a3e9d", "line_hl": "#e8eef7"}
        # explicit fgcolor/bgcolour override the theme colours
        if bgcolor is not None:
            bg = _wx_colour(bgcolor).GetAsString(wx.C2S_HTML_SYNTAX)
        if fgcolor is not None:
            fg = _wx_colour(fgcolor).GetAsString(wx.C2S_HTML_SYNTAX)
        try:
            w.StyleSetBackground(_stc.STC_STYLE_DEFAULT, _wx_colour(bg))
            w.StyleSetForeground(_stc.STC_STYLE_DEFAULT, _wx_colour(fg))
            w.SetCaretForeground(_wx_colour(fg))
            w.SetCaretLineBack(_wx_colour(pal["line_hl"]))
            w.SetCaretLineVisible(True)
            w.StyleClearAll()  # propagate default font/bg to all styles
        except Exception:
            pass
        # -- colour the per-language syntax styles --------------------------
        # map (style_id) -> palette key, chosen per language family.
        def _col(style_id, key):
            try:
                w.StyleSetForeground(style_id, _wx_colour(pal[key]))
            except Exception:
                pass
        if lang in ("python", "py", "basic", "bas", "pylua"):
            _col(getattr(_stc, "STC_P_WORD", 5), "keyword")
            _col(getattr(_stc, "STC_P_COMMENTLINE", 1), "comment")
            _col(getattr(_stc, "STC_P_COMMENTBLOCK", 2), "comment")
            _col(getattr(_stc, "STC_P_STRING", 3), "string")
            _col(getattr(_stc, "STC_P_CHARACTER", 4), "string")
            _col(getattr(_stc, "STC_P_TRIPLE", 6), "string")
            _col(getattr(_stc, "STC_P_TRIPLEDOUBLE", 7), "string")
            _col(getattr(_stc, "STC_P_NUMBER", 8), "number")
            _col(getattr(_stc, "STC_P_OPERATOR", 10), "operator")
            _col(getattr(_stc, "STC_P_DEFNAME", 11), "keyword")
            _col(getattr(_stc, "STC_P_CLASSNAME", 12), "keyword")
        elif lang in ("c", "cpp", "h", "javascript", "js"):
            _col(_stc.STC_C_WORD, "keyword")
            _col(_stc.STC_C_COMMENT, "comment")
            _col(getattr(_stc, "STC_C_COMMENTLINE", 2), "comment")
            _col(getattr(_stc, "STC_C_COMMENTDOC", 3), "comment")
            _col(getattr(_stc, "STC_C_STRING", 6), "string")
            _col(getattr(_stc, "STC_C_CHARACTER", 7), "string")
            _col(getattr(_stc, "STC_C_NUMBER", 4), "number")
            _col(getattr(_stc, "STC_C_OPERATOR", 10), "operator")
            _col(getattr(_stc, "STC_C_PREPROCESSOR", 9), "preproc")
        elif lang in ("html", "htm", "xml"):
            _col(getattr(_stc, "STC_H_TAG", 1), "keyword")
            _col(getattr(_stc, "STC_H_COMMENT", 9), "comment")
            _col(getattr(_stc, "STC_H_DOUBLESTRING", 6), "string")
            _col(getattr(_stc, "STC_H_SINGLESTRING", 7), "string")
            _col(getattr(_stc, "STC_H_NUMBER", 5), "number")
            _col(getattr(_stc, "STC_H_ATTRIBUTE", 4), "preproc")
        elif lang == "css":
            _col(getattr(_stc, "STC_CSS_COMMENT", 9), "comment")
            _col(getattr(_stc, "STC_CSS_STRING", 4), "string")
            _col(getattr(_stc, "STC_CSS_NUMBER", 6), "number")
            _col(getattr(_stc, "STC_CSS_OPERATOR", 3), "operator")
            _col(getattr(_stc, "STC_CSS_TAG", 1), "keyword")
            _col(getattr(_stc, "STC_CSS_ATTRIBUTE", 8), "preproc")
        elif lang == "sql":
            _col(getattr(_stc, "STC_SQL_WORD", 0), "keyword")
            _col(getattr(_stc, "STC_SQL_COMMENT", 1), "comment")
            _col(getattr(_stc, "STC_SQL_COMMENTLINE", 2), "comment")
            _col(getattr(_stc, "STC_SQL_STRING", 4), "string")
            _col(getattr(_stc, "STC_SQL_NUMBER", 6), "number")
            _col(getattr(_stc, "STC_SQL_OPERATOR", 3), "operator")
        elif lang == "json":
            _col(getattr(_stc, "STC_JSON_PROPERTYNAME", 1), "keyword")
            _col(getattr(_stc, "STC_JSON_STRING", 2), "string")
            _col(getattr(_stc, "STC_JSON_NUMBER", 3), "number")
            _col(getattr(_stc, "STC_JSON_COMMENT", 6), "comment")
            _col(getattr(_stc, "STC_JSON_OPERATOR", 5), "operator")
        # -- line-number margin (auto-width to the document) ----------------
        try:
            if line_numbers:
                w.SetMarginType(0, _stc.STC_MARGIN_NUMBER)
                ln_bg = "#1e1e1e" if theme == "dark" else "#f0f0f0"
                w.StyleSetBackground(_stc.STC_STYLE_LINENUMBER, _wx_colour(ln_bg))
                w.StyleSetForeground(_stc.STC_STYLE_LINENUMBER,
                                     _wx_colour("#000000"))
                # initial width; re-sized by _editor_resize_ln_margin below
                _editor_resize_ln_margin(w)
            else:
                w.SetMarginWidth(0, 0)
            # margin 1: code-folding markers (symbol margin)
            if fold:
                w.SetMarginType(1, _stc.STC_MARGIN_SYMBOL)
                w.SetMarginMask(1, _stc.STC_MASK_FOLDERS)
                w.SetMarginSensitive(1, True)
                w.SetMarginWidth(1, _scale(16))
            else:
                w.SetMarginWidth(1, 0)
        except Exception:
            pass
        # -- indentation + bracket matching + selection --------------------
        try:
            w.SetTabWidth(int(indent))
            w.SetIndent(int(indent))
            w.SetUseTabs(False)
            w.SetTabIndents(True)
            w.SetBackSpaceUnIndents(True)
            w.SetIndentationGuides(_stc.STC_IV_LOOKBOTH)
            # (line-number gutter width is handled by _editor_resize_ln_margin)
            # bracket-match highlighting + current-line caret tracking
            w.SetBraceMatching(True) if hasattr(w, "SetBraceMatching") else None
            try:
                w.SetSelBackground(True, _wx_colour("#264f78" if theme == "dark" else "#cfe3ff"))
                w.SetSelForeground(True, _wx_colour("#ffffff" if theme == "dark" else "#000000"))
            except Exception:
                pass
            # fold the Python/C lexer blocks with +/- markers
            if fold:
                try:
                    w.SetProperty("fold", "1")
                    w.SetProperty("fold.comment", "1")
                    w.SetProperty("fold.compact", "1")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDER, _stc.STC_MARK_BOXPLUS, "white", "black")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDEROPEN, _stc.STC_MARK_BOXMINUS, "white", "black")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDERSUB, _stc.STC_MARK_VLINE, "white", "black")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDEREND, _stc.STC_MARK_BOXPLUSCONNECTED, "white", "black")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDEROPENMID, _stc.STC_MARK_BOXMINUSCONNECTED, "white", "black")
                    w.MarkerDefine(_stc.STC_MARKNUM_FOLDERMIDTAIL, _stc.STC_MARK_TCORNER, "white", "black")
                    w.SetFoldFlags(0)
                except Exception:
                    pass
        except Exception:
            pass
        if value:
            w.SetText(value)
        # keep the line-number gutter sized to the document on every change:
        # add/paste/undo can grow the line count past 9 / 99 / 999 lines, and
        # the gutter must widen to keep multi-digit numbers visible.  This
        # handler runs alongside the user's on_change (bound below it).
        def _ln_resize_evt(_evt, w=w):
            _editor_resize_ln_margin(w)
            if on_change:
                _safe_callback(on_change, _evt)
        if line_numbers:
            w.Bind(_stc.EVT_STC_MODIFIED, _ln_resize_evt)
        elif on_change:
            w.Bind(_stc.EVT_STC_MODIFIED, _wrap_cb(on_change))
        # remember state so editor_set_language / editor_set_theme can re-style
        try:
            w._yabgui_lang = lang
            w._yabgui_theme = (theme or "dark").lower()
            w._yabgui_pal = _EDITOR_PAL.get(w._yabgui_theme, _EDITOR_PAL["dark"])
        except Exception:
            pass
    else:
        # fallback: plain multiline text control
        w = wx.TextCtrl(parent, value=value,
                        style=wx.TE_MULTILINE | wx.TE_NOHIDESEL | wx.BORDER_NONE)
        if readonly:
            w.SetEditable(not readonly)
        if on_change:
            w.Bind(wx.EVT_TEXT, _wrap_cb(on_change))
    # Code editor must fill its container vertically; give it a sensible
    # minimum so an empty editor still occupies the tab/panel rather than
    # collapsing to its (tiny) best-size.
    try:
        w.SetMinSize((_scale(120), _scale(80)))
    except Exception:
        pass
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def editor_set_text(name: str, text: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
        try:
            w.SetText(text); return True
        except Exception:
            return False
    if isinstance(w, wx.TextCtrl):
        try:
            w.SetValue(text); return True
        except Exception:
            return False
    return False


def editor_get_text(name: str) -> str:
    w = _engine.widgets.get(name)
    if w is None:
        return ""
    if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
        try:
            return w.GetText()
        except Exception:
            return ""
    if isinstance(w, wx.TextCtrl):
        try:
            return w.GetValue()
        except Exception:
            return ""
    return ""


def editor_set_readonly(name: str, readonly: bool = True) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
            w.SetReadOnly(readonly)
        else:
            w.SetEditable(not readonly)
        return True
    except Exception:
        return False


def editor_clear(name: str) -> bool:
    return editor_set_text(name, "")


def editor_append(name: str, text: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
        try:
            w.AppendText(text); return True
        except Exception:
            return False
    if isinstance(w, wx.TextCtrl):
        try:
            w.AppendText(text); return True
        except Exception:
            return False
    return False


def editor_goto_line(name: str, line: int) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
        try:
            w.GotoLine(line); return True
        except Exception:
            return False
    return False


def editor_line_count(name: str) -> int:
    w = _engine.widgets.get(name)
    if w is None:
        return 0
    if _HAS_STC and isinstance(w, _stc.StyledTextCtrl):
        try:
            return w.GetLineCount()
        except Exception:
            return 0
    if isinstance(w, wx.TextCtrl):
        try:
            return w.GetNumberOfLines()
        except Exception:
            return 0
    return 0


def _is_stc(w) -> bool:
    return bool(_HAS_STC and isinstance(w, _stc.StyledTextCtrl))


def _editor_resize_ln_margin(w) -> None:
    """Re-size the line-number gutter (margin 0) of an Scintilla editor to
    fit the current document's widest line number, measured in the actual
    line-number font.  Called at creation and on every STC modification so
    the gutter expands dynamically as the document grows past 9 / 99 / 999
    lines instead of clipping multi-digit numbers.  No-op on TextCtrl.
    """
    if not _is_stc(w):
        return
    try:
        nlines = max(1, w.GetLineCount())
        digits = len(str(nlines))
        # STC_STYLE_LINENUMBER is the font used to draw the gutter, so measure
        # a run of '9's at that style for a width that fits any line number.
        # Always reserve room for at least 5 digits so the gutter width is
        # stable while typing.
        sample = "9" * max(5, digits)
        width = w.TextWidth(_stc.STC_STYLE_LINENUMBER, sample)
        # pad a little for the right gap; never shrink below the initial pad
        w.SetMarginWidth(0, max(_scale(28), int(width) + _scale(8)))
    except Exception:
        pass


def editor_get_line(name: str, line: int) -> str:
    """Text of 1-based `line` without its newline ("" if out of range)."""
    w = _engine.widgets.get(name)
    if w is None:
        return ""
    try:
        n = int(line) - 1
        if _is_stc(w):
            if n < 0 or n >= w.GetLineCount():
                return ""
            return w.GetLine(n).rstrip("\r\n")
        txt = ""
        if hasattr(w, "GetValue"):
            txt = w.GetValue()
        lines = txt.split("\n")
        if 0 <= n < len(lines):
            return lines[n].rstrip("\r")
    except Exception:
        pass
    return ""


def editor_get_sel(name: str):
    """Return (start, end) of the current selection (0-based char offsets).
    On failure return None.  Works on both Scintilla and wx.TextCtrl."""
    w = _engine.widgets.get(name)
    if w is None:
        return None
    try:
        if _is_stc(w):
            return (w.GetSelectionStart(), w.GetSelectionEnd())
        if hasattr(w, "GetSelection"):
            s = w.GetSelection()
            # wx 4.x TextCtrl.GetSelection returns (start, end)
            if isinstance(s, tuple) and len(s) == 2:
                return (int(s[0]), int(s[1]))
        if hasattr(w, "GetInsertionPoint") and hasattr(w, "GetLastPosition"):
            p = w.GetInsertionPoint()
            return (p, p)
    except Exception:
        pass
    return None


def editor_get_sel_text(name: str) -> str:
    """Text of the current selection ("" if nothing selected)."""
    w = _engine.widgets.get(name)
    if w is None:
        return ""
    try:
        sel = editor_get_sel(name)
        if sel is None:
            return ""
        start, end_pos = int(sel[0]), int(sel[1])
        if end_pos <= start:
            return ""
        if _is_stc(w):
            return w.GetTextRange(start, end_pos)
        if hasattr(w, "GetValue"):
            return w.GetValue()[start:end_pos]
    except Exception:
        pass
    return ""


def editor_set_sel(name: str, start: int, end_pos: int = None) -> bool:
    """Select chars [start, end_pos) and scroll to the selection.  If end_pos
    is omitted, places the caret at `start` with no selection.  Works on both
    Scintilla and wx.TextCtrl.  (The param is named `end_pos`, not `end`,
    because `end` is a reserved keyword in the pybasic dialect and cannot be
    used as a keyword-argument name from .bas code.)"""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if end_pos is None:
        end_pos = start
    # Set the selection first; a scroll failure afterwards must NOT undo a
    # successful selection (ScrollCaret/ShowPosition can raise on real wx
    # when the control isn't fully realised yet).
    try:
        if _is_stc(w):
            w.SetSelection(start, end_pos)
        elif hasattr(w, "SetSelection"):
            w.SetSelection(int(start), int(end_pos))
        else:
            return False
    except Exception:
        return False
    # best-effort scroll into view -- never let it change the return value
    try:
        if _is_stc(w):
            w.ScrollCaret()
        elif hasattr(w, "ShowPosition"):
            w.ShowPosition(int(end_pos))
    except Exception:
        pass
    return True


def editor_get_pos(name: str) -> int:
    """Current caret position (0-based char offset).  -1 on failure."""
    w = _engine.widgets.get(name)
    if w is None:
        return -1
    try:
        if _is_stc(w):
            return w.GetCurrentPos()
        if hasattr(w, "GetInsertionPoint"):
            return w.GetInsertionPoint()
    except Exception:
        return -1
    return -1


def editor_get_currline(name: str) -> int:
    """1-based line number of the caret.  0 on failure."""
    w = _engine.widgets.get(name)
    if w is None:
        return 0
    try:
        if _is_stc(w):
            return int(w.GetCurrentLine()) + 1
        pos = -1
        if hasattr(w, "GetInsertionPoint"):
            pos = w.GetInsertionPoint()
        if hasattr(w, "PositionToXY"):
            r = w.PositionToXY(int(pos))
            if isinstance(r, tuple) and len(r) == 3 and r[0]:
                return r[2] + 1
    except Exception:
        return 0
    return 0


def editor_get_currcol(name: str) -> int:
    """1-based column of the caret within its line.  0 on failure."""
    w = _engine.widgets.get(name)
    if w is None:
        return 0
    try:
        if _is_stc(w):
            return int(w.GetColumn(w.GetCurrentPos())) + 1
        pos = -1
        if hasattr(w, "GetInsertionPoint"):
            pos = w.GetInsertionPoint()
        if hasattr(w, "PositionToXY"):
            r = w.PositionToXY(int(pos))
            if isinstance(r, tuple) and len(r) == 3 and r[0]:
                return r[1] + 1
    except Exception:
        return 0
    return 0


def editor_set_pos(name: str, pos: int, scroll: bool = True) -> bool:
    """Place the caret at `pos` (no selection) and optionally scroll to it."""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    # Move the caret first; a scroll failure afterwards must NOT undo a
    # successful caret move (ScrollCaret/ShowPosition can raise on real wx
    # when the control isn't fully realised yet).
    try:
        if _is_stc(w):
            w.GotoPos(int(pos))
        elif hasattr(w, "SetInsertionPoint"):
            w.SetInsertionPoint(int(pos))
        else:
            return False
    except Exception:
        return False
    if scroll:
        try:
            if _is_stc(w):
                w.ScrollCaret()
            elif hasattr(w, "ShowPosition"):
                w.ShowPosition(int(pos))
        except Exception:
            pass
    return True


def editor_scroll_to(name: str, pos: int) -> bool:
    """Scroll the editor so character offset `pos` is visible."""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            # ScrollCaret scrolls to the caret; set caret then scroll.
            cur = w.GetCurrentPos()
            w.GotoPos(int(pos))
            w.ScrollCaret()
            if cur != w.GetCurrentPos():
                pass
            return True
        if hasattr(w, "ShowPosition"):
            w.ShowPosition(int(pos))
            return True
    except Exception:
        return False
    return False


def editor_insert(name: str, text: str) -> bool:
    """Insert `text` at the caret, replacing any selection.  Works on both
    Scintilla and wx.TextCtrl."""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            w.ReplaceSelection(text)
            return True
        if hasattr(w, "WriteText"):
            w.WriteText(text)
            return True
        if hasattr(w, "ReplaceSelection"):
            w.ReplaceSelection(text)
            return True
    except Exception:
        return False
    return False


def editor_line_from_pos(name: str, pos: int) -> int:
    """1-based line number containing char offset `pos`.  0 on failure."""
    w = _engine.widgets.get(name)
    if w is None:
        return 0
    try:
        if _is_stc(w):
            return w.LineFromPosition(int(pos)) + 1
        if hasattr(w, "PositionToXY"):
            # wx 4.x: PositionToXY(pos) -> (ok, x, y)
            r = w.PositionToXY(int(pos))
            if isinstance(r, tuple) and len(r) == 3 and r[0]:
                return r[2] + 1
        # fallback: count newlines in the text up to pos
        txt = ""
        if hasattr(w, "GetValue"):
            txt = w.GetValue()
        elif hasattr(w, "GetText"):
            txt = w.GetText()
        return txt[:int(pos)].count("\n") + 1
    except Exception:
        return 0


def editor_can_undo(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            return w.CanUndo() == 1
        if hasattr(w, "CanUndo"):
            return bool(w.CanUndo())
    except Exception:
        return False
    return False


def editor_can_redo(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            return w.CanRedo() == 1
        if hasattr(w, "CanRedo"):
            return bool(w.CanRedo())
    except Exception:
        return False
    return False


def editor_undo(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            w.Undo(); return True
        if hasattr(w, "Undo"):
            w.Undo(); return True
    except Exception:
        return False
    return False


def editor_redo(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            w.Redo(); return True
        if hasattr(w, "Redo"):
            w.Redo(); return True
    except Exception:
        return False
    return False


def editor_cut(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if hasattr(w, "Cut"):
            w.Cut(); return True
    except Exception:
        return False
    return False


def editor_copy(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if hasattr(w, "Copy"):
            w.Copy(); return True
    except Exception:
        return False
    return False


def editor_paste(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if hasattr(w, "Paste"):
            w.Paste(); return True
    except Exception:
        return False
    return False


def editor_select_all(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            w.SelectAll(); return True
        if hasattr(w, "SelectAll"):
            w.SelectAll(); return True
    except Exception:
        return False
    return False


def editor_set_font(name: str, face: str = "", size: int = 0) -> bool:
    """Apply a monospace font to an editor.  On Scintilla this sets the
    STYLE_DEFAULT font (which all other styles inherit) so the whole
    document re-fonts; on a TextCtrl it calls SetFont."""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if _is_stc(w):
            face = face or "Consolas"
            size = size or 12
            w.StyleSetFaceName(_stc.STC_STYLE_DEFAULT, face)
            w.StyleSetSize(_stc.STC_STYLE_DEFAULT, int(size))
            w.StyleClearAll()
            return True
        # TextCtrl path: try to reuse the widget's current font; if GetFont()
        # returns None (some test mocks), record face/size on the widget and
        # still call SetFont with a stand-in so the contract (returns True)
        # holds.  On real wx, GetFont() returns a real wx.Font we can mutate.
        f = None
        if hasattr(w, "GetFont"):
            try:
                f = w.GetFont()
            except Exception:
                f = None
        if f is None:
            # no existing font object -- build one if wx.Font is real,
            # otherwise just stash the requested face/size on the widget
            try:
                f = wx.Font(size or 12, wx.FONTFAMILY_MODERN, wx.FONTSTYLE_NORMAL,
                            wx.FONTWEIGHT_NORMAL, 0, face or "Consolas")
            except Exception:
                w._yabgui_font_face = face or "Consolas"
                w._yabgui_font_size = int(size or 12)
                if hasattr(w, "SetFont"):
                    w.SetFont(None)
                    return True
                return True
        if face and f is not None:
            try:
                f.SetFaceName(face)
            except Exception:
                pass
        if size and f is not None:
            try:
                f.SetPointSize(int(size))
            except Exception:
                pass
        if hasattr(w, "SetFont"):
            try:
                w.SetFont(f)
            except Exception:
                pass
            return True
    except Exception:
        return False
    return False


def editor_set_wrap(name: str, mode: str = "word") -> bool:
    """Toggle word wrapping in an editor. mode: 'word' (default), 'char'
    or 'none' (no wrapping). Returns True on success."""
    w = _engine.widgets.get(name)
    if w is None:
        return False
    m = (mode or "word").lower()
    if _is_stc(w):
        modes = {"word": _stc.STC_WRAP_WORD, "char": _stc.STC_WRAP_CHAR,
                 "none": _stc.STC_WRAP_NONE}
        try:
            w.SetWrapMode(modes.get(m, _stc.STC_WRAP_WORD))
            return True
        except Exception:
            return False
    if isinstance(w, wx.TextCtrl):
        try:
            w.SetWindowStyle(wx.TE_MULTILINE | (wx.TE_WORDWRAP if m != "none"
                                                else wx.TE_DONTWRAP))
            return True
        except Exception:
            return False
    return False


def editor_set_linenums(name: str, shown: bool = True) -> bool:
    """Show or hide the line-number gutter (margin 0) of an editor."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return False
    try:
        if shown:
            _editor_resize_ln_margin(w)
        else:
            w.SetMarginWidth(0, 0)
        return True
    except Exception:
        return False


def editor_set_scheme(name: str, scheme: dict) -> bool:
    """Apply a colour scheme to an editor. `scheme` is a dict that may
    contain: keyword, comment, string, number, operator, background,
    foreground (colour strings). Re-styles the editor immediately."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return False
    try:
        w._yabgui_pal = {
            "keyword": scheme.get("keyword", "#0000ff"),
            "comment": scheme.get("comment", "#008000"),
            "string": scheme.get("string", "#a31515"),
            "number": scheme.get("number", "#098658"),
            "operator": scheme.get("operator", "#000000"),
            "preproc": scheme.get("preproc", "#7a3e9d"),
            "line_hl": scheme.get("line_hl", "#e8eef7"),
        }
        w.StyleSetBackground(_stc.STC_STYLE_DEFAULT,
                             _wx_colour(scheme.get("background", "#ffffff")))
        w.StyleSetForeground(_stc.STC_STYLE_DEFAULT,
                             _wx_colour(scheme.get("foreground", "#000000")))
        w.StyleClearAll()
        _editor_style_lex(w, getattr(w, "_yabgui_lang", "python"))
        _force_gutter_black(w)
        try:
            w.SetCaretForeground(_wx_colour(scheme.get("foreground", "#000000")))
        except Exception:
            pass
        w.Colourise(0, -1)
        return True
    except Exception:
        return False


def editor_set_fold(name: str, shown: bool = True) -> bool:
    """Show or hide the code-folding margin (with its +/- block markers)."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return False
    try:
        if not shown:
            w.SetMarginWidth(1, 0)
            return True
        w.SetMarginType(1, _stc.STC_MARGIN_SYMBOL)
        w.SetMarginMask(1, _stc.STC_MASK_FOLDERS)
        w.SetMarginSensitive(1, True)
        w.SetMarginWidth(1, _scale(16))
        w.SetProperty("fold", "1")
        w.SetProperty("fold.comment", "1")
        w.SetProperty("fold.compact", "1")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDER, _stc.STC_MARK_BOXPLUS, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDEROPEN, _stc.STC_MARK_BOXMINUS, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDERSUB, _stc.STC_MARK_VLINE, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDERMIDTAIL, _stc.STC_MARK_TCORNER, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDERTAIL, _stc.STC_MARK_TCORNER, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDEROPENMID, _stc.STC_MARK_BOXMINUS, "white", "black")
        w.MarkerDefine(_stc.STC_MARKNUM_FOLDEREND, _stc.STC_MARK_BOXPLUS, "white", "black")
        w.Colourise(0, -1)
        return True
    except Exception:
        return False


def _on_margin_click(evt) -> None:
    """Margin click: toggle a breakpoint marker on the clicked line."""
    try:
        w = evt.GetEventObject()
        line = evt.GetLine()
        if w.MarkerGet(line) & 1:
            w.MarkerDelete(line, 1)
        else:
            w.MarkerAdd(line, 1)
    except Exception:
        pass


def editor_set_breakpoints(name: str, enabled: bool = True) -> bool:
    """Toggle breakpoint support for an editor: clicking the line-number
    gutter toggles a red breakpoint marker on that line."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return False
    try:
        if enabled:
            w.SetMarginSensitivity(0, True)
            w.Bind(_stc.EVT_STC_MARGINCLICK, _on_margin_click)
            w.MarkerDefine(1, _stc.STC_MARK_CIRCLE, "#ffffff", "#c62828")
        w._yabgui_breakpoints_enabled = bool(enabled)
        return True
    except Exception:
        return False


def editor_toggle_breakpoint(name: str, line: int) -> bool:
    """Toggle a breakpoint marker on `line` (0-based). Returns the new state."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return False
    try:
        if w.MarkerGet(int(line)) & 2:
            w.MarkerDelete(int(line), 1)
            return False
        w.MarkerAdd(int(line), 1)
        return True
    except Exception:
        return False


def editor_breakpoints(name: str):
    """Return the 0-based line numbers that currently carry a breakpoint."""
    w = _engine.widgets.get(name)
    if w is None or not _is_stc(w):
        return []
    try:
        return [i for i in range(w.GetLineCount()) if w.MarkerGet(i) & 2]
    except Exception:
        return []


def editor_on_caret(name: str, handler: Callable) -> bool:
    """Call `handler(event)` whenever the caret moves or the selection
    changes (Scintilla UPDATEUI / TextCtrl update event). Use with
    editor_get_currline / editor_get_currcol for status bars."""
    w = _engine.widgets.get(name)
    if w is None or handler is None:
        return False
    try:
        if _is_stc(w):
            w.Bind(_stc.EVT_STC_UPDATEUI, _wrap_cb(handler))
        elif hasattr(w, "Bind"):
            w.Bind(wx.EVT_UPDATE_UI, _wrap_cb(handler))
        else:
            return False
        return True
    except Exception:
        return False


def editor_focus(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    try:
        if hasattr(w, "SetFocus"):
            w.SetFocus()
            return True
    except Exception:
        return False
    return False


# Lexer + keyword tables shared by editor() and editor_set_language().
_EDITOR_LEX = {
    "python": "STC_LEX_PYTHON", "py": "STC_LEX_PYTHON",
    "basic": "STC_LEX_PYTHON", "bas": "STC_LEX_PYTHON",
    "c": "STC_LEX_CPP", "cpp": "STC_LEX_CPP", "h": "STC_LEX_CPP",
    "javascript": "STC_LEX_CPP", "js": "STC_LEX_CPP",
    "html": "STC_LEX_HTML", "htm": "STC_LEX_HTML", "xml": "STC_LEX_XML",
    "css": "STC_LEX_CSS", "sql": "STC_LEX_SQL", "json": "STC_LEX_JSON",
    "pylua": "STC_LEX_PYTHON",
    "text": "STC_LEX_NULL", "plain": "STC_LEX_NULL", "none": "STC_LEX_NULL",
}


def _pylua_api_words() -> str:
    """Every public yabgui API name, used as keywords for the 'pylua'
    language so calls like window_open / editor / tabview_add highlight."""
    try:
        return " ".join(sorted(n for n, v in globals().items()
                               if callable(v) and not n.startswith("_")))
    except Exception:
        return ""
_EDITOR_KW = {
    "python": "and as assert async await break class continue def del elif else "
              "except finally for from global if import in is lambda None nonlocal "
              "not or pass raise return try while with yield True False self",
    "basic": "AND AS ASSERT ASYNC AWAIT BREAK CATCH CASE CLASS CONTINUE DEF "
             "DEFAULT DO ELSE ELSEIF END EXIT EXTENDS FINALLY FOR FROM "
             "FUNCTION GLOBAL IF IMPORT IN IS LAMBDA NOTHING NOT NULL OR "
             "PASS RAISE RETURN SELECT STEP SUB SUPER SWITCH THEN THROW TO "
             "TRUE FALSE TRY WHILE WITH YIELD "
             "and as assert async await break catch case class continue def "
             "default do else elseif end exit extends finally for from "
             "function global if import in is lambda nothing not null or "
             "pass raise return select step sub super switch then throw to "
             "true false try while with yield "
             "ENDIF ENDWHILE ENDFOR ENDSUB ENDFUNCTION ENDSELECT ENDTRY "
             "ENDCLASS ENDWITH ENDSWITCH",
    "c": "auto break case char const continue default do double else enum extern "
         "float for goto if inline int long register return short signed sizeof "
         "static struct switch typedef union unsigned void volatile while",
    "cpp": "auto break case char class const continue default delete do double else "
           "enum explicit extern float for friend goto if inline int long namespace "
           "new operator private protected public register return short signed sizeof "
           "static struct switch template this throw try typedef typename union "
           "unsigned virtual void volatile while",
    "javascript": "break case catch class const continue debugger default delete do "
                  "else export extends finally for function if import in instanceof "
                  "let new of return super switch this throw try typeof var void while "
                  "with yield true false null undefined",
}
_EDITOR_PAL = {
    "dark": {"bg": "#1e1e1e", "fg": "#d4d4d4", "line_hl": "#2a2d2e",
             "keyword": "#569cd6", "comment": "#6a9955", "string": "#ce9178",
             "number": "#b5cea8", "operator": "#d4d4d4", "preproc": "#c586c0",
             "ln_bg": "#1e1e1e", "ln_fg": "#858585", "sel_bg": "#264f78", "sel_fg": "#ffffff"},
    "light": {"bg": "#ffffff", "fg": "#000000", "line_hl": "#e8eef7",
              "keyword": "#0000ff", "comment": "#008000", "string": "#a31515",
              "number": "#098658", "operator": "#000000", "preproc": "#7a3e9d",
              "ln_bg": "#f0f0f0", "ln_fg": "#666666", "sel_bg": "#cfe3ff", "sel_fg": "#000000"},
    "qbasic": {"bg": "#000080", "fg": "#ffff66", "line_hl": "#0000a0",
               "keyword": "#ff5555", "comment": "#c0c0c0", "string": "#55ff55",
               "number": "#55ffff", "operator": "#ffff66", "preproc": "#ff55ff",
               "ln_bg": "#000060", "ln_fg": "#808080", "sel_bg": "#5555ff", "sel_fg": "#ffffff"},
}


def _force_gutter_black(w) -> None:
    """Keep the line-number gutter text black regardless of colour scheme."""
    try:
        w.StyleSetForeground(_stc.STC_STYLE_LINENUMBER, _wx_colour("#000000"))
    except Exception:
        pass


def _editor_style_lex(w, lang: str) -> None:
    """(Re)apply the lexer + per-style colours of an existing Scintilla widget
    to ``lang``. Called from editor() (at creation) and editor_set_language()."""
    lang = (lang or "python").lower()
    lex_attr = _EDITOR_LEX.get(lang, "STC_LEX_PYTHON")
    try:
        w.SetLexer(getattr(_stc, lex_attr, getattr(_stc, "STC_LEX_PYTHON", 0)))
    except Exception:
        pass
    try:
        if lang == "pylua":
            w.SetKeyWords(0, _EDITOR_KW.get("basic", "") + " TRUE FALSE NULL "
                          + _pylua_api_words())
        elif lang in ("text", "plain", "none"):
            w.SetKeyWords(0, "")
        else:
            w.SetKeyWords(0, _EDITOR_KW.get(lang, _EDITOR_KW["python"]))
    except Exception:
        pass

    def col(style_id, key, pal):
        try:
            w.StyleSetForeground(style_id, _wx_colour(pal[key]))
        except Exception:
            pass
    # pick the palette stored on the widget (set by editor() or editor_set_theme)
    pal = getattr(w, "_yabgui_pal", _EDITOR_PAL["dark"])
    if lang in ("python", "py", "basic", "bas", "pylua"):
        for sid, key in (("STC_P_WORD", "keyword"), ("STC_P_COMMENTLINE", "comment"),
                         ("STC_P_COMMENTBLOCK", "comment"), ("STC_P_STRING", "string"),
                         ("STC_P_CHARACTER", "string"), ("STC_P_TRIPLE", "string"),
                         ("STC_P_TRIPLEDOUBLE", "string"), ("STC_P_NUMBER", "number"),
                         ("STC_P_OPERATOR", "operator"), ("STC_P_DEFNAME", "keyword"),
                         ("STC_P_CLASSNAME", "keyword")):
            col(getattr(_stc, sid, 0), key, pal)
    elif lang in ("c", "cpp", "h", "javascript", "js"):
        for sid, key in (("STC_C_WORD", "keyword"), ("STC_C_COMMENT", "comment"),
                         ("STC_C_COMMENTLINE", "comment"), ("STC_C_COMMENTDOC", "comment"),
                         ("STC_C_STRING", "string"), ("STC_C_CHARACTER", "string"),
                         ("STC_C_NUMBER", "number"), ("STC_C_OPERATOR", "operator"),
                         ("STC_C_PREPROCESSOR", "preproc")):
            col(getattr(_stc, sid, 0), key, pal)
    elif lang in ("html", "htm", "xml"):
        for sid, key in (("STC_H_TAG", "keyword"), ("STC_H_COMMENT", "comment"),
                         ("STC_H_DOUBLESTRING", "string"), ("STC_H_SINGLESTRING", "string"),
                         ("STC_H_NUMBER", "number"), ("STC_H_ATTRIBUTE", "preproc")):
            col(getattr(_stc, sid, 0), key, pal)
    elif lang == "css":
        for sid, key in (("STC_CSS_COMMENT", "comment"), ("STC_CSS_STRING", "string"),
                         ("STC_CSS_NUMBER", "number"), ("STC_CSS_OPERATOR", "operator"),
                         ("STC_CSS_TAG", "keyword"), ("STC_CSS_ATTRIBUTE", "preproc")):
            col(getattr(_stc, sid, 0), key, pal)
    elif lang == "sql":
        for sid, key in (("STC_SQL_WORD", "keyword"), ("STC_SQL_COMMENT", "comment"),
                         ("STC_SQL_COMMENTLINE", "comment"), ("STC_SQL_STRING", "string"),
                         ("STC_SQL_NUMBER", "number"), ("STC_SQL_OPERATOR", "operator")):
            col(getattr(_stc, sid, 0), key, pal)
    elif lang == "json":
        for sid, key in (("STC_JSON_PROPERTYNAME", "keyword"), ("STC_JSON_STRING", "string"),
                         ("STC_JSON_NUMBER", "number"), ("STC_JSON_COMMENT", "comment"),
                         ("STC_JSON_OPERATOR", "operator")):
            col(getattr(_stc, sid, 0), key, pal)


def editor_set_language(name: str, language: str) -> bool:
    """Switch an existing editor's lexer/keyword set/colours at runtime.
    Returns False if the widget is missing/not an Scintilla editor, or if
    `language` is not one of the supported lexer names in _EDITOR_LEX."""
    w = _engine.widgets.get(name)
    if w is None or not (_HAS_STC and isinstance(w, _stc.StyledTextCtrl)):
        return False
    if (language or "").lower() not in _EDITOR_LEX:
        return False
    try:
        _editor_style_lex(w, language)
        w._yabgui_lang = (language or "").lower()
        w.Colourise(0, -1)
        return True
    except Exception:
        return False


def editor_set_theme(name: str, theme: str) -> bool:
    """Re-colour an existing editor for ``theme`` ("dark" or "light") at runtime."""
    w = _engine.widgets.get(name)
    if w is None or not (_HAS_STC and isinstance(w, _stc.StyledTextCtrl)):
        return False
    pal = _EDITOR_PAL.get((theme or "dark").lower(), _EDITOR_PAL["dark"])
    try:
        w.StyleSetBackground(_stc.STC_STYLE_DEFAULT, _wx_colour(pal["bg"]))
        w.StyleSetForeground(_stc.STC_STYLE_DEFAULT, _wx_colour(pal["fg"]))
        w.SetCaretForeground(_wx_colour(pal["fg"]))
        w.SetCaretLineBack(_wx_colour(pal["line_hl"]))
        w.StyleSetBackground(_stc.STC_STYLE_LINENUMBER, _wx_colour(pal["ln_bg"]))
        w.StyleSetForeground(_stc.STC_STYLE_LINENUMBER, _wx_colour(pal["ln_fg"]))
        w.SetSelBackground(True, _wx_colour(pal["sel_bg"]))
        w.SetSelForeground(True, _wx_colour(pal["sel_fg"]))
        w.StyleClearAll()
        w._yabgui_pal = pal
        # re-apply the current language's per-style colours over the new palette
        lang = getattr(w, "_yabgui_lang", "python")
        _editor_style_lex(w, lang)
        _force_gutter_black(w)
        w.Colourise(0, -1)
        return True
    except Exception:
        return False


def editor_get_language(name: str) -> str:
    """Return the language the editor was created/switched with (best-effort)."""
    w = _engine.widgets.get(name)
    return getattr(w, "_yabgui_lang", "") if w is not None else ""


def editor_get_theme(name: str) -> str:
    """Return the editor's current theme name (best-effort)."""
    w = _engine.widgets.get(name)
    return getattr(w, "_yabgui_theme", "") if w is not None else ""


# ==============================================================================
# HTML viewer (with history + link handling + find)
# ==============================================================================

class _LinkHtmlWindow(wx.html.HtmlWindow):
    """HtmlWindow subclass that handles link clicks with history support."""

    def __init__(self, parent, on_link: Optional[Callable[[str], None]] = None,
                 open_external: bool = True) -> None:
        super().__init__(parent)
        self._on_link = on_link
        self._open_external = open_external

    def OnLinkClicked(self, linkinfo) -> None:  # noqa: N802 - wx naming
        href = linkinfo.GetHref()
        if self._on_link:
            try:
                self._on_link(href)
                return
            except Exception:
                traceback.print_exc()
        if href.startswith(("http://", "https://", "mailto:")):
            if self._open_external:
                try:
                    import webbrowser
                    webbrowser.open(href)
                    return
                except Exception:
                    pass
            # let the base class attempt it
        super().OnLinkClicked(linkinfo)


def htmlview(name: str, owner: str = "", html: str = "",
             proportion: int = 1, expand: bool = True,
             border: int = 0,
             on_link: Optional[Callable[[str], None]] = None,
             open_external: bool = True, padx=None, pady=None,
              fgcolor=None, bgcolor=None) -> Optional[wx.html.HtmlWindow]:
    """HTML viewer. Set content with htmlview_set(); navigate with back/forward."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = _LinkHtmlWindow(parent, on_link=on_link, open_external=open_external)
    if html:
        w.SetPage(html)
        _engine.html_history.setdefault(name, []).append(html)
        _engine.html_history_pos[name] = 0
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def htmlview_set(name: str, html: str, add_history: bool = True) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    w.SetPage(html)
    if add_history:
        hist = _engine.html_history.setdefault(name, [])
        pos = _engine.html_history_pos.get(name, -1)
        hist = hist[:pos + 1]
        hist.append(html)
        _engine.html_history[name] = hist
        _engine.html_history_pos[name] = len(hist) - 1
    return True


def htmlview_load(name: str, path: str) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    try:
        if path.startswith(("http://", "https://", "file://")):
            w.LoadPage(path)
        elif os.path.exists(path):
            w.LoadPage(path)
        else:
            w.SetPage(path)
        return True
    except Exception:
        return False


def htmlview_back(name: str) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    pos = _engine.html_history_pos.get(name, 0)
    if pos > 0:
        pos -= 1
        _engine.html_history_pos[name] = pos
        w.SetPage(_engine.html_history[name][pos])
        return True
    return False


def htmlview_forward(name: str) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    hist = _engine.html_history.get(name, [])
    pos = _engine.html_history_pos.get(name, 0)
    if pos < len(hist) - 1:
        pos += 1
        _engine.html_history_pos[name] = pos
        w.SetPage(hist[pos])
        return True
    return False


def htmlview_find(name: str, query: str, case: bool = False,
                  backwards: bool = False) -> bool:
    """Find text inside the HTML viewer (scrolls to first match)."""
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    try:
        from wx.html import HtmlCell, HtmlSelection  # noqa: F401
        sel = wx.html.HtmlSelection()
        ok = w.Find(query, sel, backward=backwards, case_sensitive=case)
        if ok:
            try:
                w.ScrollToAnchor(query)
            except Exception:
                pass
        return bool(ok)
    except Exception:
        # Fallback: not all builds expose Find; do nothing silently.
        return False


def htmlview_print(name: str) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    try:
        hist = _engine.html_history.get(name, [])
        pos = _engine.html_history_pos.get(name, 0)
        html = hist[pos] if hist and 0 <= pos < len(hist) else ""
        pr = wx.html.HtmlEasyPrinting()
        pr.PrintText(html)
        return True
    except Exception:
        return False


# ---- WebView (modern Chromium/WebKit) -------------------------------------

def webview(name: str, owner: str = "", url: str = "",
            html: str = "", proportion: int = 1, expand: bool = True,
            border: int = 0, on_title: Optional[Callable] = None
            , padx=None, pady=None,
             fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Modern HTML5 browser widget (wx.html2.WebView). Not available on all platforms."""
    if not _HAS_WEBVIEW:
        return None
    parent = _engine.views.get(owner)
    if not parent:
        return None
    try:
        w = _html2.WebView.New(parent)
        if w is None:
            print("[yabgui] webview: no backend available (missing WebView2 "
                  "runtime on Windows?)")
            return None
        if url:
            w.LoadURL(url)
        elif html:
            w.SetPage(html, "")
        if on_title:
            w.Bind(_html2.EVT_WEBVIEW_TITLE_CHANGED, _wrap_cb(on_title))
    except Exception as e:
        print(f"[yabgui] webview creation failed: {e}")
        return None
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def _webview_of(name: str):
    w = _engine.widgets.get(name)
    return w if isinstance(w, _html2.WebView) else None


def webview_load(name: str, url: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None or not _HAS_WEBVIEW:
        return False
    w.LoadURL(url)
    return True


def webview_set_html(name: str, html: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None or not _HAS_WEBVIEW:
        return False
    w.SetPage(html, "")
    return True


def webview_back(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None or not _HAS_WEBVIEW:
        return False
    if w.CanGoBack():
        w.GoBack()
        return True
    return False


def webview_forward(name: str) -> bool:
    w = _engine.widgets.get(name)
    if w is None or not _HAS_WEBVIEW:
        return False
    if w.CanGoForward():
        w.GoForward()
        return True
    return False


# ==============================================================================
# Markdown editor + viewer + converter
# ==============================================================================

def markdown_to_html(text: str) -> str:
    """Public markdown -> HTML converter.

    Uses the ``markdown`` package when available (GFM + tables + fenced code);
    otherwise falls back to the built-in renderer in this module so the
    feature always works without extra dependencies.
    """
    return _md_to_html(text)


def _md_default_css() -> str:
    return """
    <style>
      body { font-family: -apple-system, 'Segoe UI', Roboto, sans-serif;
             font-size: 14px; color: #1f2937; line-height: 1.6; padding: 12px; }
      h1,h2,h3,h4 { color:#111827; margin-top: 1em; }
      h1 { border-bottom: 1px solid #e5e7eb; padding-bottom: .2em; }
      code { background:#f3f4f6; padding: 1px 4px; border-radius: 3px;
             font-family: 'Menlo','Consolas',monospace; font-size: 90%; }
      pre { background:#1e293b; color:#e2e8f0; padding: 10px; border-radius: 6px;
            overflow:auto; }
      pre code { background: transparent; color: inherit; padding: 0; }
      blockquote { border-left: 4px solid #d1d5db; margin: 0; padding: 2px 12px;
                   color:#4b5563; }
      table { border-collapse: collapse; }
      th, td { border: 1px solid #d1d5db; padding: 4px 8px; }
      th { background:#f9fafb; }
      img { max-width: 100%; }
      a { color:#2563eb; }
      hr { border: none; border-top: 1px solid #e5e7eb; }
    </style>"""


def markdown_viewer(name: str, owner: str = "", text: str = "",
                    proportion: int = 1, expand: bool = True,
                    border: int = 0) -> Optional[wx.html.HtmlWindow]:
    """Read-only rendered markdown viewer."""
    w = htmlview(name, owner, html=_md_to_html(text), proportion=proportion,
                 expand=expand, border=border)
    if w is None:
        return None
    _engine.widgets[name + ".__src"] = text
    return w


def markdown_viewer_set(name: str, text: str) -> bool:
    w = _engine.widgets.get(name)
    if not isinstance(w, wx.html.HtmlWindow):
        return False
    _engine.widgets[name + ".__src"] = text
    html = _md_to_html(text)
    w.SetPage(html)
    return True


def markdown_viewer_get(name: str) -> str:
    return _engine.widgets.get(name + ".__src", "")


def markdown_editor(name: str, owner: str = "", value: str = "",
                    preview: bool = True, on_change: Optional[Callable] = None,
                    proportion: int = 1, expand: bool = True,
                    border: int = 0,
                    toolbar: bool = True, padx=None, pady=None,
                     fgcolor=None, bgcolor=None) -> Optional[wx.SplitterWindow]:
    """A split Markdown editor: editable source on the left, live HTML preview on the right.

    Get/set the source with markdown_editor_get / markdown_editor_set.
    Insert markdown snippets with markdown_editor_insert.
    """
    parent = _engine.views.get(owner)
    if not parent:
        return None
    root = wx.Panel(parent)
    rsz = wx.BoxSizer(wx.VERTICAL)
    root.SetSizer(rsz)
    _engine.views[name] = root
    _engine.sizers[name] = rsz

    # Toolbar of formatting buttons
    if toolbar:
        tb_panel = wx.Panel(root)
        tb_sz = wx.BoxSizer(wx.HORIZONTAL)
        tb_panel.SetSizer(tb_sz)
        rsz.Add(tb_panel, 0, wx.EXPAND)

        fmt = [
            ("B", "**bold**", "Bold"),
            ("I", "*italic*", "Italic"),
            ("S", "~~strike~~", "Strikethrough"),
            ("H1", "# Heading", "Heading 1"),
            ("H2", "## Heading", "Heading 2"),
            ("List", "- item", "Bulleted list"),
            ("Num", "1. item", "Numbered list"),
            ("Link", "[text](url)", "Link"),
            ("Image", "![alt](url)", "Image"),
            ("Code", "`code`", "Inline code"),
            ("Block", "```\ncode\n```", "Code block"),
            ("Quote", "> quote", "Blockquote"),
            ("HR", "---\n", "Horizontal rule"),
        ]
        for label, snippet, tip in fmt:
            b = wx.Button(tb_panel, label=label, style=wx.BU_EXACTFIT, size=(36, 24))
            b.SetToolTip(tip)
            b.Bind(wx.EVT_BUTTON,
                   lambda e, snip=snippet: markdown_editor_insert(name, snip))
            tb_sz.Add(b, 0, wx.RIGHT, 2)
        tb_sz.AddStretchSpacer()
        find_btn = wx.Button(tb_panel, label="Find", style=wx.BU_EXACTFIT, size=(60, 24))
        find_btn.SetToolTip("Find / replace")
        find_btn.Bind(wx.EVT_BUTTON,
                      lambda e: find_replace_dialog(name + ".__editor"))
        tb_sz.Add(find_btn, 0, wx.RIGHT, 2)

    if preview:
        sp = wx.SplitterWindow(root, style=wx.SP_LIVE_UPDATE | wx.SP_3DSASH)
        try:
            sp.SetMinimumPaneSize(80)
        except Exception:
            pass
        rsz.Add(sp, 1, wx.EXPAND)
        left_panel = wx.Panel(sp)
        left_sz = wx.BoxSizer(wx.VERTICAL)
        left_panel.SetSizer(left_sz)
        right_panel = wx.Panel(sp)
        right_sz = wx.BoxSizer(wx.VERTICAL)
        right_panel.SetSizer(right_sz)

        editor = wx.TextCtrl(left_panel, value=value,
                             style=wx.TE_MULTILINE | wx.TE_PROCESS_TAB
                                   | wx.TE_BESTWRAP | wx.BORDER_NONE)
        left_sz.Add(editor, 1, wx.EXPAND)
        prev = _LinkHtmlWindow(right_panel)
        right_sz.Add(prev, 1, wx.EXPAND)
        sp.Initialize(left_panel)
        sp.SplitVertically(left_panel, right_panel, 320)
        _engine.widgets[name + ".__sp"] = sp
    else:
        editor = wx.TextCtrl(root, value=value,
                             style=wx.TE_MULTILINE | wx.TE_PROCESS_TAB
                                   | wx.TE_BESTWRAP)
        rsz.Add(editor, 1, wx.EXPAND)

    _engine.widgets[name + ".__editor"] = editor
    if preview:
        _engine.widgets[name + ".__preview"] = prev

    def _refresh(_evt=None):
        src = editor.GetValue()
        html = _md_to_html(src)
        # 'prev' is defined in this function's enclosing scope (only when the
        # preview pane was built). The old code used `'prev' in dir()`, which
        # inspects module-level names and is always False here, so the live
        # preview never updated. `locals()` checks the enclosing function's
        # locals instead.
        if preview and 'prev' in locals():
            prev.SetPage(_md_default_css() + html)
        if on_change:
            try:
                on_change(src)
            except Exception:
                traceback.print_exc()
    editor.Bind(wx.EVT_TEXT, _refresh)
    if value:
        _refresh()
    _engine.widgets[name] = root if not preview else sp
    _engine.widgets[name + ".__refresh"] = _refresh
    _apply_colors(root, fgcolor, bgcolor)
    return _add_widget(root, owner, proportion, expand, border, padx=padx, pady=pady)


def markdown_editor_get(name: str) -> str:
    editor = _engine.widgets.get(name + ".__editor")
    return editor.GetValue() if isinstance(editor, wx.TextCtrl) else ""


def markdown_editor_set(name: str, text: str) -> bool:
    editor = _engine.widgets.get(name + ".__editor")
    refresh = _engine.widgets.get(name + ".__refresh")
    if isinstance(editor, wx.TextCtrl):
        editor.SetValue(text)
        if refresh:
            refresh()
        return True
    return False


def markdown_editor_refresh(name: str) -> bool:
    refresh = _engine.widgets.get(name + ".__refresh")
    if refresh:
        refresh()
        return True
    return False


def markdown_editor_insert(name: str, snippet: str) -> bool:
    """Insert a markdown snippet at the cursor, wrapping the current selection."""
    editor = _engine.widgets.get(name + ".__editor")
    if not isinstance(editor, wx.TextCtrl):
        return False
    frm, to = editor.GetSelection()
    sel = editor.GetStringSelection()
    text = editor.GetValue()
    # decide wrap vs line insert
    if snippet.startswith("**") or snippet.startswith("*") or snippet.startswith("`") \
            or snippet.startswith("~~"):
        # wrap the current selection with the matching markdown marker
        markers = {"**bold**": "**", "*italic*": "*", "`code`": "`", "~~strike~~": "~~"}
        marker = markers.get(snippet, "")
        if marker:
            inner = sel or "text"
            new = marker + inner + marker
            editor.Replace(frm, to, new)
            editor.SetInsertionPoint(frm + len(marker))
            editor.SetSelection(frm + len(marker), frm + len(marker) + len(inner))
            return True
    new_text = text[:frm] + snippet + text[to:]
    editor.SetValue(new_text)
    editor.SetInsertionPoint(frm + len(snippet))
    return True


def markdown_editor_export_html(name: str, path: str,
                                full_page: bool = True) -> bool:
    src = markdown_editor_get(name)
    html = _md_to_html(src)
    if full_page:
        html = f"<!DOCTYPE html><html><head><meta charset='utf-8'>" \
               f"{_md_default_css()}</head><body>{html}</body></html>"
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(html)
        return True
    except Exception:
        return False


# ==============================================================================
# Image viewer (zoom / pan / fit)
# ==============================================================================

# ---- Off-screen image generation (callers never touch wx) ------------------

def _image_type_of(path: str, fmt: str = "") -> int:
    import os as _os
    ext = (fmt or _os.path.splitext(str(path))[1]).lower()
    return {".png": wx.BITMAP_TYPE_PNG, ".jpg": wx.BITMAP_TYPE_JPEG,
            ".jpeg": wx.BITMAP_TYPE_JPEG, ".bmp": wx.BITMAP_TYPE_BMP,
            ".gif": wx.BITMAP_TYPE_GIF, ".tif": wx.BITMAP_TYPE_TIF,
            ".tiff": wx.BITMAP_TYPE_TIF, ".xpm": wx.BITMAP_TYPE_XPM,
            }.get(ext, wx.BITMAP_TYPE_PNG)


def image_new(name: str, width: int, height: int, bg: str = "#ffffff") -> bool:
    """Create an off-screen drawing surface registered under `name`.

    Draw on it with image_line / image_rect / image_circle / image_text,
    then persist it with image_save(path) and release it with image_free().
    Coordinates are logical pixels (DPI-scaled automatically).
    """
    try:
        _engine.ensure_app()
        w, h = max(1, int(_scale(width))), max(1, int(_scale(height)))
        bmp = wx.Bitmap(w, h)
        dc = wx.MemoryDC(bmp)
        dc.SetBackground(wx.Brush(_wx_colour(bg)))
        dc.Clear()
        dc.SelectObject(wx.NullBitmap)
        _engine.images[name] = {"bmp": bmp, "w": int(width), "h": int(height)}
        return True
    except Exception:
        return False


def _image_dc_of(name: str):
    rec = _engine.images.get(name)
    if rec is None:
        return None, None
    try:
        return rec, wx.MemoryDC(rec["bmp"])
    except Exception:
        return None, None


def _image_done(dc) -> None:
    try:
        dc.SelectObject(wx.NullBitmap)
    except Exception:
        pass


def image_clear(name: str, color: str = "#ffffff") -> bool:
    rec, dc = _image_dc_of(name)
    if dc is None:
        return False
    try:
        dc.SetBackground(wx.Brush(_wx_colour(color)))
        dc.Clear()
    except Exception:
        pass
    _image_done(dc)
    return True


def image_line(name: str, x1: int, y1: int, x2: int, y2: int,
               color: str = "#000000", width: int = 1) -> bool:
    rec, dc = _image_dc_of(name)
    if dc is None:
        return False
    try:
        dc.SetPen(wx.Pen(_wx_colour(color), max(1, int(_scale(width)))))
        dc.DrawLine(int(_scale(x1)), int(_scale(y1)),
                    int(_scale(x2)), int(_scale(y2)))
    except Exception:
        pass
    _image_done(dc)
    return True


def image_rect(name: str, x: int, y: int, w: int, h: int,
               color: str = "#000000", fill: bool = False) -> bool:
    rec, dc = _image_dc_of(name)
    if dc is None:
        return False
    try:
        col = _wx_colour(color)
        dc.SetPen(wx.Pen(col))
        dc.SetBrush(wx.Brush(col) if fill else wx.Brush(wx.Colour(0, 0, 0, 0)))
        dc.DrawRectangle(int(_scale(x)), int(_scale(y)),
                         max(1, int(_scale(w))), max(1, int(_scale(h))))
    except Exception:
        pass
    _image_done(dc)
    return True


def image_circle(name: str, x: int, y: int, r: int,
                 color: str = "#000000", fill: bool = False) -> bool:
    rec, dc = _image_dc_of(name)
    if dc is None:
        return False
    try:
        col = _wx_colour(color)
        dc.SetPen(wx.Pen(col))
        dc.SetBrush(wx.Brush(col) if fill else wx.Brush(wx.Colour(0, 0, 0, 0)))
        dc.DrawCircle(int(_scale(x)), int(_scale(y)), max(1, int(_scale(r))))
    except Exception:
        pass
    _image_done(dc)
    return True


def image_text(name: str, x: int, y: int, text: str, color: str = "#000000",
               font_size: int = 12, bold: bool = False) -> bool:
    rec, dc = _image_dc_of(name)
    if dc is None:
        return False
    try:
        weight = wx.FONTWEIGHT_BOLD if bold else wx.FONTWEIGHT_NORMAL
        dc.SetFont(wx.Font(max(6, int(_scale(font_size))), wx.FONTFAMILY_SWISS,
                           wx.FONTSTYLE_NORMAL, weight))
        dc.SetTextForeground(_wx_colour(color))
        dc.DrawText(str(text), int(_scale(x)), int(_scale(y)))
    except Exception:
        pass
    _image_done(dc)
    return True


def image_save(name: str, path: str, fmt: str = "") -> bool:
    """Save a generated image to a file (type from the extension unless fmt
    is given, e.g. 'png'). Returns True on success."""
    rec = _engine.images.get(name)
    if rec is None:
        return False
    try:
        return bool(rec["bmp"].SaveFile(str(path), _image_type_of(path, fmt)))
    except Exception:
        return False


def image_free(name: str) -> bool:
    """Release a generated image (frees its bitmap)."""
    return _engine.images.pop(name, None) is not None


def image(name: str, owner: str = "", path: str = "",
          proportion: int = 0, expand: bool = False, border: int = 0,
          align: Optional[str] = None, scale: Optional[float] = None
          , padx=None, pady=None,
           fgcolor=None, bgcolor=None) -> Optional[wx.StaticBitmap]:
    """A simple static image."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    bmp = wx.NullBitmap
    if path and os.path.exists(path):
        bmp = wx.Bitmap(path, wx.BITMAP_TYPE_ANY)
        if scale and bmp.IsOk():
            img = bmp.ConvertToImage()
            if img.IsOk() and bmp.GetWidth() > 0 and bmp.GetHeight() > 0:
                img.Rescale(max(1, int(bmp.GetWidth() * scale)),
                            max(1, int(bmp.GetHeight() * scale)),
                            wx.IMAGE_QUALITY_HIGH)
                bmp = wx.Bitmap(img)
    w = wx.StaticBitmap(parent, bitmap=bmp)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, padx=padx, pady=pady)


def _viewer_image_from_path(path: str) -> wx.Image:
    """Decode an image file to a wx.Image, trying the platform-independent
    wx.Image loader first and the wx.Bitmap fallback second. Returns an
    invalid wx.Image (never raises) if the file is missing or undecodable."""
    if path and os.path.exists(path):
        try:
            img = wx.Image(path)
            if img.IsOk():
                return img
        except Exception:
            pass
        try:
            img = wx.Bitmap(path, wx.BITMAP_TYPE_ANY).ConvertToImage()
            if img.IsOk():
                return img
        except Exception:
            pass
    return wx.NullImage


def image_viewer(name: str, owner: str = "", path: str = "",
                 proportion: int = 1, expand: bool = True,
                 border: int = 0, padx=None, pady=None,
                  fgcolor=None, bgcolor=None) -> Optional[wx.lib.scrolledpanel.ScrolledPanel]:
    """A scrollable image viewer with mouse-wheel zoom and fit-to-window."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.lib.scrolledpanel.ScrolledPanel(parent)
    sz = wx.BoxSizer(wx.VERTICAL)
    p.SetSizer(sz)
    p.SetupScrolling(scroll_x=True, scroll_y=True)
    orig = _viewer_image_from_path(path)
    bmp = wx.Bitmap(orig) if orig.IsOk() else wx.NullBitmap
    img = wx.StaticBitmap(p, bitmap=bmp)
    sz.Add(img, 0, wx.ALIGN_CENTER)
    # A ScrolledPanel collapses to height 0 when placed (even with
    # proportion=1) in a scrolled parent whose other children overflow it,
    # so give the viewer an explicit, content-aware minimum height.
    _min_h = min(orig.GetHeight(), 300) if orig.IsOk() else 120
    p.SetMinSize((-1, max(80, _min_h)))
    _engine.widgets[name] = p
    _engine.widgets[name + ".__img"] = img
    _engine.widgets[name + ".__orig"] = orig
    _engine.widgets[name + ".__zoom"] = 1.0

    def _on_wheel(evt):
        rot = evt.GetWheelRotation()
        factor = 1.1 if rot > 0 else 1 / 1.1
        image_viewer_zoom(name, factor)
        evt.Skip()
    img.Bind(wx.EVT_MOUSEWHEEL, _on_wheel)
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


def image_viewer_load(name: str, path: str) -> bool:
    orig = _viewer_image_from_path(path)
    if not orig.IsOk():
        return False
    _engine.widgets[name + ".__orig"] = orig
    _engine.widgets[name + ".__zoom"] = 1.0
    img = _engine.widgets.get(name + ".__img")
    if isinstance(img, wx.StaticBitmap):
        img.SetBitmap(wx.Bitmap(orig))
        img.GetParent().Layout()
        return True
    return False


def image_viewer_zoom(name: str, factor: float) -> bool:
    orig = _engine.widgets.get(name + ".__orig")
    img = _engine.widgets.get(name + ".__img")
    if not (isinstance(orig, wx.Image) and orig.IsOk() and isinstance(img, wx.StaticBitmap)):
        return False
    zoom = _engine.widgets.get(name + ".__zoom", 1.0) * factor
    zoom = max(0.1, min(10.0, zoom))
    _engine.widgets[name + ".__zoom"] = zoom
    nw = max(1, int(orig.GetWidth() * zoom))
    nh = max(1, int(orig.GetHeight() * zoom))
    try:
        wi = wx.Image(orig)
        wi.Rescale(nw, nh, wx.IMAGE_QUALITY_HIGH)
        if not wi.IsOk():
            return False
        bmp = wx.Bitmap(wi)
        if not bmp.IsOk():
            return False
    except Exception:
        return False
    img.SetBitmap(bmp)
    img.GetParent().Layout()
    return True


def image_viewer_fit(name: str) -> bool:
    orig = _engine.widgets.get(name + ".__orig")
    img = _engine.widgets.get(name + ".__img")
    panel = _engine.widgets.get(name)
    if not (isinstance(orig, wx.Image) and orig.IsOk() and isinstance(img, wx.StaticBitmap)):
        return False
    avail = panel.GetClientSize()
    if avail.width <= 0 or avail.height <= 0:
        return False
    factor = min(avail.width / orig.GetWidth(), avail.height / orig.GetHeight())
    _engine.widgets[name + ".__zoom"] = factor
    try:
        wi = wx.Image(orig)
        wi.Rescale(max(1, int(orig.GetWidth() * factor)),
                   max(1, int(orig.GetHeight() * factor)),
                   wx.IMAGE_QUALITY_HIGH)
        if not wi.IsOk():
            return False
        bmp = wx.Bitmap(wi)
        if not bmp.IsOk():
            return False
    except Exception:
        return False
    img.SetBitmap(bmp)
    panel.Layout()
    return True


def image_viewer_zoom_to(name: str, zoom: float) -> bool:
    cur = _engine.widgets.get(name + ".__zoom", 1.0)
    if cur <= 0:
        cur = 1.0
    return image_viewer_zoom(name, zoom / cur)


# ==============================================================================
# Property grid
# ==============================================================================

def property_grid(name: str, owner: str = "",
                  proportion: int = 1, expand: bool = True,
                  border: int = 0, padx=None, pady=None,
                   fgcolor=None, bgcolor=None) -> Optional[Any]:
    """A property grid (label/value pairs grouped by category). Requires wx.propgrid."""
    if not _HAS_PROPGRID:
        return None
    parent = _engine.views.get(owner)
    if not parent:
        return None
    pg = _propgrid.PropertyGrid(parent,
                                style=_propgrid.PG_SPLITTER_AUTO_CENTER
                                      | _propgrid.PG_TOOLBAR)
    _engine.widgets[name] = pg
    _apply_colors(pg, fgcolor, bgcolor)
    return _add_widget(pg, owner, proportion, expand, border, padx=padx, pady=pady)


def property_grid_add(name: str, label: str, value: Any,
                      category: Optional[str] = None,
                      kind: str = "text",
                       choices: Optional[Sequence[str]] = None) -> Any:
    pg = _engine.widgets.get(name)
    if pg is None:
        return None
    try:
        if category:
            try:
                pg.Append(_propgrid.PropertyCategory(category))
            except Exception:
                pass
        if kind == "int":
            prop = _propgrid.IntProperty(label, label, int(value))
        elif kind == "float":
            prop = _propgrid.FloatProperty(label, label, float(value))
        elif kind == "bool":
            prop = _propgrid.BoolProperty(label, label, bool(value))
        elif kind == "choice" and choices:
            labels = list(choices)
            prop = _propgrid.EnumProperty(label, label, labels, list(range(len(labels))),
                                          int(value) if isinstance(value, int) else 0)
        elif kind == "color":
            prop = _propgrid.ColourProperty(label, label, _wx_colour(value))
        elif kind == "file":
            prop = _propgrid.FileProperty(label, label, str(value))
        elif kind == "font":
            f = value if isinstance(value, wx.Font) else _wx_font(value)
            prop = _propgrid.FontProperty(label, label, f)
        else:
            prop = _propgrid.StringProperty(label, label, str(value))
        return pg.Append(prop)
    except Exception:
        return None


def property_grid_get(name: str, label: str) -> Any:
    pg = _engine.widgets.get(name)
    if pg is None:
        return None
    try:
        p = pg.GetProperty(label)
        return p.GetValue() if p else None
    except Exception:
        return None


def property_grid_values(name: str) -> Dict[str, Any]:
    pg = _engine.widgets.get(name)
    if pg is None:
        return {}
    out = {}
    try:
        it = pg.GetIterator()
        while not it.AtEnd():
            p = it.GetProperty()
            if p:
                out[p.GetName()] = p.GetValue()
            it.Next()
    except Exception:
        pass
    return out


# ==============================================================================
# Animated image (GIF)
# ==============================================================================

def animated_image(name: str, owner: str, path: str = "",
                    proportion: int = 0, expand: bool = False,
                    border: int = 0, play: bool = True, padx=None, pady=None,
                     fgcolor=None, bgcolor=None) -> Optional[Any]:
    """Display and play an animated GIF (or other wx-supported animation).

    Only GIF/ANI have wx animation handlers: for any other file (PNG, JPEG,
    ...) this falls back to a static image instead of building an
    AnimationCtrl from an invalid animation."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    ani = wx.adv.Animation()
    loaded = False
    if path and os.path.exists(path):
        try:
            loaded = bool(ani.LoadFile(path)) and ani.IsOk()
        except Exception:
            loaded = False
    if loaded:
        w = wx.adv.AnimationCtrl(parent, anim=ani)
        if play:
            w.Play()
    else:
        img = _viewer_image_from_path(path)
        w = wx.StaticBitmap(parent,
                            bitmap=wx.Bitmap(img) if img.IsOk() else wx.NullBitmap)
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, padx=padx, pady=pady)


def animated_image_load(name: str, path: str, play: bool = True) -> bool:
    w = _engine.widgets.get(name)
    if w is None:
        return False
    if not isinstance(w, wx.adv.AnimationCtrl):
        return image_viewer_load(name, path) if hasattr(_engine.widgets.get(name), "SetBitmap") else False
    ani = wx.adv.Animation()
    try:
        if not (ani.LoadFile(path) and ani.IsOk()):
            return False
        w.SetAnimation(ani)
        if play:
            w.Play()
        return True
    except Exception:
        return False


# ==============================================================================
# Canvas / drawing
# ==============================================================================
# A buffered-paint drawing surface, ported from pybasic_gui's _PyLuaCanvas.
# The widget keeps a list of draw commands and replays them on each paint so
# the image survives window resize / unhide. canvas_* helpers append to this
# list (and force a repaint); canvas_clear empties it.

class _Canvas(wx.Panel):
    """A double-buffered drawing panel that replays a command list on paint."""

    def __init__(self, parent, size=(200, 200), bg="#ffffff"):
        super().__init__(parent, style=wx.BORDER_NONE)
        try:
            self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        except Exception:
            pass
        try:
            self.SetBackgroundColour(_wx_colour(bg))
        except Exception:
            pass
        self.SetInitialSize(size)
        self._cmds: List[Tuple] = []
        self._font = wx.Font(_scale(12), wx.FONTFAMILY_DEFAULT,
                             wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL)
        self._line_width = 1
        self._click_cb = None
        self._move_cb = None
        self._rclick_cb = None
        self._dclick_cb = None
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_LEFT_DOWN, self._on_click)
        self.Bind(wx.EVT_MOTION, self._on_move)
        self.Bind(wx.EVT_RIGHT_DOWN, self._on_rclick)
        self.Bind(wx.EVT_LEFT_DCLICK, self._on_dclick)

    def _on_paint(self, _evt):
        dc = wx.AutoBufferedPaintDC(self)
        try:
            bg = self.GetBackgroundColour()
            dc.SetBackground(wx.Brush(bg))
            dc.Clear()
        except Exception:
            pass
        for cmd in self._cmds:
            try:
                self._exec(dc, cmd)
            except Exception:
                traceback.print_exc()

    def _exec(self, dc, cmd):
        op = cmd[0]
        if op == "line":
            _, x1, y1, x2, y2, color, width = cmd
            dc.SetPen(wx.Pen(_wx_colour(color), _scale(width)))
            dc.DrawLine(_scale(x1), _scale(y1), _scale(x2), _scale(y2))
        elif op == "rect":
            _, x, y, w, h, color, filled = cmd
            dc.SetPen(wx.Pen(_wx_colour(color)))
            dc.SetBrush(wx.Brush(_wx_colour(color)) if filled else wx.TRANSPARENT_BRUSH)
            dc.DrawRectangle(_scale(x), _scale(y), _scale(w), _scale(h))
        elif op == "circle":
            _, x, y, r, color, filled = cmd
            r = _scale(r)
            dc.SetPen(wx.Pen(_wx_colour(color)))
            dc.SetBrush(wx.Brush(_wx_colour(color)) if filled else wx.TRANSPARENT_BRUSH)
            dc.DrawCircle(_scale(x), _scale(y), r)
        elif op == "text":
            _, x, y, s, color = cmd
            dc.SetTextForeground(_wx_colour(color))
            dc.SetFont(self._font)
            dc.DrawText(s, _scale(x), _scale(y))
        elif op == "image":
            _, x, y, bmp = cmd
            if isinstance(bmp, wx.Bitmap) and bmp.IsOk():
                dc.DrawBitmap(bmp, _scale(x), _scale(y), True)
        elif op == "polygon":
            _, pts, color, filled = cmd
            dc.SetPen(wx.Pen(_wx_colour(color)))
            dc.SetBrush(wx.Brush(_wx_colour(color)) if filled else wx.TRANSPARENT_BRUSH)
            scaled = [wx.Point(_scale(p[0]), _scale(p[1])) for p in pts]
            dc.DrawPolygon(scaled)
        elif op == "clear":
            _, color = cmd
            dc.SetBackground(wx.Brush(_wx_colour(color)))
            dc.Clear()

    def _on_click(self, evt):
        if self._click_cb:
            _safe_callback(self._click_cb, self, evt.GetX(), evt.GetY())
        evt.Skip()

    def _on_move(self, evt):
        if self._move_cb:
            _safe_callback(self._move_cb, self, evt.GetX(), evt.GetY())
        evt.Skip()

    def _on_rclick(self, evt):
        if self._rclick_cb:
            _safe_callback(self._rclick_cb, self, evt.GetX(), evt.GetY())
        evt.Skip()

    def _on_dclick(self, evt):
        if self._dclick_cb:
            _safe_callback(self._dclick_cb, self, evt.GetX(), evt.GetY())
        evt.Skip()

    def add_cmd(self, cmd):
        self._cmds.append(cmd)
        self.Refresh()

    def set_cmds(self, cmds):
        self._cmds = list(cmds)
        self.Refresh()

    def clear_cmds(self, bg=None):
        self._cmds = [("clear", bg)] if bg else []
        self.Refresh()


def canvas(name: str, owner: str = "", width: int = 200, height: int = 200,
           bg: str = "#ffffff", proportion: int = 0, expand: bool = False,
           border: int = 0, align: Optional[str] = None, fixed: bool = False,
           padx=None, pady=None,
           on_click=None, on_move=None, on_right_click=None,
           on_double_click=None, fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """Create a drawing canvas (double-buffered wx.Panel) and register it.

    Draw with the canvas_* helpers (canvas_line, canvas_rect, canvas_circle,
    canvas_text, canvas_image, canvas_polygon, canvas_clear, canvas_font).
    Commands are replayed on every paint, so the picture survives resize.
    """
    parent = _engine.views.get(owner)
    if not parent:
        return None
    w = _Canvas(parent, size=(_scale(width), _scale(height)), bg=bg)
    if on_click:
        w._click_cb = on_click
    if on_move:
        w._move_cb = on_move
    if on_right_click:
        w._rclick_cb = on_right_click
    if on_double_click:
        w._dclick_cb = on_double_click
    _engine.widgets[name] = w
    _apply_colors(w, fgcolor, bgcolor)
    return _add_widget(w, owner, proportion, expand, border, align, fixed,
                      padx=padx, pady=pady)


def _canvas_of(name: str) -> Optional[_Canvas]:
    w = _engine.widgets.get(name)
    return w if isinstance(w, _Canvas) else None


def canvas_clear(name: str, color: str = "#ffffff") -> bool:
    w = _canvas_of(name)
    if w is None:
        return False
    w.clear_cmds(color)
    return True


def canvas_line(name: str, x1: int, y1: int, x2: int, y2: int,
                color: str = "#000000", width: int = 1) -> bool:
    w = _canvas_of(name)
    if w is None:
        return False
    w.add_cmd(("line", x1, y1, x2, y2, color, width))
    return True


def canvas_rect(name: str, x: int, y: int, w: int, h: int,
                color: str = "#000000", fill: bool = False) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv.add_cmd(("rect", x, y, w, h, color, fill))
    return True


canvas_rect_outline = canvas_rect  # alias matching pybasic_gui naming


def canvas_circle(name: str, x: int, y: int, r: int,
                  color: str = "#000000", fill: bool = False) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv.add_cmd(("circle", x, y, r, color, fill))
    return True


canvas_circle_outline = canvas_circle


def canvas_text(name: str, x: int, y: int, text: str,
                color: str = "#000000") -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv.add_cmd(("text", x, y, text, color))
    return True


def canvas_image(name: str, x: int, y: int, filepath: str) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    try:
        img = wx.Image(filepath, wx.BITMAP_TYPE_ANY)
        if not img.IsOk():
            return False
        cv.add_cmd(("image", x, y, wx.Bitmap(img)))
        return True
    except Exception:
        return False


def canvas_polygon(name: str, points: Sequence[Tuple[int, int]],
                   color: str = "#000000", fill: bool = True) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv.add_cmd(("polygon", list(points), color, fill))
    return True


def canvas_font(name: str, face: str = "Consolas", size: int = 12) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    try:
        cv._font = wx.Font(_scale(size), wx.FONTFAMILY_DEFAULT,
                           wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL,
                           faceName=face)
        cv.Refresh()
        return True
    except Exception:
        return False


def canvas_on_click(name: str, callback: Callable) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv._click_cb = callback
    return True


def canvas_on_move(name: str, callback: Callable) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv._move_cb = callback
    return True


def canvas_on_right_click(name: str, callback: Callable) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv._rclick_cb = callback
    return True


def canvas_on_double_click(name: str, callback: Callable) -> bool:
    cv = _canvas_of(name)
    if cv is None:
        return False
    cv._dclick_cb = callback
    return True


# ==============================================================================
# Banner / hero text
# ==============================================================================

def banner(name: str, owner: str, title: str, subtitle: str = "",
           bg: str = "#1e293b", fg: str = "#ffffff",
           proportion: int = 0, expand: bool = True,
           border: int = 0, padx=None, pady=None,
            fgcolor=None, bgcolor=None) -> Optional[wx.Panel]:
    """A colored banner with a large title and optional subtitle."""
    parent = _engine.views.get(owner)
    if not parent:
        return None
    p = wx.Panel(parent)
    p.SetBackgroundColour(_wx_colour(bg))
    sz = wx.BoxSizer(wx.VERTICAL)
    p.SetSizer(sz)
    title_lbl = wx.StaticText(p, label=title)
    title_lbl.SetForegroundColour(_wx_colour(fg))
    f = title_lbl.GetFont()
    f.SetPointSize(max(14, f.GetPointSize() + 4))
    f.SetWeight(wx.FONTWEIGHT_BOLD)
    title_lbl.SetFont(f)
    sz.Add(title_lbl, 0, wx.ALL, 10)
    if subtitle:
        sub_lbl = wx.StaticText(p, label=subtitle)
        sub_lbl.SetForegroundColour(_wx_colour(fg))
        f2 = sub_lbl.GetFont()
        f2.SetPointSize(max(10, f2.GetPointSize()))
        sub_lbl.SetFont(f2)
        sz.Add(sub_lbl, 0, wx.LEFT | wx.BOTTOM, 10)
    _engine.widgets[name] = p
    _apply_colors(p, fgcolor, bgcolor)
    return _add_widget(p, owner, proportion, expand, border, padx=padx, pady=pady)


# ==============================================================================
# Universal property system
# ==============================================================================

def _set_prop_safe(w: Any, prop: str, value: Any) -> bool:
    p = prop.lower()
    try:
        if p in ("fgcolor", "fg", "color", "foreground"):
            w.SetForegroundColour(_wx_colour(value))
            return True
        if p in ("bgcolor", "bg", "background"):
            w.SetBackgroundColour(_wx_colour(value))
            return True
        # type-specific first
        if isinstance(w, wx.html.HtmlWindow):
            if p in ("html", "page", "text", "content"):
                w.SetPage(str(value))
                return True
        if isinstance(w, wx.adv.GenericCalendarCtrl if hasattr(wx.adv, "GenericCalendarCtrl") else wx.adv.CalendarCtrl):
            if p in ("date", "value"):
                w.SetDate(_parse_date(value))
                return True
        if isinstance(w, wx.adv.DatePickerCtrl):
            if p in ("date", "value"):
                w.SetValue(_parse_date(value))
                return True
        if isinstance(w, wx.adv.TimePickerCtrl):
            if p in ("time", "value"):
                _name = _name_of(w)
                if _name:
                    return timepicker_set(_name, value)
                return True
        if isinstance(w, wx.ColourPickerCtrl):
            if p in ("color", "colour", "value"):
                w.SetColour(_wx_colour(value))
                return True
        if isinstance(w, wx.FontPickerCtrl):
            if p in ("font", "value"):
                w.SetSelectedFont(_wx_font(value))
                return True
        if isinstance(w, (wx.FilePickerCtrl, wx.DirPickerCtrl)):
            if p in ("path", "value"):
                w.SetPath(str(value))
                return True
        if isinstance(w, wx.Gauge):
            if p in ("value",):
                w.SetValue(int(value)); return True
            if p in ("range", "max", "max_val"):
                w.SetRange(int(value)); return True
            if p == "pulse":
                w.Pulse(); return True
        if isinstance(w, wx.Slider):
            if p in ("value",):
                w.SetValue(int(value)); return True
            if p in ("range",):
                w.SetRange(int(value) if not isinstance(value, tuple) else value)
                return True
            if p in ("min",):
                w.SetMin(int(value)); return True
            if p in ("max",):
                w.SetMax(int(value)); return True
        if isinstance(w, wx.SpinCtrl):
            if p in ("value",):
                w.SetValue(int(value)); return True
            if p in ("min",):
                w.SetMin(int(value)); return True
            if p in ("max",):
                w.SetMax(int(value)); return True
        if isinstance(w, wx.ToggleButton) and p in ("value", "checked", "value_bool"):
            w.SetValue(bool(value))
            _nm = _name_of(w)
            _apply = _engine.widgets.get(_nm + ".__apply") if _nm else None
            if _apply is not None:
                _apply(bool(value))
            return True
        if isinstance(w, wx.grid.Grid):
            if p == "cell" and isinstance(value, (tuple, list)) and len(value) == 3:
                w.SetCellValue(int(value[0]), int(value[1]), str(value[2])); return True
            if p in ("selection", "selected") and isinstance(value, (tuple, list)) and len(value) == 2:
                w.SetGridCursor(int(value[0]), int(value[1])); return True
            if p == "editable":
                w.EnableEditing(bool(value)); return True
            if p == "readonly":
                w.EnableEditing(not bool(value)); return True
        if isinstance(w, wx.ListCtrl):
            if p == "column_width" and isinstance(value, (tuple, list)):
                w.SetColumnWidth(int(value[0]), int(value[1])); return True

        # generic properties
        if p in ("text", "label", "caption", "title"):
            if isinstance(w, wx.ToggleButton):
                w.SetLabel(str(value))
            elif hasattr(w, "SetLabelText"):
                w.SetLabelText(str(value))
            elif hasattr(w, "SetLabel"):
                w.SetLabel(str(value))
            elif hasattr(w, "SetTitle"):
                w.SetTitle(str(value))
        elif p in ("value", "text_value"):
            if hasattr(w, "SetValue"):
                w.SetValue(value)
            elif hasattr(w, "SetPath"):
                w.SetPath(str(value))
            elif hasattr(w, "SetPage"):
                w.SetPage(str(value))
            else:
                return False
        elif p in ("checked", "is_checked", "value_bool"):
            if hasattr(w, "SetValue"):
                w.SetValue(bool(value))
        elif p in ("selection", "selected"):
            if isinstance(value, int):
                if hasattr(w, "SetSelection"):
                    w.SetSelection(value)
            else:
                if hasattr(w, "SetStringSelection"):
                    w.SetStringSelection(str(value))
        elif p == "items" and hasattr(w, "SetItems"):
            w.SetItems([str(x) for x in value])
        elif p == "enabled":
            w.Enable(bool(value))
        elif p in ("visible", "shown"):
            w.Show(bool(value))
        elif p == "tooltip":
            try:
                w.SetToolTip(str(value))
            except Exception:
                pass
        elif p in ("color", "foreground", "fg") and hasattr(w, "SetForegroundColour"):
            w.SetForegroundColour(_wx_colour(value))
        elif p in ("bg_color", "background", "bg") and hasattr(w, "SetBackgroundColour"):
            w.SetBackgroundColour(_wx_colour(value))
        elif p == "font" and hasattr(w, "SetFont"):
            w.SetFont(_wx_font(value))
        elif p == "font_size" and hasattr(w, "GetFont"):
            f = w.GetFont()
            f.SetPointSize(int(value))
            w.SetFont(f)
        elif p == "bold" and hasattr(w, "GetFont"):
            f = w.GetFont()
            f.SetWeight(wx.FONTWEIGHT_BOLD if value else wx.FONTWEIGHT_NORMAL)
            w.SetFont(f)
        elif p == "italic" and hasattr(w, "GetFont"):
            f = w.GetFont()
            f.SetStyle(wx.FONTSTYLE_ITALIC if value else wx.FONTSTYLE_NORMAL)
            w.SetFont(f)
        elif p == "range" and hasattr(w, "SetRange"):
            w.SetRange(int(value))
        elif p == "min" and hasattr(w, "SetMin"):
            w.SetMin(int(value))
        elif p == "max" and hasattr(w, "SetMax"):
            w.SetMax(int(value))
        elif p == "focus" and hasattr(w, "SetFocus"):
            w.SetFocus()
        elif p == "editable":
            if hasattr(w, "SetEditable"):
                w.SetEditable(bool(value))
            elif hasattr(w, "EnableEditing"):
                w.EnableEditing(bool(value))
        elif p == "readonly":
            if hasattr(w, "SetEditable"):
                w.SetEditable(not bool(value))
            elif hasattr(w, "SetReadOnly"):
                w.SetReadOnly(bool(value))
        elif p in ("min_size",) and hasattr(w, "SetMinSize"):
            w.SetMinSize(value)
        elif p in ("max_size",) and hasattr(w, "SetMaxSize"):
            w.SetMaxSize(value)
        elif p == "size" and hasattr(w, "SetSize"):
            w.SetSize(value)
        elif p == "position" and hasattr(w, "SetPosition"):
            w.SetPosition(value)
        elif p in ("hint", "placeholder") and hasattr(w, "SetHint"):
            w.SetHint(str(value))
        elif p == "help_text" and hasattr(w, "SetHelpText"):
            w.SetHelpText(str(value))
        else:
            # last-ditch: try a Set<Prop> method, else attribute set
            setter = "Set" + prop
            if hasattr(w, setter):
                getattr(w, setter)(value)
            else:
                setattr(w, prop, value)
        return True
    except Exception as e:
        print(f"[yabgui] set_prop error on '{prop}': {e}")
        return False


def _name_of(w: Any) -> str:
    for n, obj in _engine.widgets.items():
        if obj is w:
            return n
    return ""


def set_prop(name: str, prop: str, value: Any) -> bool:
    # widget-specific dispatch first
    if name in _engine.widgets and prop.lower() in ("markdown", "src"):
        w = _engine.widgets[name]
        if isinstance(w, wx.html.HtmlWindow):
            return markdown_viewer_set(name, value)
        editor = _engine.widgets.get(name + ".__editor")
        if isinstance(editor, wx.TextCtrl):
            return markdown_editor_set(name, value)
    if name in _engine.widgets and prop.lower() == "html":
        return htmlview_set(name, value) if isinstance(_engine.widgets.get(name), wx.html.HtmlWindow) else False
    if name in _engine.widgets and prop.lower() in ("path",) and isinstance(_engine.widgets.get(name), (wx.FilePickerCtrl, wx.DirPickerCtrl)):
        _engine.widgets[name].SetPath(str(value)); return True
    if name in _engine.widgets and prop.lower() in ("date",) and isinstance(_engine.widgets.get(name), wx.adv.DatePickerCtrl):
        return datepicker_set(name, value)
    if name in _engine.widgets and prop.lower() in ("time",) and isinstance(_engine.widgets.get(name), wx.adv.TimePickerCtrl):
        return timepicker_set(name, value)
    if name in _engine.widgets and prop.lower() in ("image", "bitmap", "path") and isinstance(_engine.widgets.get(name), wx.StaticBitmap):
        bmp = wx.Bitmap(str(value), wx.BITMAP_TYPE_ANY) if str(value) and os.path.exists(str(value)) else wx.NullBitmap
        _engine.widgets[name].SetBitmap(bmp); return True
    if name in _engine.widgets and prop.lower() in ("zoom",) and name + ".__img" in _engine.widgets:
        return image_viewer_zoom_to(name, float(value))

    w = _engine.widgets.get(name)
    if w is None and name in _engine.frames:
        return window_set(name, prop, value)
    if w is None:
        return False
    return _set_prop_safe(w, prop, value)


def set_props(name: str, **kwargs: Any) -> bool:
    ok = True
    for k, v in kwargs.items():
        ok = set_prop(name, k, v) and ok
    return ok


def _get_prop_safe(w: Any, prop: str) -> Any:
    p = prop.lower()
    try:
        if isinstance(w, wx.html.HtmlWindow) and p in ("html", "content"):
            _name = _name_of(w)
            hist = _engine.html_history.get(_name, [])
            pos = _engine.html_history_pos.get(_name, 0)
            if hist and 0 <= pos < len(hist):
                return hist[pos]
            return ""
        if isinstance(w, wx.ColourPickerCtrl) and p in ("color", "colour", "value"):
            return w.GetColour().GetAsString(wx.C2S_HTML_SYNTAX)
        if isinstance(w, wx.FontPickerCtrl) and p in ("font", "value"):
            return w.GetSelectedFont()
        if isinstance(w, (wx.FilePickerCtrl, wx.DirPickerCtrl)) and p in ("path", "value"):
            return w.GetPath()
        if isinstance(w, wx.adv.DatePickerCtrl) and p in ("date", "value"):
            return w.GetValue().Format("%Y-%m-%d")
        if isinstance(w, wx.adv.TimePickerCtrl) and p in ("time", "value"):
            return w.GetValue().FormatTime()
        if isinstance(w, wx.adv.CalendarCtrl) and p in ("date", "value"):
            return w.GetDate().Format("%Y-%m-%d")
        if isinstance(w, wx.Gauge) and p in ("value",):
            return w.GetValue()
        if isinstance(w, wx.Slider) and p in ("value",):
            return w.GetValue()
        if isinstance(w, wx.SpinCtrl) and p in ("value",):
            return w.GetValue()
        if isinstance(w, wx.grid.Grid):
            if p == "count":
                return (w.GetNumberRows(), w.GetNumberCols())
            if p in ("value", "text_value"):
                return w.GetCellValue(w.GetGridCursorRow(), w.GetGridCursorCol())
            if p in ("selection", "selected"):
                return (w.GetGridCursorRow(), w.GetGridCursorCol())

        if p in ("text", "label", "caption", "title"):
            if isinstance(w, wx.ToggleButton):
                return w.GetValue()
            if hasattr(w, "GetLabelText"):
                return w.GetLabelText()
            if hasattr(w, "GetLabel"):
                return w.GetLabel()
            if hasattr(w, "GetTitle"):
                return w.GetTitle()
        elif p in ("value", "text_value"):
            if hasattr(w, "GetValue"):
                return w.GetValue()
            if hasattr(w, "GetPath"):
                return w.GetPath()
        elif p in ("checked", "is_checked"):
            if hasattr(w, "GetValue"):
                return bool(w.GetValue())
        elif p in ("selection", "selected"):
            if hasattr(w, "GetStringSelection"):
                sel = w.GetStringSelection()
                if sel:
                    return sel
            if hasattr(w, "GetSelection"):
                return w.GetSelection()
        elif p in ("fgcolor", "fg", "color", "foreground"):
            return w.GetForegroundColour()
        elif p in ("bgcolor", "bg", "background"):
            return w.GetBackgroundColour()
        elif p == "enabled":
            return w.IsEnabled()
        elif p in ("visible", "shown"):
            return w.IsShown()
        elif p == "tooltip":
            tip = w.GetToolTip()
            return tip.GetTip() if tip else ""
        elif p in ("color", "foreground", "fg") and hasattr(w, "GetForegroundColour"):
            return w.GetForegroundColour()
        elif p in ("bg_color", "background", "bg") and hasattr(w, "GetBackgroundColour"):
            return w.GetBackgroundColour()
        elif p == "font" and hasattr(w, "GetFont"):
            return w.GetFont()
        elif p == "font_size" and hasattr(w, "GetFont"):
            return w.GetFont().GetPointSize()
        elif p == "items" and hasattr(w, "GetItems"):
            return list(w.GetItems())
        elif p in ("count",):
            if hasattr(w, "GetCount"):
                return w.GetCount()
            if hasattr(w, "GetItemCount"):
                return w.GetItemCount()
    except Exception:
        pass
    return None


def get_prop(name: str, prop: str) -> Any:
    # PATCHED: rating-aware get_prop — resolve rating's 'value' from storage.
    try:
        if str(prop).lower() == 'value' and (name + '.__val') in _engine.widgets:
            return _engine.widgets[name + '.__val']
    except Exception:
        pass
    if name in _engine.frames:
        return window_get(name, prop)
    if name in _engine.widgets and prop.lower() == "markdown":
        w = _engine.widgets[name]
        if isinstance(w, wx.html.HtmlWindow):
            return markdown_viewer_get(name)
        editor = _engine.widgets.get(name + ".__editor")
        if isinstance(editor, wx.TextCtrl):
            return markdown_editor_get(name)
    if name in _engine.widgets and prop.lower() == "path" and isinstance(_engine.widgets.get(name), (wx.FilePickerCtrl, wx.DirPickerCtrl)):
        return _engine.widgets[name].GetPath()
    if name in _engine.widgets and prop.lower() == "color" and isinstance(_engine.widgets.get(name), wx.ColourPickerCtrl):
        return colorpicker_value(name)
    w = _engine.widgets.get(name)
    if w is None:
        return None
    return _get_prop_safe(w, prop)


def get_props(name: str, *props: str) -> Dict[str, Any]:
    return {p: get_prop(name, p) for p in props}


def widget_get(name: str) -> Any:
    """Return the underlying wx object for a named widget."""
    return _engine.widgets.get(name)


def widget_set_value(name: str, value: Any) -> bool:
    return set_prop(name, "value", value)


def widget_get_value(name: str) -> Any:
    return get_prop(name, "value")


def widget_enable(name: str, enabled: bool = True) -> bool:
    return set_prop(name, "enabled", enabled)


def widget_show(name: str, shown: bool = True) -> bool:
    return set_prop(name, "visible", shown)


def widget_focus(name: str) -> bool:
    return set_prop(name, "focus", True)


def widget_destroy(name: str) -> bool:
    w = _engine.widgets.pop(name, None)
    if w is None:
        return False
    if _engine.views.get(name) is w:
        _engine.views.pop(name, None)
    if _engine.sizers.get(name) is w:
        _engine.sizers.pop(name, None)
    try:
        w.Destroy()
    except Exception:
        pass
    return True


# ==============================================================================
# Data binding & validation
# ==============================================================================

def bind_value(widget_name: str, variable: Dict[str, Any], key: str,
               event: str = "textchange") -> None:
    """Two-way bind a widget's value to a dict key."""
    w = _engine.widgets.get(widget_name)
    if w is None:
        return

    def _to_widget(value):
        _set_prop_safe(w, "value", value)

    def _to_var(evt):
        variable[key] = _get_prop_safe(w, "value")

    evt = EVENT_MAP.get(event.lower())
    if evt is not None:
        try:
            w.Bind(evt, _to_var)
        except Exception:
            pass
    variable[key] = _get_prop_safe(w, "value")
    variable[f"__to_widget__{key}"] = _to_widget


def sync_to_widget(variable: Dict[str, Any], key: str) -> None:
    """Push variable[key] back to the bound widget."""
    fn = variable.get(f"__to_widget__{key}")
    if fn:
        fn(variable.get(key))


def read_form(*widget_names: str) -> Dict[str, Any]:
    """Return {widget_name: value} for the given widgets."""
    return {n: get_prop(n, "value") for n in widget_names}


def write_form(values: Dict[str, Any]) -> bool:
    """Apply a {widget_name: value} mapping."""
    ok = True
    for name, val in values.items():
        ok = set_prop(name, "value", val) and ok
    return ok


def validate(*checks: Tuple[str, Callable[[Any], bool], str]) -> Tuple[bool, List[str]]:
    """Validate widget values. checks = [(widget, predicate, error_msg), ...]."""
    errors = []
    for widget, predicate, msg in checks:
        val = get_prop(widget, "value")
        try:
            ok = predicate(val)
        except Exception:
            ok = False
        if not ok:
            errors.append(msg)
            # mark the offending widget visually
            try:
                _engine.widgets[widget].SetBackgroundColour(_wx_colour("#fee2e2"))
                _engine.widgets[widget].Refresh()
            except Exception:
                pass
    return (len(errors) == 0, errors)


def validators():
    """Return a dict of common validator callables for use with validate()."""
    import re as _re
    return {
        "required": lambda v: bool(v) and str(v).strip() != "",
        "email": lambda v: bool(_re.match(r'^[^@\s]+@[^@\s]+\.[^@\s]+$', str(v or ""))),
        "int": lambda v: _is_int(v),
        "float": lambda v: _is_float(v),
        "nonneg": lambda v: _is_float(v) and float(v) >= 0,
        "url": lambda v: bool(_re.match(r'^https?://\S+$', str(v or ""))),
        "min_len": lambda n: (lambda v: len(str(v or "")) >= n),
        "max_len": lambda n: (lambda v: len(str(v or "")) <= n),
    }


def _is_int(v) -> bool:
    try:
        int(v); return True
    except (ValueError, TypeError):
        return False


def _is_float(v) -> bool:
    try:
        float(v); return True
    except (ValueError, TypeError):
        return False


# ==============================================================================
# Events
# ==============================================================================

class _PayloadEvent(wx.PyEvent):
    """A custom event carrying an arbitrary Python payload."""

    _etype = wx.NewEventType()

    def __init__(self, payload: Any = None) -> None:
        super().__init__()
        self.SetEventType(self._etype)
        self.payload = payload

    def Clone(self) -> "_PayloadEvent":  # noqa: N802 - wx naming
        return _PayloadEvent(self.payload)


# Register the custom event binder under 'user'
EVENT_MAP["user"] = wx.PyEventBinder(_PayloadEvent._etype, 1)


def bind(name: str, event_name: str, handler: Callable[..., None],
         id: Optional[int] = None) -> bool:
    evt = EVENT_MAP.get(event_name.lower())
    if evt is None:
        print(f"[yabgui] unknown event: {event_name}")
        return False
    target = _engine.widgets.get(name) or _engine.frames.get(name) \
        or _engine.views.get(name)
    if target is None:
        return False
    try:
        wrapped = _wrap_cb(handler)
        if id is not None:
            target.Bind(evt, wrapped, id=id)
        else:
            target.Bind(evt, wrapped)
        return True
    except Exception as e:
        print(f"[yabgui] bind error: {e}")
        return False


def unbind(name: str, event_name: str) -> bool:
    evt = EVENT_MAP.get(event_name.lower())
    target = _engine.widgets.get(name) or _engine.frames.get(name) \
        or _engine.views.get(name)
    if target is None or evt is None:
        return False
    try:
        target.Unbind(evt)
        return True
    except Exception:
        return False


def emit(name: str, payload: Any = None) -> bool:
    """Fire the custom 'user' event on a widget (thread-safe via wx.PostEvent)."""
    w = _engine.widgets.get(name) or _engine.frames.get(name) \
        or _engine.views.get(name)
    if w is None:
        return False
    try:
        wx.PostEvent(w, _PayloadEvent(payload))
        return True
    except Exception:
        return False


def on(name: str, handler: Callable[..., None]) -> bool:
    """Shortcut: bind the custom 'user' event on a widget."""
    return bind(name, "user", handler)


def block_events(name: str) -> None:
    """Temporarily stop a widget from firing events (use with restore_events)."""
    w = _engine.widgets.get(name) or _engine.views.get(name) \
        or _engine.frames.get(name)
    if w is not None and hasattr(w, "SetEvtHandlerEnabled"):
        w.SetEvtHandlerEnabled(False)


def restore_events(name: str) -> None:
    w = _engine.widgets.get(name) or _engine.views.get(name) \
        or _engine.frames.get(name)
    if w is not None and hasattr(w, "SetEvtHandlerEnabled"):
        w.SetEvtHandlerEnabled(True)


# ==============================================================================
# Dialogs
# ==============================================================================

def alert(message: str, title: str = "Alert", alert_type: str = "info") -> int:
    styles = {
        "info": wx.OK | wx.ICON_INFORMATION,
        "warning": wx.OK | wx.ICON_WARNING,
        "error": wx.OK | wx.ICON_ERROR,
        "question": wx.YES_NO | wx.ICON_QUESTION,
        "okcancel": wx.OK | wx.CANCEL | wx.ICON_QUESTION,
    }
    return wx.MessageBox(message, title, styles.get(alert_type, wx.OK | wx.ICON_INFORMATION))


def confirm(message: str, title: str = "Confirm") -> bool:
    return wx.MessageBox(message, title, wx.YES_NO | wx.ICON_QUESTION) == wx.YES


def yes_no_cancel(message: str, title: str = "Confirm",
                  default: str = "yes") -> str:
    """Three-way question dialog. Returns 'yes', 'no' or 'cancel'."""
    flags = wx.YES_NO | wx.CANCEL | wx.ICON_QUESTION
    if default == "no":
        flags |= wx.NO_DEFAULT
    elif default == "cancel":
        flags |= wx.CANCEL_DEFAULT
    res = wx.MessageBox(message, title, flags)
    if res == wx.YES:
        return "yes"
    if res == wx.NO:
        return "no"
    return "cancel"


def ask_yes_no_cancel(message: str, title: str = "Confirm",
                      default: str = "yes") -> str:
    """Alias for yes_no_cancel (kept for discoverability)."""
    return yes_no_cancel(message, title, default)


def ask_ok_cancel(message: str, title: str = "Confirm") -> int:
    return wx.MessageBox(message, title, wx.OK | wx.CANCEL | wx.ICON_QUESTION)


def ask_color(title: str = "Choose Colour", initial: str = "#000000",
              owner: Optional[str] = None) -> Optional[str]:
    """Native colour chooser returning a hex string (or None on cancel)."""
    col = color_dialog(title, initial, owner)
    if col is None:
        return None
    try:
        return col.GetAsString(wx.C2S_HTML_SYNTAX).lower()
    except Exception:
        return None


def ask_font(face: str = "", size: int = 12,
             owner: Optional[str] = None) -> Optional[Tuple[str, int]]:
    """Native font chooser returning (face, point_size) (or None on cancel)."""
    initial = None
    if face:
        try:
            initial = wx.Font(int(size), wx.FONTFAMILY_DEFAULT,
                              wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL,
                              faceName=face)
        except Exception:
            initial = None
    f = font_dialog("Choose Font", owner, initial=initial)
    if f is None:
        return None
    try:
        if not f.IsOk():
            return None
    except Exception:
        pass
    return (f.GetFaceName(), int(f.GetPointSize()))


def input_dialog(prompt: str, title: str = "Input", default_value: str = "",
                 owner: Optional[str] = None,
                 password: bool = False,
                 multiline: bool = False) -> Optional[str]:
    """Single-line (or password / multiline) text entry dialog."""
    fr = _get_frame_for(owner or "")
    style = wx.OK | wx.CANCEL
    if password:
        style |= wx.TE_PASSWORD
    if multiline:
        style |= wx.TE_MULTILINE
    dlg = wx.TextEntryDialog(fr, prompt, title, default_value, style=style)
    val = dlg.GetValue() if dlg.ShowModal() == wx.ID_OK else None
    dlg.Destroy()
    return val


def password_dialog(prompt: str = "Password:", title: str = "Password",
                     owner: Optional[str] = None) -> Optional[str]:
    return input_dialog(prompt, title, "", owner, password=True)


def number_dialog(prompt: str = "Enter a number:", title: str = "Number",
                  default: float = 0, min_val: float = -1e9,
                  max_val: float = 1e9,
                  owner: Optional[str] = None) -> Optional[float]:
    fr = _get_frame_for(owner or "")
    # wx.NumberEntryDialog(parent, message, prompt, caption, value, min, max)
    # -- 7 positional params (Phoenix rejects them as keywords). The middle
    # three are message (body), prompt (field label) and caption (window
    # title); yabgui exposes only body (`prompt`) and title, so the field
    # label slot is left empty.
    dlg = wx.NumberEntryDialog(fr, prompt, "", title,
                               int(default), int(min_val), int(max_val))
    val = dlg.GetValue() if dlg.ShowModal() == wx.ID_OK else None
    dlg.Destroy()
    return float(val) if val is not None else None


def choice_dialog(message: str, title: str = "Choose",
                  choices: Sequence[str] = (),
                  owner: Optional[str] = None) -> Optional[str]:
    """Pick one item from a list; returns the chosen string or None."""
    fr = _get_frame_for(owner or "")
    dlg = wx.SingleChoiceDialog(fr, message, title, list(choices))
    val = dlg.GetStringSelection() if dlg.ShowModal() == wx.ID_OK else None
    dlg.Destroy()
    return val


def multi_choice_dialog(message: str, title: str = "Choose",
                        choices: Sequence[str] = (),
                        owner: Optional[str] = None) -> List[str]:
    fr = _get_frame_for(owner or "")
    dlg = wx.MultiChoiceDialog(fr, message, title, list(choices))
    out: List[str] = []
    if dlg.ShowModal() == wx.ID_OK:
        sels = dlg.GetSelections()
        out = [choices[i] for i in sels if 0 <= i < len(choices)]
    dlg.Destroy()
    return out


def list_dialog(message: str, title: str, items: Sequence[str],
                owner: Optional[str] = None) -> Optional[str]:
    """Single-selection list picker (alias of choice_dialog)."""
    return choice_dialog(message, title, items, owner)


def read_text(path: str, encoding: str = "utf-8") -> Optional[str]:
    """Read a whole text file (None on any error). Replaces the usual
    open/read/close TRY block in BASIC programs."""
    try:
        f = open(path, "r", encoding=encoding, errors="replace")
        text = f.read()
        f.close()
        return text
    except Exception:
        return None


def write_text(path: str, text: str, encoding: str = "utf-8") -> bool:
    """Write a whole text file (False on any error)."""
    try:
        f = open(path, "w", encoding=encoding)
        f.write(text)
        f.close()
        return True
    except Exception:
        return False


def file_open_dialog(message: str = "Open File",
                     wildcard: str = "All files (*.*)|*.*",
                     default_dir: str = "", owner: Optional[str] = None,
                     multiple: bool = False
                     ) -> Union[Optional[str], List[str]]:
    """Open one file (or several if multiple=True -> list of paths)."""
    fr = _get_frame_for(owner or "")
    style = wx.FD_OPEN | wx.FD_FILE_MUST_EXIST
    if multiple:
        style |= wx.FD_MULTIPLE
    dlg = wx.FileDialog(fr, message, defaultDir=default_dir, wildcard=wildcard,
                        style=style)
    if dlg.ShowModal() == wx.ID_OK:
        if multiple:
            paths = dlg.GetPaths()
            dlg.Destroy()
            return list(paths)
        path = dlg.GetPath()
        dlg.Destroy()
        return path
    dlg.Destroy()
    return None


def file_save_dialog(message: str = "Save File",
                     wildcard: str = "All files (*.*)|*.*",
                     default_file: str = "", default_dir: str = "",
                     owner: Optional[str] = None) -> Optional[str]:
    fr = _get_frame_for(owner or "")
    dlg = wx.FileDialog(fr, message, defaultDir=default_dir,
                        defaultFile=default_file, wildcard=wildcard,
                        style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT)
    path = dlg.GetPath() if dlg.ShowModal() == wx.ID_OK else None
    dlg.Destroy()
    if not path:
        return None
    return path


def dir_dialog(message: str = "Choose Folder", default_dir: str = "",
               owner: Optional[str] = None,
               new_dir_button: bool = True) -> Optional[str]:
    fr = _get_frame_for(owner or "")
    style = wx.DD_DEFAULT_STYLE | wx.DD_DIR_MUST_EXIST
    if new_dir_button:
        style |= wx.DD_NEW_DIR_BUTTON
    dlg = wx.DirDialog(fr, message, defaultPath=default_dir, style=style)
    path = dlg.GetPath() if dlg.ShowModal() == wx.ID_OK else None
    dlg.Destroy()
    if not path:
        return None
    return path


def color_dialog(title: str = "Choose Colour", initial: Any = "#ffffff",
                 owner: Optional[str] = None,
                 alpha: bool = False) -> Optional[wx.Colour]:
    fr = _get_frame_for(owner or "")
    cd = wx.ColourData()
    cd.SetColour(_wx_colour(initial))
    if alpha:
        try:
            cd.SetChooseAlpha(True)
        except Exception:
            pass
    dlg = wx.ColourDialog(fr, cd)
    if dlg.ShowModal() == wx.ID_OK:
        col = dlg.GetColourData().GetColour()
        dlg.Destroy()
        return col
    dlg.Destroy()
    return None


def font_dialog(title: str = "Choose Font",
                owner: Optional[str] = None,
                initial: Optional[wx.Font] = None,
                colour: Optional[Any] = None) -> Optional[wx.Font]:
    fr = _get_frame_for(owner or "")
    fd = wx.FontData()
    if initial is not None:
        fd.SetInitialFont(_wx_font(initial))
    if colour is not None:
        fd.SetColour(_wx_colour(colour))
    dlg = wx.FontDialog(fr, fd)
    if dlg.ShowModal() == wx.ID_OK:
        font = dlg.GetFontData().GetChosenFont()
        dlg.Destroy()
        return font
    dlg.Destroy()
    return None


def progress_dialog(title: str = "Working", message: str = "",
                    max_value: int = 100,
                    owner: Optional[str] = None,
                    can_cancel: bool = False,
                    elapsed: bool = True,
                    estimated: bool = False) -> wx.ProgressDialog:
    fr = _get_frame_for(owner or "")
    style = wx.PD_APP_MODAL | wx.PD_AUTO_HIDE | wx.PD_SMOOTH
    if can_cancel:
        style |= wx.PD_CAN_ABORT
    if elapsed:
        style |= wx.PD_ELAPSED_TIME
    if estimated:
        style |= wx.PD_ESTIMATED_TIME
    return wx.ProgressDialog(title, message, maximum=max_value,
                             parent=fr, style=style)


def progress_dialog_update(dlg: wx.ProgressDialog, value: int,
                           message: str = "") -> bool:
    """Returns False if the user clicked Cancel."""
    cont, skip = dlg.Update(value, message)
    return cont


def modal_dialog(title: str = "Dialog", size: Tuple[int, int] = (400, 300),
                 builder: Optional[Callable[[str], None]] = None,
                 owner: Optional[str] = None,
                 buttons: Sequence[Tuple[str, str]] = (("ok", "OK"), ("cancel", "Cancel")),
                 default_button: str = "ok"
                 ) -> str:
    """Create a modal dialog with its own view name.

    `builder(view_name)` is called so the caller can add children to the body.
    `buttons` is a list of (id, label) pairs rendered left-to-right at the
    bottom. Returns the id of the button that closed the dialog (or 'cancel').
    """
    fr = _get_frame_for(owner or "")
    name = f"__modal_{int(time.time() * 1000)}"
    dlg = wx.Dialog(fr, title=title, size=size,
                    style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
    panel = wx.Panel(dlg)
    content_sizer = wx.BoxSizer(wx.VERTICAL)
    panel.SetSizer(content_sizer)
    _engine.views[name] = panel
    _engine.sizers[name] = content_sizer

    # Let the builder populate the body first (top of the panel).
    if builder:
        try:
            builder(name)
        except Exception:
            traceback.print_exc()

    # Then build the button row at the bottom.
    bs = wx.BoxSizer(wx.HORIZONTAL)
    bs.AddStretchSpacer()
    ids: Dict[str, int] = {}
    for bid, label in buttons:
        wxid = (getattr(wx, "ID_" + bid.upper(), wx.ID_ANY) if bid.lower() in
                ("ok", "cancel", "yes", "no", "save", "apply", "close",
                 "help", "delete") else wx.NewIdRef())
        b = wx.Button(panel, wxid, label)
        ids[bid] = int(wxid)
        bs.Add(b, 0, wx.ALL, 5)
        if bid == default_button:
            b.SetDefault()
        # pressing the button ends the dialog with its id
        def _end(evt, _id=int(wxid)):
            dlg.EndModal(_id)
        b.Bind(wx.EVT_BUTTON, _end)
    content_sizer.Add(bs, 0, wx.EXPAND | wx.TOP, 8)

    outer = wx.BoxSizer(wx.VERTICAL)
    outer.Add(panel, 1, wx.EXPAND)
    dlg.SetSizer(outer)
    dlg.Fit()
    dlg.Layout()
    result = dlg.ShowModal()
    dlg.Destroy()
    for bid, wxid in ids.items():
        if wxid == result:
            return bid
    return "cancel"


def about_dialog(name: str = "My App", version: str = "1.0",
                 description: str = "", copyright_: str = "",
                 license_: str = "", website: str = "",
                 developers: Optional[Sequence[str]] = None,
                 icon: Optional[str] = None) -> None:
    """Show the standard About box."""
    info = wx.adv.AboutDialogInfo()
    info.SetName(name)
    info.SetVersion(version)
    if description:
        info.SetDescription(description)
    if copyright_:
        info.SetCopyright(copyright_)
    if license_:
        info.SetLicence(license_)
    if website:
        info.SetWebSite(website)
    if developers:
        info.SetDevelopers(list(developers))
    if icon and os.path.exists(icon):
        try:
            info.SetIcon(wx.Icon(icon))
        except Exception:
            pass
    wx.adv.AboutBox(info)


def splash(name: str, owner: Optional[str] = None, image_path: str = "",
           milliseconds: int = 2000) -> Optional[wx.adv.SplashScreen]:
    """Show a splash screen for `milliseconds` ms."""
    if not (image_path and os.path.exists(image_path)):
        return None
    bmp = wx.Bitmap(image_path, wx.BITMAP_TYPE_ANY)
    if not bmp.IsOk():
        return None
    splash_style = wx.adv.SPLASH_CENTRE_ON_SCREEN | wx.adv.SPLASH_TIMEOUT
    parent = _get_frame_for(owner) if owner else None
    try:
        sp = wx.adv.SplashScreen(bmp, splash_style, milliseconds, parent, -1)
    except Exception:
        return None
    _engine.widgets[name] = sp
    return sp


# ---- Wizard ----------------------------------------------------------------

def wizard_create(name: str, owner: Optional[str] = None,
                  title: str = "Wizard",
                  bitmap: Optional[str] = None) -> Optional[Any]:
    """Create a multi-page wizard (wx.adv.Wizard). Add pages with wizard_add_page."""
    fr = _get_frame_for(owner or "")
    bmp = wx.Bitmap(bitmap, wx.BITMAP_TYPE_ANY) if bitmap and os.path.exists(bitmap) \
        else wx.NullBitmap
    wiz = wx.adv.Wizard(fr, title=title, bitmap=bmp)
    _engine.widgets[name] = wiz
    _engine.widgets[name + ".__pages"] = []
    return wiz


def wizard_add_page(name: str, title: str = "",
                    builder: Optional[Callable[[str], None]] = None
                    ) -> Optional[Any]:
    """Append a page to a wizard; `builder(view_name)` populates its body."""
    wiz = _engine.widgets.get(name)
    if wiz is None:
        return None
    page = wx.adv.WizardPageSimple(wiz)
    sizer = wx.BoxSizer(wx.VERTICAL)
    page.SetSizer(sizer)
    view_name = f"{name}.page_{len(_engine.widgets.get(name + '.__pages', []))}"
    _engine.views[view_name] = page
    _engine.sizers[view_name] = sizer
    pages = _engine.widgets.get(name + ".__pages", [])
    if pages:
        pages[-1].SetNext(page)
        page.SetPrev(pages[-1])
    pages.append(page)
    _engine.widgets[name + ".__pages"] = pages
    if title:
        heading(view_name + ".title", owner=view_name, text=title, level=2, border=8)
    if builder:
        try:
            builder(view_name)
        except Exception:
            traceback.print_exc()
    page.GetSizer().Fit(page)
    return page


def wizard_run(name: str) -> bool:
    """Run the wizard modally; returns True if completed (Finish pressed)."""
    wiz = _engine.widgets.get(name)
    pages = _engine.widgets.get(name + ".__pages", [])
    if wiz is None or not pages:
        return False
    return bool(wiz.RunWizard(pages[0]))


# ---- Toast / notification --------------------------------------------------

def toast(title: str, message: str = "", icon: str = "info",
          timeout: int = 5) -> bool:
    """Show a desktop notification (best-effort; platform dependent)."""
    try:
        n = wx.NotificationMessage(title, message)
        flags = {"info": wx.ICON_INFORMATION, "warning": wx.ICON_WARNING,
                 "error": wx.ICON_ERROR}.get(icon, wx.ICON_INFORMATION)
        n.SetFlags(flags)
        return bool(n.Show(timeout))
    except Exception:
        return False


def notify(title: str, message: str = "", icon: str = "info") -> bool:
    return toast(title, message, icon)


# ==============================================================================
# Find / Replace
# ==============================================================================

def _find_flags_to_kwargs(flags: int) -> Dict[str, bool]:
    return {
        "case": bool(flags & wx.FR_MATCHCASE),
        "whole": bool(flags & wx.FR_WHOLEWORD),
        "down": bool(flags & wx.FR_DOWN) if hasattr(wx, "FR_DOWN") else True,
    }


def _highlight_match(w, start, length) -> None:
    """Show a find match with a visible indicator highlight (drawn even when
    the editor does not have keyboard focus)."""
    if w is None or length is None or length <= 0:
        return
    try:
        if not hasattr(w, "IndicatorSetStyle"):
            return
        w.IndicatorSetStyle(1, _stc.STC_INDIC_ROUNDBOX)
        w.IndicatorSetForeground(1, wx.Colour(255, 170, 0, 190))
        w.SetIndicatorCurrent(1)
        w.IndicatorClearRange(0, w.GetTextLength())
        w.IndicatorFillRange(start, length)
    except Exception:
        pass


def _do_find(target_name: str, query: str, flags: int,
             replace_str: Optional[str] = None, replace_all: bool = False
             ) -> int:
    """Search a TextCtrl/RichTextCtrl. Returns number of matches (or replacements)."""
    w = _engine.widgets.get(target_name)
    if w is None or not hasattr(w, "GetValue"):
        return 0
    kw = _find_flags_to_kwargs(flags)
    text = w.GetValue() if hasattr(w, "GetValue") else ""
    needle = query if kw["case"] else query.lower()
    hay = text if kw["case"] else text.lower()
    matches = 0
    if replace_all and replace_str is not None:
        def _cond(idx: int) -> bool:
            if not kw["whole"]:
                return True
            before_ok = idx == 0 or not hay[idx - 1].isalnum()
            after = idx + len(needle)
            after_ok = after >= len(hay) or not hay[after].isalnum()
            return before_ok and after_ok
        new = []
        i = 0
        while i <= len(hay):
            j = hay.find(needle, i)
            if j < 0:
                new.append(text[i:])
                break
            if _cond(j):
                new.append(text[i:j])
                new.append(replace_str)
                matches += 1
                i = j + len(needle)
            else:
                new.append(text[i:j + 1])
                i = j + 1
        if matches:
            w.SetValue("".join(new))
        return matches
    # single find: pick the next match after the insertion point
    start = w.GetInsertionPoint() if hasattr(w, "GetInsertionPoint") else 0
    if kw["down"]:
        idx = hay.find(needle, start + 1)
        if idx < 0:
            idx = hay.find(needle, 0)
    else:
        idx = hay.rfind(needle, 0, max(0, start))
        if idx < 0:
            idx = hay.rfind(needle)
    if idx >= 0:
        if hasattr(w, "SetSelection"):
            w.SetSelection(idx, idx + len(needle))
        _highlight_match(w, idx, len(needle))
        try:
            if hasattr(w, "ScrollCaret"):
                w.ScrollCaret()
            elif hasattr(w, "EnsureCaretVisible"):
                w.EnsureCaretVisible()
        except Exception:
            pass
        matches = 1
    return matches


def _do_replace(target_name: str, query: str, flags: int,
                replace_str: str) -> int:
    w = _engine.widgets.get(target_name)
    if w is None or not hasattr(w, "GetSelection"):
        return 0
    frm, to = w.GetSelection() if hasattr(w, "GetSelection") else (0, 0)
    if frm == to:
        return _do_find(target_name, query, flags)
    sel = w.GetStringSelection() if hasattr(w, "GetStringSelection") else ""
    kw = _find_flags_to_kwargs(flags)
    ok = (sel == query) if kw["case"] else (sel.lower() == query.lower())
    if not ok:
        return _do_find(target_name, query, flags)
    if hasattr(w, "Replace"):
        try:
            w.Replace(frm, to, replace_str)
        except Exception:
            w.SetValue(w.GetValue()[:frm] + replace_str + w.GetValue()[to:])
    else:
        w.SetValue(w.GetValue()[:frm] + replace_str + w.GetValue()[to:])
    w.SetSelection(frm, frm + len(replace_str))
    _highlight_match(w, frm, len(replace_str))
    return 1


def find_replace_dialog(target_name: str, title: str = "Find / Replace",
                        replace: bool = True,
                        owner: Optional[str] = None) -> Optional[wx.FindReplaceDialog]:
    """Open the built-in Find / Replace dialog bound to a text widget.

    `target_name` may be a TextCtrl, RichTextCtrl, or the markdown editor's
    underlying editor (use `name + '.__editor'`).
    """
    w = _engine.widgets.get(target_name)
    if w is None:
        print(f"[yabgui] find_replace: target '{target_name}' not found")
        return None
    fr = _engine.find_data.get(target_name)
    if fr is None:
        flags = wx.FR_DOWN
        if replace:
            flags |= wx.FR_REPLACEDIALOG
        fr = wx.FindReplaceData(flags)
        _engine.find_data[target_name] = fr
    fr.SetFlags((wx.FR_DOWN | (wx.FR_REPLACEDIALOG if replace else 0)))
    parent = _get_frame_for(owner or "") or _get_frame_for(target_name or "") \
        or (next(iter(_engine.frames.values())) if _engine.frames else None)
    if parent is None:
        return None
    dlg_style = wx.FR_REPLACEDIALOG if replace else 0
    dlg = wx.FindReplaceDialog(parent, fr, title, dlg_style)
    _engine.widgets[target_name + ".__frdlg"] = dlg
    _engine.find_target = target_name

    bound = _engine.widgets.get(target_name + ".__frbound", False)
    if not bound:

        def _h_find(evt):
            tgt = _engine.find_data and _engine.find_target
            _do_find(tgt, evt.GetFindString(), evt.GetFlags())

        def _h_next(evt):
            _do_find(_engine.find_target, evt.GetFindString(), evt.GetFlags())

        def _h_replace(evt):
            _do_replace(_engine.find_target, evt.GetFindString(),
                        evt.GetFlags(), evt.GetReplaceString())

        def _h_replace_all(evt):
            _do_find(_engine.find_target, evt.GetFindString(), evt.GetFlags(),
                     replace_str=evt.GetReplaceString(), replace_all=True)

        def _h_close(evt):
            dlg = _engine.widgets.get(_engine.find_target + ".__frdlg")
            if dlg:
                dlg.Destroy()
                _engine.widgets.pop(_engine.find_target + ".__frdlg", None)

        parent.Bind(wx.EVT_FIND, _h_find)
        parent.Bind(wx.EVT_FIND_NEXT, _h_next)
        parent.Bind(wx.EVT_FIND_REPLACE, _h_replace)
        parent.Bind(wx.EVT_FIND_REPLACE_ALL, _h_replace_all)
        parent.Bind(wx.EVT_FIND_CLOSE, _h_close)
        _engine.widgets[target_name + ".__frbound"] = True
        _engine.widgets[target_name + ".__handlers"] = (_h_find, _h_next,
                                                         _h_replace, _h_replace_all, _h_close)
    dlg.Show()
    return dlg


def find_in_text(target_name: str, query: str, case: bool = False,
                 whole_word: bool = False, down: bool = True) -> bool:
    """Programmatic find in a text widget (no dialog)."""
    flags = 0
    if not down:
        flags |= wx.FR_UP if hasattr(wx, "FR_UP") else 0
    else:
        flags |= wx.FR_DOWN
    if case:
        flags |= wx.FR_MATCHCASE
    if whole_word:
        flags |= wx.FR_WHOLEWORD
    return _do_find(target_name, query, flags) > 0


def replace_in_text(target_name: str, query: str, replacement: str,
                    case: bool = False, whole_word: bool = False,
                    all_: bool = True) -> int:
    flags = wx.FR_DOWN
    if case:
        flags |= wx.FR_MATCHCASE
    if whole_word:
        flags |= wx.FR_WHOLEWORD
    return _do_find(target_name, query, flags, replace_str=replacement,
                    replace_all=all_)


# ==============================================================================
# Clipboard
# ==============================================================================

def clipboard_set_text(text: str) -> bool:
    """Copy text to the system clipboard."""
    try:
        if wx.TheClipboard.Open():
            try:
                return bool(wx.TheClipboard.SetData(wx.TextDataObject(text)))
            finally:
                wx.TheClipboard.Close()
    except Exception:
        return False
    return False


def clipboard_get_text() -> str:
    """Read text from the system clipboard (or '')."""
    try:
        if wx.TheClipboard.Open():
            try:
                do = wx.TextDataObject()
                if wx.TheClipboard.GetData(do):
                    return do.GetText() or ""
            finally:
                wx.TheClipboard.Close()
    except Exception:
        pass
    return ""


def clipboard_clear() -> bool:
    try:
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.Clear()
                return True
            finally:
                wx.TheClipboard.Close()
    except Exception:
        pass
    return False


def clipboard_set_image(path: str) -> bool:
    try:
        bmp = wx.Bitmap(path, wx.BITMAP_TYPE_ANY)
        if not bmp.IsOk():
            return False
        if wx.TheClipboard.Open():
            try:
                return bool(wx.TheClipboard.SetData(wx.BitmapDataObject(bmp)))
            finally:
                wx.TheClipboard.Close()
    except Exception:
        pass
    return False


# ==============================================================================
# Drag & drop
# ==============================================================================

class _FileDropTarget(wx.FileDropTarget):
    def __init__(self, callback: Callable[[List[str]], None]) -> None:
        super().__init__()
        self._cb = callback

    def OnDropFiles(self, x, y, filenames):  # noqa: N802 - wx naming
        try:
            self._cb(list(filenames))
        except Exception:
            traceback.print_exc()
        return True


def file_drop_target(name: str, callback: Callable[[List[str]], None]) -> bool:
    """Make a widget accept dragged files; callback receives the list of paths."""
    w = _engine.widgets.get(name) or _engine.views.get(name)
    if w is None or not hasattr(w, "SetDropTarget"):
        return False
    dt = _FileDropTarget(callback)
    w.SetDropTarget(dt)
    _engine.drop_targets[name] = dt
    return True


def text_drop_target(name: str, callback: Callable[[str], None]) -> bool:
    """Make a widget accept dragged text."""
    w = _engine.widgets.get(name) or _engine.views.get(name)
    if w is None or not hasattr(w, "SetDropTarget"):
        return False

    class _TxtDrop(wx.TextDropTarget):
        def __init__(self, cb: Callable[[str], None]) -> None:
            super().__init__()
            self._cb = cb

        def OnDropText(self, x, y, text):  # noqa: N802
            try:
                self._cb(text)
            except Exception:
                traceback.print_exc()
            return True

    w.SetDropTarget(_TxtDrop(callback))
    return True


# ==============================================================================
# System tray icon
# ==============================================================================

def tray_icon(name: str, icon_path: str, tooltip: str = "",
              on_left_click: Optional[Callable] = None,
              on_right_click: Optional[Callable] = None,
              menu_name: Optional[str] = None) -> Optional[wx.adv.TaskBarIcon]:
    """Create a system-tray (notification-area) icon."""
    if not (icon_path and os.path.exists(icon_path)):
        print("[yabgui] tray_icon: icon file missing")
        return None
    icon = wx.Icon(icon_path)
    if not icon.IsOk():
        return None
    tbi = wx.adv.TaskBarIcon()
    tbi.SetIcon(icon, tooltip or name)
    if on_left_click:
        tbi.Bind(wx.adv.EVT_TASKBAR_LEFT_DOWN, _wrap_cb(on_left_click))
    if on_right_click:
        tbi.Bind(wx.adv.EVT_TASKBAR_RIGHT_DOWN, _wrap_cb(on_right_click))
    if menu_name:
        m = _engine.menus.get(menu_name)

        def _right(evt):
            if m is not None:
                tbi.PopupMenu(m)
            if on_right_click:
                on_right_click(evt)
            evt.Skip()
        tbi.Bind(wx.adv.EVT_TASKBAR_RIGHT_DOWN, _right)
    _engine.tray_icons[name] = tbi
    return tbi


def tray_set_icon(name: str, icon_path: str, tooltip: str = "") -> bool:
    tbi = _engine.tray_icons.get(name)
    if tbi is None or not (icon_path and os.path.exists(icon_path)):
        return False
    tbi.SetIcon(wx.Icon(icon_path), tooltip)
    return True


def tray_remove(name: str) -> bool:
    tbi = _engine.tray_icons.pop(name, None)
    if tbi is None:
        return False
    tbi.RemoveIcon()
    tbi.Destroy()
    return True


def tray_notify(name: str, title: str, message: str,
                flags: int = 0) -> bool:
    tbi = _engine.tray_icons.get(name)
    if tbi is None:
        return False
    try:
        return bool(tbi.ShowBalloon(title, message, flags=flags or wx.ICON_INFORMATION))
    except Exception:
        return False


# ==============================================================================
# Busy cursor
# ==============================================================================

class _BusyScope:
    def __init__(self, busy: bool = True) -> None:
        self._busy = busy
        self._was = False

    def __enter__(self):
        if self._busy:
            wx.BeginBusyCursor()
        return self

    def __exit__(self, *exc):
        if self._busy:
            try:
                wx.EndBusyCursor()
            except Exception:
                pass
        return False


def busy(on: bool = True) -> _BusyScope:
    """Show / hide the hourglass cursor. Use as a context manager or call busy(False)."""
    if on:
        return _BusyScope(True)
    try:
        wx.EndBusyCursor()
    except Exception:
        pass
    return _BusyScope(False)


# ==============================================================================
# Timers & threads
# ==============================================================================

def after(ms: int, fn: Callable[[], None]) -> wx.Timer:
    """Run fn once after ms milliseconds (main thread)."""
    app = _engine.ensure_app()
    timer_id = wx.NewIdRef()
    # Ownerless timer: events are delivered to the timer's own Bind table.
    # Do NOT filter the Bind by id -- a wx.Timer event carries the timer's id
    # and an id-filtered Bind never matches, so the callback never fires.
    timer = wx.Timer()

    def _once(evt):
        try:
            _safe_callback(fn, evt)
        except Exception:
            traceback.print_exc()
        finally:
            timer.Stop()
            try:
                timer.Destroy()
            except Exception:
                pass
            _engine.timers.pop(f"once_{timer_id}", None)

    timer.Bind(wx.EVT_TIMER, _once)
    timer.Start(ms, oneShot=True)
    _engine.timers[f"once_{timer_id}"] = timer
    return timer


def every(ms: int, fn: Callable[[], None]) -> wx.Timer:
    """Run fn every ms milliseconds until returned timer is stopped."""
    app = _engine.ensure_app()
    timer_id = wx.NewIdRef()
    # Ownerless timer: events are delivered to the timer's own Bind table.
    # Do NOT filter the Bind by id -- a wx.Timer event carries the timer's id
    # and an id-filtered Bind never matches, so the callback never fires.
    timer = wx.Timer()

    def _tick(evt):
        try:
            _safe_callback(fn, evt)
        except Exception:
            traceback.print_exc()

    timer.Bind(wx.EVT_TIMER, _tick)
    timer.Start(ms)
    _engine.timers[f"every_{timer_id}"] = timer
    return timer


def stop_timer(timer: wx.Timer) -> None:
    try:
        timer.Stop()
        timer.Destroy()
    except Exception:
        pass
    for key, t in list(_engine.timers.items()):
        if t is timer:
            _engine.timers.pop(key, None)


def call_later(fn: Callable[[], None], seconds: float = 0.0) -> None:
    """Thread-safe: dispatch fn to the main UI thread after seconds."""
    if seconds <= 0:
        wx.CallAfter(fn)
    else:
        def _later():
            time.sleep(seconds)
            wx.CallAfter(fn)
        threading.Thread(target=_later, daemon=True).start()


def run_worker(fn: Callable[..., Any], *args: Any,
               on_done: Optional[Callable[[Any], None]] = None,
               on_error: Optional[Callable[[BaseException], None]] = None,
               on_progress: Optional[Callable[[Any], None]] = None,
               name: str = "yab-worker", daemon: bool = True) -> threading.Thread:
    """Run fn in a background thread; callbacks are dispatched via wx.CallAfter.

    fn may take a `progress` callable as keyword arg if on_progress is given.
    """
    progress = None
    if on_progress:
        def progress(value: Any) -> None:
            wx.CallAfter(on_progress, value)

    def _wrapper():
        try:
            kwargs = {}
            if on_progress:
                kwargs["progress"] = progress
            result = fn(*args, **kwargs)
        except BaseException as exc:
            tb = traceback.format_exc()
            if on_error:
                wx.CallAfter(on_error, exc)
            else:
                print(f"[worker {name}] error:\n{tb}")
            return
        if on_done:
            wx.CallAfter(on_done, result)

    t = threading.Thread(target=_wrapper, name=name, daemon=daemon)
    t.start()
    _engine.threads.append(t)
    return t


def is_worker_alive(thread: threading.Thread) -> bool:
    return bool(thread and thread.is_alive())


def ui(fn: Callable[..., Any], *args: Any) -> None:
    """Dispatch a call to the main UI thread (alias for wx.CallAfter)."""
    wx.CallAfter(fn, *args)


# ==============================================================================
# Refresh / layout
# ==============================================================================

def refresh(name: Optional[str] = None) -> None:
    names = [name] if name else list(_engine.views.keys()) + list(_engine.frames.keys())
    for n in names:
        view = _engine.views.get(n)
        sizer = _engine.sizers.get(n)
        if view and sizer and isinstance(sizer, wx.Sizer):
            try:
                sizer.Layout()
                view.Layout()
            except Exception:
                pass
        fr = _engine.frames.get(n)
        if fr:
            fr.Layout()
            if getattr(fr, "_yab_autofit", False):
                _autofit_tracked(fr)


def refresh_all() -> None:
    refresh()


def layout(owner: str) -> None:
    refresh(owner)


def fit_window(name: str) -> None:
    """Fit a window to its GUI elements (both grow and shrink)."""
    window_autofit(name, grow_only=False)


# ==============================================================================
# Persistence: state, geometry, settings
# ==============================================================================

def save_state(path: str = "app_state.json",
               widget_names: Optional[Iterable[str]] = None) -> bool:
    data = dict(_engine.app_state)
    for name in (widget_names or list(_engine.widgets.keys())):
        w = _engine.widgets.get(name)
        if w is None:
            continue
        for key in ("value", "text", "checked", "selection"):
            v = _get_prop_safe(w, key)
            if v is not None and not isinstance(v, (wx.Window, wx.Sizer, wx.Colour, wx.Font)):
                data[f"{name}.{key}"] = v
    return _save_json(path, data)


def load_state(path: str = "app_state.json") -> bool:
    data = _load_json(path)
    if not data:
        return False
    for key, val in data.items():
        if "." in key:
            name, prop = key.split(".", 1)
            if name in _engine.widgets:
                _set_prop_safe(_engine.widgets.get(name), prop, val)
        else:
            _engine.app_state[key] = val
    return True


def set_state(key: str, value: Any) -> None:
    _engine.app_state[key] = value


def get_state(key: str, default: Any = None) -> Any:
    return _engine.app_state.get(key, default)


def settings_set(key: str, value: Any, path: str = "settings.json") -> bool:
    _engine.settings[key] = value
    return _save_json(path, _engine.settings)


def settings_get(key: str, default: Any = None, path: str = "settings.json") -> Any:
    if not _engine.settings:
        _engine.settings = _load_json(path)
    return _engine.settings.get(key, default)


def settings_load(path: str = "settings.json") -> Dict[str, Any]:
    _engine.settings = _load_json(path)
    return dict(_engine.settings)


def settings_save(path: str = "settings.json") -> bool:
    return _save_json(path, _engine.settings)


# ==============================================================================
# Theme system
# ==============================================================================

THEMES: Dict[str, Dict[str, Any]] = {
    "light": {
        "window": "#ffffff", "panel": "#f5f5f5", "text": "#1f2937",
        "disabled": "#9ca3af", "accent": "#2563eb", "border": "#d1d5db",
    },
    "dark": {
        "window": "#1f2937", "panel": "#111827", "text": "#f9fafb",
        "disabled": "#6b7280", "accent": "#3b82f6", "border": "#374151",
    },
    "slate": {
        "window": "#0f172a", "panel": "#1e293b", "text": "#e2e8f0",
        "disabled": "#475569", "accent": "#06b6d4", "border": "#334155",
    },
    "sepia": {
        "window": "#f5ecd9", "panel": "#efe3c4", "text": "#3b2f1c",
        "disabled": "#9c8a64", "accent": "#a3580d", "border": "#cbb787",
    },
}


def register_theme(name: str, palette: Dict[str, Any]) -> None:
    THEMES[name] = dict(palette)


def theme_apply(theme: str = "light", owner: Optional[str] = None) -> bool:
    """Apply a named theme to one window or every frame."""
    pal = THEMES.get(theme)
    if pal is None:
        return False
    _engine.theme = theme
    targets = []
    if owner:
        fr = _engine.frames.get(owner)
        if fr:
            targets.append(fr)
    else:
        targets = list(_engine.frames.values())
    if not targets:
        return False

    def _walk(win: wx.Window) -> None:
        try:
            if isinstance(win, (wx.Panel,)):
                win.SetBackgroundColour(_wx_colour(pal["panel"]))
            elif isinstance(win, wx.Frame):
                win.SetBackgroundColour(_wx_colour(pal["window"]))
            if hasattr(win, "SetForegroundColour"):
                win.SetForegroundColour(_wx_colour(pal["text"]))
            for child in win.GetChildren():
                _walk(child)
        except Exception:
            pass

    for fr in targets:
        _walk(fr)
        fr.Refresh()
        fr.Update()
    return True


def theme_get() -> str:
    return _engine.theme


def theme_palette(theme: str) -> Dict[str, Any]:
    return dict(THEMES.get(theme, THEMES["light"]))


def dark_mode(on: bool = True) -> bool:
    return theme_apply("dark" if on else "light")


# ==============================================================================
# Re-exports & misc
# ==============================================================================

def frame(name: str) -> Optional[wx.Frame]:
    return _engine.frames.get(name)


def widget(name: str) -> Any:
    return _engine.widgets.get(name)


def view(name: str) -> Optional[wx.Window]:
    return _engine.views.get(name)


def sizer(name: str) -> Optional[wx.Sizer]:
    s = _engine.sizers.get(name)
    return s if isinstance(s, wx.Sizer) else None


def all_widgets() -> Dict[str, Any]:
    return dict(_engine.widgets)


def all_views() -> Dict[str, wx.Window]:
    return dict(_engine.views)


def all_frames() -> Dict[str, wx.Frame]:
    return dict(_engine.frames)


def names() -> List[str]:
    return list(_engine.widgets.keys())


def dump_tree() -> str:
    """Debug helper: dump the window/panel hierarchy."""
    out = []

    def walk(win: wx.Window, depth: int = 0) -> None:
        out.append("  " * depth + f"{win.__class__.__name__} ({win.GetId()})")
        for child in win.GetChildren():
            walk(child, depth + 1)

    for name, fr in _engine.frames.items():
        out.append(f"[Frame:{name}]")
        walk(fr)
    return "\n".join(out)


def engine() -> _Engine:
    """Expose the engine (advanced use)."""
    return _engine


# Backward-compat aliases ------------------------------------------------
_get_frame_for_view = _get_frame_for
frame_get = window_get
frame_set = window_set


def _demo_assets() -> Dict[str, str]:
    """Generate the demo's PNG assets at runtime (no shipped binaries)."""
    import tempfile
    d = os.path.join(tempfile.gettempdir(), "yabgui_demo_assets")
    try:
        os.makedirs(d, exist_ok=True)
    except Exception:
        return {}
    paths: Dict[str, str] = {}

    def _save(key: str, bmp: wx.Bitmap) -> None:
        p = os.path.join(d, key + ".png")
        try:
            if bmp.SaveFile(p, wx.BITMAP_TYPE_PNG):
                paths[key] = p
        except Exception:
            pass

    splash_bmp = wx.Bitmap(260, 150)
    dc = wx.MemoryDC(splash_bmp)
    dc.SetBackground(wx.Brush(wx.Colour(30, 41, 59)))
    dc.Clear()
    dc.SetTextForeground(wx.WHITE)
    dc.SetFont(wx.Font(24, wx.FONTFAMILY_SWISS, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_BOLD))
    dc.DrawText("yabgui", 32, 34)
    dc.SetFont(wx.Font(10, wx.FONTFAMILY_SWISS, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL))
    dc.DrawText("Professional GUI API - demo", 32, 84)
    dc.DrawText("Loading widgets...", 32, 104)
    dc.SelectObject(wx.NullBitmap)
    _save("splash", splash_bmp)

    photo = wx.Bitmap(320, 200)
    dc = wx.MemoryDC(photo)
    dc.SetBackground(wx.Brush(wx.Colour(14, 165, 233)))
    dc.Clear()
    dc.SetBrush(wx.Brush(wx.Colour(250, 204, 21)))
    dc.SetPen(wx.Pen(wx.Colour(250, 204, 21)))
    dc.DrawCircle(240, 50, 28)
    dc.SetBrush(wx.Brush(wx.Colour(34, 197, 94)))
    dc.SetPen(wx.Pen(wx.Colour(22, 163, 74)))
    dc.DrawRectangle(20, 110, 280, 70)
    dc.SetBrush(wx.Brush(wx.Colour(239, 68, 68)))
    dc.DrawRectangle(40, 90, 60, 40)
    dc.DrawRectangle(120, 70, 60, 60)
    dc.SelectObject(wx.NullBitmap)
    _save("photo", photo)
    return paths


def _demo():
    """A tour of the yabgui API. Run `python yabgui.py` to launch it."""
    window_open(name="Main", title="YAB Professional GUI API", size=(1180, 760))
    window_restore_geometry(name="Main")
    assets = _demo_assets()

    # ---- Menu bar ---------------------------------------------------------
    def _on_open(evt):
        path = file_open_dialog("Open", "All files (*.*)|*.*")
        if path:
            recent_files_add(path=path, on_open=lambda p: alert(f"Reopen {p}"))
            statusbar_set("Main", f"Opened: {os.path.basename(path)}", 0)

    def _on_export(evt):
        path = file_save_dialog("Export", "CSV (*.csv)|*.csv", default_file="data.csv")
        if not path:
            return
        if data_table_export("dt", path):
            alert("Exported to " + path, alert_type="info")
        else:
            alert("Export failed", alert_type="error")

    menu(name="file", owner="Main", label="&File")
    menu_item(name="mi_open", owner="file", text="&Open...\tCtrl+O", handler=_on_open)
    menu_item(name="mi_save", owner="file", text="&Save...\tCtrl+S",
              handler=lambda e: alert(f"Save: {file_save_dialog()}"))
    menu_item(name="sep1", owner="file", text="-", kind="separator")
    menu_item(name="mi_export", owner="file", text="&Export data table as CSV...", handler=_on_export)
    menu_item(name="sep2", owner="file", text="-", kind="separator")
    menu_item(name="mi_quit", owner="file", text="E&xit\tCtrl+Q", handler=lambda e: quit_app())

    menu(name="edit", owner="Main", label="&Edit")
    menu_item(name="mi_find", owner="edit", text="&Find / Replace...\tCtrl+F",
              handler=lambda e: find_replace_dialog("md_editor.__editor"))
    menu_item(name="mi_find_in_html", owner="edit", text="Find in &HTML...",
              handler=lambda e: find_replace_dialog("html_text"))
    menu_item(name="sep", owner="edit", text="-", kind="separator")
    menu_item(name="mi_copy", owner="edit", text="&Copy\tCtrl+C",
              handler=lambda e: clipboard_set_text(get_prop("md_editor", "markdown") or ""))
    menu_item(name="mi_paste", owner="edit", text="&Paste\tCtrl+V",
              handler=lambda e: alert(f"Pasted: {clipboard_get_text()[:60]}"))

    menu(name="view", owner="Main", label="&View")
    menu_item(name="mi_light", owner="view", text="Theme: &Light", kind="radio", checked=True,
              handler=lambda e: theme_apply("light", "Main"))
    menu_item(name="mi_dark", owner="view", text="Theme: &Dark", kind="radio",
              handler=lambda e: theme_apply("dark", "Main"))
    menu_item(name="mi_slate", owner="view", text="Theme: &Slate", kind="radio",
              handler=lambda e: theme_apply("slate", "Main"))
    submenu(name="view_panels", owner="view", text="Info Panels")
    menu_item(name="mi_panel_a", owner="view_panels", text="Panel A", kind="check",
              checked=True,
              handler=lambda e: statusbar_set("Main", "Panel A toggled", 1))
    menu_check("mi_panel_a", "view_panels", True)
    menu_enable("mi_panel_a", "view_panels", True)
    menu_item_text("mi_panel_a", "view_panels", "Panel &A visible")
    menu_item(name="mi_barinfo", owner="view", text="Menubar info",
              handler=lambda e: alert(f"Menus in bar: "
                                      f"{menubar_get('__default__', 'Main').GetMenuCount()}"))
    menubar_attach("__default__", "Main")  # explicit (re)attach of the demo bar

    menu(name="dialog", owner="Main", label="&Dialogs")
    menu_item(name="mi_alert", owner="dialog", text="&Alert", handler=lambda e: alert("Hello from yabgui!"))
    menu_item(name="mi_confirm", owner="dialog", text="&Confirm (yes/no)", handler=lambda e: alert(
        f"You chose: {confirm('Continue?')}"))
    menu_item(name="mi_ync", owner="dialog", text="&Yes / No / Cancel",
              handler=lambda e: alert(f"You chose: {yes_no_cancel('Save before exit?')}"))
    menu_item(name="mi_input", owner="dialog", text="&Input dialog",
              handler=lambda e: alert(f"You typed: {input_dialog('Your name:')}"))
    menu_item(name="mi_pwd", owner="dialog", text="&Password dialog",
              handler=lambda e: alert(f"Password length: {len(password_dialog() or '')}"))
    menu_item(name="mi_num", owner="dialog", text="&Number dialog",
              handler=lambda e: alert(f"Number: {number_dialog('Pick:', 'Number', 50)}"))
    menu_item(name="mi_choice", owner="dialog", text="&Choice dialog",
              handler=lambda e: alert(f"Choice: {choice_dialog('Pick one:', 'Choose', ['Red','Green','Blue'])}"))
    menu_item(name="mi_multi", owner="dialog", text="&Multi-choice",
              handler=lambda e: alert(f"Picked: {multi_choice_dialog('Pick many:', 'Choose', ['A','B','C','D'])}"))
    menu_item(name="sep", owner="dialog", text="-", kind="separator")
    menu_item(name="mi_color", owner="dialog", text="&Color dialog",
              handler=lambda e: alert(f"Color: {color_dialog()}"))
    menu_item(name="mi_font", owner="dialog", text="&Font dialog", handler=lambda e: alert(f"Font: {font_dialog()}"))
    menu_item(name="mi_about", owner="dialog", text="&About",
              handler=lambda e: about_dialog("yabgui", "2.0",
                  "Professional declarative GUI API for wxPython.",
                  copyright_="\u00a9 2026", website="https://example.com",
                  developers=["yabgui team"]))

    menu(name="help", owner="Main", label="&Help")
    menu_item(name="mi_help", owner="help", text="&Contents\tF1",
              handler=lambda e: tabview_select("tabs", "Markdown"))
    menu_item(name="mi_wizard", owner="help", text="Run &Wizard",
              handler=_demo_wizard)

    # Recent files submenu
    recent_files_init(name="recent", owner="Main", label="&Recent Files", max_items=8,
                      on_open=lambda p: alert(f"Open recent: {p}"))
    recent_files_add(path="/home/z/my-project/download/yabgui.py",
                     on_open=lambda p: alert(f"Open recent: {p}"))

    # ---- Toolbar ----------------------------------------------------------
    toolbar(name="tb", owner="Main", style="flat")
    toolbar_button(name="tbi_new", owner="tb", text="New", bitmap_kind="new",
                   tooltip="New file", handler=lambda e: alert("New"))
    toolbar_button(name="tbi_open", owner="tb", text="Open", bitmap_kind="open",
                   tooltip="Open file",
                   handler=lambda e: alert(f"Open: {file_open_dialog()}"))
    toolbar_button(name="tbi_save", owner="tb", text="Save", bitmap_kind="save",
                   tooltip="Save file",
                   handler=lambda e: alert(f"Save: {file_save_dialog()}"))
    toolbar_separator(owner="tb")
    toolbar_button(name="tbi_find", owner="tb", text="Find", bitmap_kind="find",
                   tooltip="Find / replace",
                   handler=lambda e: find_replace_dialog("md_editor.__editor"))
    toolbar_button(name="tbi_copy", owner="tb", text="Copy", bitmap_kind="copy",
                   handler=lambda e: clipboard_set_text(get_prop("md_editor", "markdown") or ""))
    toolbar_button(name="tbi_run", owner="tb", text="Run", bitmap_kind="execute",
                   handler=lambda e: run_worker(_slow_task, on_done=lambda r: (
                       statusbar_set("Main", f"Done: {r}", 1))))
    toolbar_separator(owner="tb")
    toolbar_choice(name="tbi_theme", owner="tb", choices=["Light", "Dark", "Slate", "Sepia"],
                   on_select=lambda e: theme_apply(
                       get_prop("tbi_theme", "selected").lower(), "Main"))
    toolbar_label(name="tbi_lbl", owner="tb", text="Ready")
    toolbar_realize("tb")

    # ---- Status bar -------------------------------------------------------
    statusbar(owner="Main", fields=3, widths=[-2, 120, 120], text="Ready")

    # ---- Tabs -------------------------------------------------------------
    tabview(name="tabs", owner="Main", proportion=1, expand=True, border=6)

    # === Tab 1: Form & validation =========================================
    tabview_add(name="tab_form", owner="tabs", text="Form")
    panel_scrolled(name="form_scroll", owner="tab_form", proportion=1, expand=True)
    box(name="form", owner="form_scroll", orientation="vertical",
        proportion=1, expand=True, padx=12, pady=8)
    heading(name="form_h", owner="form", text="User Registration", level=2, border=6)
    # Each field is a horizontal box: a bold label (fixed) + the input (fills).
    box(name="row_name", owner="form", orientation="horizontal", expand=True, padx=10, pady=6)
    label(name="lbl_name", owner="row_name", text_="Name", bold=True, align="center_v", border=4)
    textedit(name="txt_name", owner="row_name", placeholder="Your full name",
             proportion=1, expand=True,
             on_change=lambda e: statusbar_set("Main", f"Typing: {get_prop('txt_name','value')}", 0))
    box(name="row_email", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_email", owner="row_email", text_="Email", bold=True, align="center_v", border=4)
    textedit(name="txt_email", owner="row_email", placeholder="you@example.com",
             proportion=1, expand=True)
    box(name="row_phone", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_phone", owner="row_phone", text_="Phone", bold=True, align="center_v", border=4)
    masked_input(name="txt_phone", owner="row_phone", mask="###-###-####",
                 placeholder="555-123-4567", proportion=1)
    box(name="row_role", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_role", owner="row_role", text_="Role", bold=True, align="center_v", border=4)
    choice(name="cbo_role", owner="row_role",
           choices=["Developer", "Designer", "Manager", "QA"], selection=0,
           proportion=1, expand=True,
           on_select=lambda e: statusbar_set("Main", f"Role: {get_prop('cbo_role','selected')}", 1))
    box(name="row_country", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_country", owner="row_country", text_="Country", bold=True, align="center_v", border=4)
    combobox(name="cbo_country", owner="row_country",
             choices=["India", "USA", "UK", "Germany", "Japan"],
             readonly=False, autocomplete=True, proportion=1)
    box(name="row_dob", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_dob", owner="row_dob", text_="Date of birth", bold=True, align="center_v", border=4)
    datepicker(name="dp_dob", owner="row_dob", value="2000-01-01", proportion=1, border=4)
    box(name="row_time", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_time", owner="row_time", text_="Preferred time", bold=True, align="center_v", border=4)
    timepicker(name="tp_pref", owner="row_time", value="09:30:00", proportion=1, border=4)
    box(name="row_bio", owner="form", orientation="horizontal", expand=True, border=6)
    label(name="lbl_bio", owner="row_bio", text_="Bio", bold=True, align="center_v", border=4)
    textedit(name="txt_bio", owner="row_bio", multiline=True, placeholder="Tell us about you",
             proportion=1, expand=True)
    # Full-width fields (no label column).
    checkbox(name="chk_agree", owner="form", text="I agree to the terms", value=True)
    rating(name="rt_experience", owner="form", max_value=5, value=3,
           on_change=lambda e: statusbar_set("Main", f"Rating: {rating_get('rt_experience')}", 2))
    stepper(name="st_steps", owner="form",
            steps=["Account", "Profile", "Verify", "Done"],
            current=1, expand=True, border=6)
    box(name="btn_row", owner="form", orientation="horizontal", expand=True)
    button(name="btn_validate", owner="btn_row", text="Validate",
           on_click=lambda e: _do_validate(), default=True, padx=16, pady=8)
    button(name="btn_submit", owner="btn_row", text="Submit",
           on_click=lambda e: alert(
               f"Name: {get_prop('txt_name','value')}\n"
               f"Email: {get_prop('txt_email','value')}\n"
               f"Role: {get_prop('cbo_role','selected')}\n"
               f"Country: {get_prop('cbo_country','value')}\n"
               f"DOB: {datepicker_value('dp_dob')}\n"
               f"Agree: {get_prop('chk_agree','checked')}\n"
               f"Rating: {rating_get('rt_experience')}"))

    def _do_validate():
        v = validators()
        ok, errs = validate(
            ("txt_name", v["required"], "Name is required"),
            ("txt_email", v["email"], "Email is invalid"),
            ("txt_phone", v["required"], "Phone is required"),
        )
        if ok:
            alert("All fields valid!", alert_type="info")
            stepper_set("st_steps", 2)
        else:
            alert("\n".join(errs), title="Validation", alert_type="error")

    # === Tab 2: Data + tree + folder ======================================
    tabview_add(name="tab_data", owner="tabs", text="Data")
    splitter(name="sp_data", owner="tab_data", proportion=1, expand=True, min_pane=160)
    splitter_add(name="sp_tree", owner="sp_data", orientation="vertical")
    splitter_add(name="sp_right", owner="sp_data", orientation="vertical")
    splitter_split(name="sp_data", sash_position=280)

    panel(name="tree_panel", owner="sp_tree", proportion=1, expand=True)
    heading(name="tree_h", owner="tree_panel", text="Explorer", level=3, border=4)
    treebox(name="tree", owner="tree_panel", hide_root=True,
            on_select=lambda e: statusbar_set("Main", tree_get_selected_text("tree"), 1),
            on_right_click=lambda e: popup_menu(name="tree_ctx", owner="tree"))
    tree_add(name="tree", owner="", item_name="node_docs", text="Documents")
    tree_add(name="tree", owner="node_docs", item_name="node_docs_r", text="report.md")
    tree_add(name="tree", owner="node_docs", item_name="node_docs_n", text="notes.txt")
    tree_add(name="tree", owner="", item_name="node_img", text="Images")
    tree_add(name="tree", owner="node_img", item_name="node_img_p", text="photo.png")
    tree_add(name="tree", owner="", item_name="node_code", text="Code")
    tree_add(name="tree", owner="node_code", item_name="node_code_y", text="yabgui.py")

    # context menu for the tree
    context_menu(name="tree_ctx")
    context_menu_item(name="ctx_open", owner="tree_ctx", text="Open",
                      handler=lambda e: alert(f"Open: {tree_get_selected_text('tree')}"))
    context_menu_item(name="ctx_rename", owner="tree_ctx", text="Rename",
                      handler=lambda e: alert("Rename"))
    context_menu_item(name="ctx_del", owner="tree_ctx", text="Delete", kind="normal",
                      handler=lambda e: alert("Delete"))
    bind_context_menu(name="tree_ctx", owner="tree")

    # Data table with sort + filter
    panel(name="dt_panel", owner="sp_right", proportion=1, expand=True)
    box(name="dt_tools", owner="dt_panel", orientation="horizontal", expand=True, border=4)
    text(name="dt_lbl", owner="dt_tools", text="Filter:", border=4)
    searchbox(name="dt_search", owner="dt_tools", placeholder="Type to filter...",
              on_change=lambda e: data_table_filter("dt", get_prop("dt_search", "value")),
              expand=True, border=4)
    button(name="dt_clear", owner="dt_tools", text="Clear",
           on_click=lambda e: (set_prop("dt_search", "value", ""),
                                data_table_clear_filter("dt")))
    data_table(name="dt", owner="dt_panel",
               columns=["ID", "Name", "Email", "Score"],
               rows=[[f"{i+1}", f"User {i+1}", f"user{i+1}@x.com", str(60 + (i*7) % 40)]
                     for i in range(40)],
               on_select=lambda e: statusbar_set(
                   "Main", f"Row: {listctrl_row('dt', listctrl_selected('dt'))}", 2),
               on_dclick=lambda e: alert(f"Activated: {listctrl_row('dt', listctrl_selected('dt'))}"))
    listctrl_autosize(name="dt")

    # === Tab 2b: Grid + Spreadsheet ======================================
    tabview_add(name="tab_sheets", owner="tabs", text="Sheets")
    splitter(name="sp_sheets", owner="tab_sheets", proportion=1, expand=True, min_pane=200)
    splitter_add(name="sh_left", owner="sp_sheets", orientation="vertical")
    splitter_add(name="sh_right", owner="sp_sheets", orientation="vertical")
    splitter_split(name="sp_sheets", sash_position=560)

    heading(name="sh_h1", owner="sh_left", text="Data grid (grid_ctrl)", level=3, border=4)
    grid_ctrl(name="sh_grid", owner="sh_left", rows=8, cols=5,
              col_labels=["Item", "Qty", "Price", "Total", "Notes"],
              on_cell_changed=lambda e: statusbar_set(
                  "Main", f"Grid edit: row {e.GetRow() + 1}, col {e.GetCol() + 1}", 1),
              proportion=1, expand=True, border=4)
    grid_ctrl_set_data("sh_grid", [
        ["Widget", "3", "19.99", "59.97", "beta"],
        ["Gadget", "10", "4.50", "45.00", ""],
        ["Thing", "1", "129.00", "129.00", "clearance"],
    ])
    grid_ctrl_autosize("sh_grid")

    heading(name="sh_h2", owner="sh_right", text="Spreadsheet (formulas)", level=3, border=4)
    box(name="sheet_tools", owner="sh_right", orientation="horizontal", expand=True, border=4)
    def _add_totals(evt):
        sheet_set("sheet", "A6", "TOTAL")
        sheet_set("sheet", "B6", "=SUM(B1:B5)")
        sheet_set("sheet", "C6", "=SUM(C1:C5)")
    def _save_sheet(evt):
        p = file_save_dialog("Save sheet", "CSV (*.csv)|*.csv", default_file="sheet.csv")
        if p:
            alert("Saved" if sheet_to_csv("sheet", p) else "Save failed",
                  alert_type="info" if p else "error")
    button(name="sheet_totals", owner="sheet_tools", text="Add totals", on_click=_add_totals)
    button(name="sheet_csv", owner="sheet_tools", text="Save CSV", on_click=_save_sheet)
    text(name="sheet_info", owner="sheet_tools",
         text="Type =SUM(A1:A5), =AVG(A1:A5), =A1*B1 ...", border=6)
    spreadsheet(name="sheet", owner="sh_right", rows=10, cols=6,
                proportion=1, expand=True, border=4,
                on_cell_changed=lambda e: statusbar_set(
                    "Main", f"Sheet: {_col_letters(e.GetCol())}{e.GetRow() + 1} "
                            f"= {sheet_get('sheet', (e.GetRow(), e.GetCol()))}", 1))
    for i, v in enumerate(["10", "20", "30", "40", "50"]):
        sheet_set("sheet", f"A{i + 1}", v)
    sheet_set("sheet", "B1", "=A1*2")
    sheet_set("sheet", "B2", "=SUM(A1:A5)")
    sheet_set("sheet", "B3", "=AVG(A1:A5)")
    sheet_set("sheet", "B4", "=MIN(A1:A5)")
    sheet_set("sheet", "B5", "=MAX(A1:A5)")

    # === Tab 3: Markdown editor + HTML viewer ============================
    tabview_add(name="tab_md", owner="tabs", text="Markdown")
    box(name="md_tools", owner="tab_md", orientation="horizontal", expand=True, border=4)
    def _export_md(evt):
        p = file_save_dialog("Export HTML", "HTML (*.html)|*.html", default_file="page.html")
        if p and markdown_editor_export_html("md_editor", p):
            alert("Exported to " + p, alert_type="info")
    button(name="md_export", owner="md_tools", text="Export HTML", on_click=_export_md)
    markdown_editor(name="md_editor", owner="tab_md", value=_DEMO_MD, preview=True,
                    on_change=lambda s: statusbar_set("Main", f"{len(s)} chars", 0))

    # === Tab 4: HTML viewer ==============================================
    tabview_add(name="tab_html", owner="tabs", text="HTML")
    box(name="html_tools", owner="tab_html", orientation="horizontal", expand=True, border=4)
    button(name="html_back", owner="html_tools", text="< Back",
           on_click=lambda e: htmlview_back("html_text"))
    button(name="html_fwd", owner="html_tools", text="Forward >",
           on_click=lambda e: htmlview_forward("html_text"))
    button(name="html_find", owner="html_tools", text="Find",
           on_click=lambda e: find_replace_dialog("html_text", replace=False))
    button(name="html_set", owner="html_tools", text="Load sample",
           on_click=lambda e: htmlview_set("html_text", _DEMO_HTML))
    separator(name="html_sep", owner="tab_html", expand=True)
    htmlview(name="html_text", owner="tab_html", html=_DEMO_HTML,
             on_link=lambda href: alert(f"Link clicked: {href}"),
             proportion=1, expand=True)

    # === Tab 4b: Rich text / editor / viewers ============================
    tabview_add(name="tab_docs", owner="tabs", text="Docs")
    panel_scrolled(name="docs_scroll", owner="tab_docs", proportion=1, expand=True, border=8)
    heading(name="docs_h", owner="docs_scroll", text="Rich text, code editor, viewers", level=2)
    text(name="docs_lbl_rt", owner="docs_scroll", text="Rich text", bold=True, border=4)
    richtext(name="rt", owner="docs_scroll",
             value="Rich text control.\nFormatting: ",
             proportion=1, expand=True, border=4)
    richtext_append("rt", "bold", bold=True)
    richtext_append("rt", ", ")
    richtext_append("rt", "italic", italic=True)
    richtext_append("rt", ", ")
    richtext_append("rt", "and coloured", color="#2563eb")
    richtext_append("rt", " text.\n")
    text(name="docs_lbl_ed", owner="docs_scroll", text="Code editor (Scintilla)", bold=True, border=4)
    editor(name="ed", owner="docs_scroll",
           value="def hello():\n    return 'world'\n\n\n",
           language="python", theme="light", proportion=1, expand=True, border=4)
    text(name="docs_lbl_md", owner="docs_scroll", text="Markdown viewer (read-only)",
         bold=True, border=4)
    markdown_viewer(name="md_view", owner="docs_scroll",
                    text="# Read-only\n\nRendered **markdown**, no editor.\n\n"
                         "- item one\n- item two\n",
                    proportion=1, expand=True, border=4)
    if _HAS_WEBVIEW:
        try:
            text(name="docs_lbl_wv", owner="docs_scroll", text="WebView (modern engine)",
                 bold=True, border=4)
            webview(name="wv", owner="docs_scroll",
                    html="<h3>WebView</h3><p>Modern Chromium/WebKit engine.</p>",
                    proportion=1, expand=True, border=4)
        except Exception:
            print("[yabgui] demo: webview unavailable, skipping")

    # === Tab 4c: Media / graphics ========================================
    tabview_add(name="tab_media", owner="tabs", text="Media")
    panel_scrolled(name="media_scroll", owner="tab_media", proportion=1, expand=True, border=8)
    banner(name="mb_banner", owner="media_scroll", title="Media & Graphics",
           subtitle="Canvas drawing, images, property grid", expand=True, border=6)
    box(name="media_row", owner="media_scroll", orientation="horizontal", expand=True, border=4)
    canvas(name="cv", owner="media_row", width=280, height=190, bg="#0f172a",
           fixed=True, border=6)
    canvas_clear("cv", "#0f172a")
    canvas_circle("cv", 70, 95, 45, color="#38bdf8", fill=True)
    canvas_rect("cv", 140, 50, 110, 70, color="#22c55e", fill=True)
    canvas_line("cv", 10, 10, 270, 180, color="#f59e0b", width=3)
    canvas_text("cv", 16, 168, "canvas demo", color="#ffffff")
    image(name="img_small", owner="media_row", path=assets.get("photo", ""),
          border=6, scale=0.6)
    text(name="media_lbl_imgv", owner="media_scroll", text="Image viewer (wheel = zoom)",
         bold=True, border=4)
    image_viewer(name="imgv", owner="media_scroll", path=assets.get("photo", ""),
                 proportion=1, expand=True, border=6)
    text(name="media_lbl_anim", owner="media_scroll",
         text="Animated image (static for non-GIF files)", bold=True, border=4)
    animated_image(name="anim", owner="media_scroll", path=assets.get("photo", ""),
                   play=False, border=6)
    if _HAS_PROPGRID:
        text(name="media_lbl_pg", owner="media_scroll", text="Property grid",
             bold=True, border=4)
        property_grid(name="pg", owner="media_scroll", proportion=0, expand=True, border=6)
        property_grid_add("pg", "Name", "yabgui", category="App")
        property_grid_add("pg", "Version", "1.0", category="App")
        property_grid_add("pg", "Dark mode", False, category="Appearance", kind="bool")

    # === Tab 5: Widgets showcase ==========================================
    tabview_add(name="tab_widgets", owner="tabs", text="Widgets")
    panel_scrolled(name="wscroll", owner="tab_widgets", proportion=1, expand=True, border=8)
    heading(name="ws_h", owner="wscroll", text="Widget Gallery", level=2)
    static_box(name="sb_pickers", owner="wscroll", label="Pickers", expand=True, border=4)
    box(name="pk_form", owner="sb_pickers", orientation="vertical", expand=True)
    text(name="pk_lbl_date", owner="pk_form", text="Date", bold=True, border=4)
    datepicker(name="pk_date", owner="pk_form", value="2026-12-01", border=4)
    text(name="pk_lbl_time", owner="pk_form", text="Time", bold=True, border=4)
    timepicker(name="pk_time", owner="pk_form", value="14:30:00", border=4)
    text(name="pk_lbl_cal", owner="pk_form", text="Calendar", bold=True, border=4)
    calendar(name="pk_cal", owner="pk_form", value="2026-12-01", border=4)
    text(name="pk_lbl_color", owner="pk_form", text="Color", bold=True, border=4)
    colorpicker(name="pk_color", owner="pk_form", value="#2563eb", border=4)
    text(name="pk_lbl_font", owner="pk_form", text="Font", bold=True, border=4)
    fontpicker(name="pk_font", owner="pk_form", border=4)
    text(name="pk_lbl_file", owner="pk_form", text="File", bold=True, border=4)
    filepicker(name="pk_file", owner="pk_form", kind="open", border=4)

    static_box(name="sb_indicators", owner="wscroll", label="Indicators", expand=True, border=4)
    panel(name="ind_panel", owner="sb_indicators", orientation="horizontal", expand=True, border=6)
    slider(name="ind_slider", owner="ind_panel", min_val=0, max_val=100, value=42,
           expand=True, border=6,
           on_change=lambda e: (progress_update("ind_gauge", get_prop("ind_slider", "value")),
                                 statusbar_set("Main", f"Slider: {get_prop('ind_slider','value')}", 1)))
    gauge(name="ind_gauge", owner="ind_panel", max_val=100, value=42, expand=True, border=6)
    activity_spinner(name="ind_spin", owner="ind_panel", border=6)
    activity_start("ind_spin")
    spinner_state = {"on": True}
    def _toggle_spinner(evt):
        if spinner_state["on"]:
            activity_stop("ind_spin")
            spinner_state["on"] = False
            set_prop("ind_spin_toggle", "text", "Start spinner")
        else:
            activity_start("ind_spin")
            spinner_state["on"] = True
            set_prop("ind_spin_toggle", "text", "Stop spinner")
    button(name="ind_spin_toggle", owner="ind_panel", text="Stop spinner", on_click=_toggle_spinner)

    static_box(name="sb_misc", owner="wscroll", label="Misc", expand=True, border=4)
    panel(name="misc_panel", owner="sb_misc", orientation="vertical", expand=True, border=6)
    status_light(name="led_ok", owner="misc_panel", on=True, label="Connected",
                 on_color="#22c55e")
    badge(name="badge_new", owner="misc_panel", text="NEW", bg="#ef4444")
    toggle_switch(name="sw_dark", owner="misc_panel", value=False,
                  on_change=lambda e: theme_apply("dark" if get_prop("sw_dark", "checked")
                                                   else "light", "Main"))
    hyperlink(name="hl_link", owner="misc_panel", label="Open GitHub",
              url="https://github.com")
    folderview(name="fv", owner="misc_panel", path=os.path.expanduser("~"),
               proportion=1, expand=True,
               on_select=lambda e: statusbar_set("Main", folderview_path("fv"), 2))
    button(name="btn_worker", owner="misc_panel", text="Run worker (2s)", border=6,
           on_click=lambda e: run_worker(_slow_task,
               on_done=lambda r: alert(f"Result: {r}"),
               on_progress=lambda p: statusbar_set("Main", f"Progress: {p}", 1)))
    button(name="btn_busy", owner="misc_panel", text="Busy cursor (1s)", border=6,
           on_click=lambda e: run_worker(lambda: (time.sleep(1), busy())[1],
               on_done=lambda r: None))
    button(name="btn_toast", owner="misc_panel", text="Show toast", border=6,
           on_click=lambda e: toast("yabgui", "Hello from the system tray!"))
    button(name="btn_yes_no_cancel", owner="misc_panel", text="Yes / No / Cancel", border=6,
           on_click=lambda e: alert(f"You chose: {yes_no_cancel('Save your work before exiting?')}"))

    static_box(name="sb_layouts", owner="wscroll", label="Layouts", expand=True, border=4)
    panel(name="lay_panel", owner="sb_layouts", orientation="vertical", expand=True, border=6)
    text(name="lay_lbl_grid", owner="lay_panel",
         text="grid_layout / flex_grid / gridbag / wrap_layout", bold=True, border=4)
    grid_layout(name="lay_grid", owner="lay_panel", rows=2, cols=2, hgap=4, vgap=4,
                expand=True, border=4)
    button(name="lay_g1", owner="lay_grid", text="1,1")
    button(name="lay_g2", owner="lay_grid", text="1,2")
    button(name="lay_g3", owner="lay_grid", text="2,1")
    button(name="lay_g4", owner="lay_grid", text="2,2")
    flex_grid(name="lay_flex", owner="lay_panel", rows=1, cols=2, growable=[1],
              expand=True, border=4)
    text(name="lay_f1", owner="lay_flex", text="fixed column", border=4)
    text(name="lay_f2", owner="lay_flex", text="growable column", border=4)
    gridbag(name="lay_bag", owner="lay_panel", expand=True, border=4)
    lay_b1 = button(name="lay_b1", owner="lay_bag", text="0,0")
    lay_b2 = button(name="lay_b2", owner="lay_bag", text="0,1 span 2")
    gridbag_add("lay_bag", lay_b1, 0, 0)
    gridbag_add("lay_bag", lay_b2, 0, 1, colspan=2)
    wrap_layout(name="lay_wrap", owner="lay_panel", expand=True, border=4)
    for i in range(6):
        badge(name=f"lay_w{i}", owner="lay_wrap", text=f"tag {i}")
    spacer(name="lay_sp", owner="lay_panel", size=8)
    collapsible(name="lay_col", owner="lay_panel", label="Collapsible details",
                expanded=False, expand=True, border=4)
    text(name="lay_col_t", owner="lay_col", text="Hidden until expanded", border=6)
    accordion(name="lay_acc", owner="lay_panel", expand=True, border=4)
    _acc1 = accordion_add("lay_acc", "Account")
    text(name="lay_acc1_t", owner=_acc1, text="Account settings here", border=6)
    _acc2 = accordion_add("lay_acc", "Billing", expanded=False)
    text(name="lay_acc2_t", owner=_acc2, text="Billing settings here", border=6)
    listbook(name="lay_lb", owner="lay_panel", proportion=0, expand=True, border=4)
    _lb1 = listbook_add(name="lay_lb_p1", owner="lay_lb", text="Page one")
    text(name="lay_lb_t1", owner=_lb1, text="Listbook page 1", border=8)
    _lb2 = listbook_add(name="lay_lb_p2", owner="lay_lb", text="Page two")
    text(name="lay_lb_t2", owner=_lb2, text="Listbook page 2", border=8)
    choicebook(name="lay_cb", owner="lay_panel", proportion=0, expand=True, border=4)
    _cb1 = choicebook_add(name="lay_cb_p1", owner="lay_cb", text="Choice A")
    text(name="lay_cb_t1", owner=_cb1, text="Choicebook page A", border=8)
    _cb2 = choicebook_add(name="lay_cb_p2", owner="lay_cb", text="Choice B")
    text(name="lay_cb_t2", owner=_cb2, text="Choicebook page B", border=8)

    static_box(name="sb_controls", owner="wscroll", label="Controls", expand=True, border=4)
    panel(name="ctl_panel", owner="sb_controls", orientation="vertical", expand=True, border=6)
    box(name="ctl_row1", owner="ctl_panel", orientation="horizontal", expand=True, border=4)
    toggle_button(name="ctl_toggle", owner="ctl_row1", text="Pin", value=False,
                  on_toggle=lambda e: statusbar_set(
                      "Main", f"Pinned: {get_prop('ctl_toggle', 'value')}", 1))
    bitmap_button(name="ctl_bmp", owner="ctl_row1", art="information",
                  tooltip="Bitmap button (stock art)",
                  on_click=lambda e: alert("Bitmap button clicked"))
    spin_double(name="ctl_spind", owner="ctl_row1", min_val=0.0, max_val=10.0,
                value=1.5, inc=0.25, border=4)
    radio_group(name="ctl_radio", owner="ctl_row1", choices=["Small", "Medium", "Large"],
                default=1, orientation="horizontal", border=4)
    box(name="ctl_row2", owner="ctl_panel", orientation="horizontal", expand=True, border=4)
    listbox(name="ctl_lb", owner="ctl_row2", items=["one", "two", "three"], border=4,
            on_select=lambda e: statusbar_set(
                "Main", f"Listbox: {get_prop('ctl_lb', 'value')}", 1))
    check_listbox(name="ctl_clb", owner="ctl_row2", items=["salt", "pepper", "oregano"],
                  border=4,
                  on_change=lambda e: statusbar_set(
                      "Main", f"Checked: {check_listbox_checked('ctl_clb')}", 1))
    box(name="ctl_row3", owner="ctl_panel", orientation="horizontal", expand=True, border=4)
    listctrl(name="ctl_lc", owner="ctl_row3", columns=["File", "Size"],
             proportion=1, expand=True, border=4,
             on_select=lambda e: statusbar_set("Main", "listctrl select", 1))
    listctrl_add("ctl_lc", ["a.txt", "12 KB"])
    listctrl_add("ctl_lc", ["b.log", "3 KB"])
    treeview_checkable(name="ctl_tree", owner="ctl_row3", proportion=1, expand=True,
                       border=4, on_check=lambda item: statusbar_set(
                           "Main", "tree check toggled", 1))
    tree_add("ctl_tree", owner="", item_name="ctl_tree_i1", text="task A")
    tree_add("ctl_tree", owner="", item_name="ctl_tree_i2", text="task B")
    tree_set_checked("ctl_tree", "ctl_tree_i1", True)
    box(name="ctl_row4", owner="ctl_panel", orientation="horizontal", expand=True, border=4)
    if _HAS_DATAVIEW:
        treelist(name="ctl_tl", owner="ctl_row4", columns=["Name", "Kind"],
                 proportion=1, expand=True, border=4)
        _tl_r = treelist_add("ctl_tl", item_name="ctl_tl_r", text="root")
        treelist_add("ctl_tl", parent_item="ctl_tl_r", text="child.txt")
    dirpicker(name="ctl_dir", owner="ctl_row4", border=4)
    box(name="ctl_row5", owner="ctl_panel", orientation="horizontal", expand=True, border=4)
    datetime_picker(name="ctl_dt", owner="ctl_row5", border=4)
    date_range_picker(name="ctl_range", owner="ctl_row5", border=4)
    button(name="ctl_child", owner="ctl_panel", text="Open child window", border=6,
           on_click=lambda e: child_window("win_child", "Main", title="Child window"))

    # ---- Lifecycle / geometry persistence --------------------------------
    on_close(lambda: (window_save_geometry("Main"),
                      save_state(),
                      settings_save()))

    # ---- Keyboard shortcuts ----------------------------------------------
    shortcut("Main", "Ctrl+H", lambda e: theme_apply("dark" if theme_get() == "light" else "light", "Main"))
    shortcut("Main", "F11", lambda e: window_set("Main", "fullscreen",
                                                 not window_get("Main", "fullscreen")))

    statusbar_set("Main", "Ready - explore the menus and tabs", 0)
    run()


_DEMO_MD = """# Markdown Editor

Type **markdown** on the left and see the *rendered* HTML on the right.

## Features

- Bold (`**b**`), italic (`*i*`), `code`, ~~strike~~
- Headings, lists, tables, blockquotes
- Live preview with Find/Replace (Ctrl+F)

> This is a blockquote.

| Widget      | Status |
|-------------|--------|
| Markdown    | OK     |
| HTML viewer | OK     |
| Find/Replace| OK     |

```python
import yabgui as g
g.alert("Hello, world!")
```

Press **Ctrl+F** to open Find / Replace.
"""

_DEMO_HTML = """<h1>HTML Viewer</h1>
<p>This is a <b>wx.html.HtmlWindow</b> with <i>history</i> and
<a href="https://www.wxpython.org">external links</a>.</p>
<ul><li>Back / Forward buttons above</li><li>Find text</li>
<li>Renders markdown-exported HTML too</li></ul>
<table border="1" cellpadding="4"><tr><th>A</th><th>B</th></tr>
<tr><td>1</td><td>2</td></tr></table>
"""


def _slow_task(progress=None):
    """Demo worker: sleeps 2s, reports progress, returns a string."""
    for i in range(1, 6):
        time.sleep(0.4)
        if progress:
            progress(i * 20)
    return "done at " + time.strftime("%H:%M:%S")


def _demo_wizard():
    """Run a quick 3-page wizard from the Help menu."""
    wiz_name = "wiz"
    wizard_create(name=wiz_name, title="Setup Wizard")
    wizard_add_page(name=wiz_name, title="Welcome",
                    builder=lambda v: (text(name=v + ".p", owner=v,
                                            text="Welcome to the yabgui setup wizard.",
                                            border=12), None)[1])
    wizard_add_page(name=wiz_name, title="Configuration",
                    builder=lambda v: (
                        box(name=v + ".f", owner=v, orientation="vertical",
                            expand=True, border=12),
                        box(name=v + ".row_srv", owner=v + ".f",
                            orientation="horizontal", expand=True, border=6),
                        label(name=v + ".lbl_srv", owner=v + ".row_srv",
                              text_="Server", bold=True, align="center_v", border=4),
                        textedit(name=v + ".srv", owner=v + ".row_srv",
                                 value="localhost", proportion=1, expand=True),
                        box(name=v + ".row_port", owner=v + ".f",
                            orientation="horizontal", expand=True, border=6),
                        label(name=v + ".lbl_port", owner=v + ".row_port",
                              text_="Port", bold=True, align="center_v", border=4),
                        spin(name=v + ".port", owner=v + ".row_port",
                             min_val=1, max_val=65535, value=8080, proportion=1),
                        None)[-1])
    wizard_add_page(name=wiz_name, title="Finish",
                    builder=lambda v: (text(name=v + ".p", owner=v,
                                            text="Click Finish to complete setup.",
                                            border=12), None)[1])
    finished = wizard_run(wiz_name)
    if finished:
        alert("Wizard completed!", alert_type="info")



# PATCHED: _RatingEvent is defined once, not per click.
class _RatingEvent:
    """Lightweight stand-in for a wx.CommandEvent emitted by rating() clicks."""

    def __init__(self, panel, value: int) -> None:
        self._panel = panel
        self.value = int(value)

    def GetEventObject(self):
        return self._panel

    def GetInt(self) -> int:
        return self.value

    def GetString(self) -> str:
        return str(self.value)

    def GetEventType(self):
        try:
            return wx.wxEVT_COMMAND_BUTTON_CLICKED
        except Exception:
            return None

    def Skip(self, *a, **kw) -> None:
        return None


# ---- PATCHED: choicebook / listbook page helpers --------------------------

def _book_add(name: str, owner: str, text: str, orientation: str = "vertical") -> str:
    """Shared page-adder for Choicebook and Listbook."""
    nb = _engine.widgets.get(owner)
    if not isinstance(nb, (wx.Choicebook, wx.Listbook)):
        return ""
    p = wx.Panel(nb)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(p, name, wx.BoxSizer(direction))
    nb.AddPage(p, text)
    # PATCHED (v6): force a Layout() pass so the page panel's sizer
    # positions its children immediately (GTK otherwise keeps the
    # page panel at its default small size until the next frame resize).
    try:
        p.Layout()
    except Exception:
        pass
    try:
        nb.Layout()
    except Exception:
        pass
    return name


def choicebook_add(name: str, owner: str = "", text: str = "",
                   orientation: str = "vertical") -> str:
    """Append a page to a Choicebook; returns the page's view name."""
    return _book_add(name, owner, text, orientation)


def listbook_add(name: str, owner: str = "", text: str = "",
                 orientation: str = "vertical",
                 bitmap: Optional[str] = None) -> str:
    """Append a page to a Listbook; returns the page's view name.

    Bitmaps are added to the book's small ImageList and referenced by index
    (AddPage takes imageId=, not bitmap=).
    """
    nb = _engine.widgets.get(owner)
    if not isinstance(nb, wx.Listbook):
        return ""
    p = wx.Panel(nb)
    direction = wx.VERTICAL if orientation.lower() == "vertical" else wx.HORIZONTAL
    _create_view(p, name, wx.BoxSizer(direction))
    img_id = wx.NOT_FOUND
    if bitmap and os.path.exists(bitmap):
        try:
            il = getattr(nb, "_yab_image_list", None)
            if il is None:
                il = wx.ImageList(16, 16)
                nb.AssignImageList(il, wx.IMAGE_LIST_SMALL)
                nb._yab_image_list = il
            img_id = il.Add(wx.Bitmap(bitmap, wx.BITMAP_TYPE_ANY))
        except Exception:
            img_id = wx.NOT_FOUND
    try:
        nb.AddPage(p, text, imageId=img_id)
    except TypeError:
        nb.AddPage(p, text)
    # PATCHED (v6): Layout() the page and the book.
    try:
        p.Layout()
    except Exception:
        pass
    try:
        nb.Layout()
    except Exception:
        pass
    return name


def book_select(name: str, index: int) -> bool:
    """Select a page on a Choicebook or Listbook by index."""
    nb = _engine.widgets.get(name)
    if isinstance(nb, (wx.Choicebook, wx.Listbook)) and 0 <= index < nb.GetPageCount():
        nb.SetSelection(index)
        return True
    return False


def book_count(name: str) -> int:
    nb = _engine.widgets.get(name)
    return nb.GetPageCount() if isinstance(nb, (wx.Choicebook, wx.Listbook)) else 0

def _install_set_prop_refresh() -> None:
    """Idempotent: wrap set_prop so any change triggers a Refresh().
    Called from _engine.ensure_app() on first app creation and once at
    import time (in case set_prop is already defined)."""
    global _orig_set_prop
    if _orig_set_prop is not None:
        return
    cur = globals().get("set_prop")
    if cur is None or getattr(cur, "_yab_refreshed", False):
        return
    _orig_set_prop = cur

    def _wrapped_set_prop(*a, **kw):
        r = _orig_set_prop(*a, **kw)
        # Refresh the widget if we can find it. Best-effort: some props
        # (e.g. text on a label) do not need it, but Refresh() is cheap
        # and idempotent for unchanged widgets on all backends.
        try:
            name = a[0] if a else kw.get("name")
            w = None
            if name is not None:
                w = _engine.widgets.get(name)
                if w is None:
                    w = _engine.views.get(name)
                if w is None:
                    w = _engine.frames.get(name)
            if w is not None and hasattr(w, "Refresh"):
                w.Refresh()
        except Exception:
            pass
        return r
    _wrapped_set_prop._yab_refreshed = True
    globals()["set_prop"] = _wrapped_set_prop


# Install immediately if set_prop already exists; ensure_app calls it again
# (safely, idempotently) on first app creation to cover the case where
# set_prop is defined later in the file.
try:
    _install_set_prop_refresh()
except Exception:
    pass
if __name__ == "__main__":
    _demo()
