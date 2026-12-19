"""Smoke test for yabgui: import, pure helpers, and a real widget session
under Xvfb (wx GTK3, no real display needed)."""
import os, sys, traceback

os.environ.setdefault("WXKBD_DIRECTINPUT", "0")

import wx

import yabgui as g

results = []

def check(name, fn):
    try:
        fn()
        results.append((name, "OK", ""))
    except Exception as e:
        results.append((name, "FAIL", f"{type(e).__name__}: {e}"))

# ---------- layer 1: import + pure helpers ----------
check("import module", lambda: None)

check("markdown_to_html", lambda: g.markdown_to_html(
    "# Title\n\nSome **bold** and *ital* and [link](http://x.com)\n\n- a\n- b\n"))

check("_parse_date", lambda: (
    g._parse_date("2024-05-01"),
    g._parse_date("2024-05-01 10:30:00"),
    g._parse_date(None),
    g._parse_date("31/12/1999"),
))

check("_resolve_flags", lambda: (
    g._resolve_flags(expand=True, align="center", fixed=True),
    g._resolve_flags(align="bogus"),
))

def colour_font():
    g._engine.ensure_app()
    assert g._wx_colour("#ff8800").GetAsString(wx.C2S_HTML_SYNTAX).lower() == "#ff8800"
    f = g._wx_font({"size": 12, "face": "Arial"})
    assert f is not None and f.GetPointSize() == 12
    assert g._wx_font(14).GetPointSize() == 14
check("_wx_colour/_wx_font", colour_font)

check("_safe_callback arity", lambda: (
    g._safe_callback(lambda: "zero"),
    g._safe_callback(lambda e: "one", object()),
    g._safe_callback(lambda *a: "var", 1, 2, 3),
))

check("_parse_accel", lambda: g._parse_accel("Ctrl+Shift+S"))

check("_find_flags_to_kwargs", lambda: g._find_flags_to_kwargs(0))

check("validators/validate helpers", lambda: (
    g._is_int("42"), g._is_float("4.2"), not g._is_int("x"),
    g.validators()["email"]("a@b.co"),
))

check("_sizer_is_horizontal guard", lambda: g._sizer_is_horizontal(object()))

check("_accepted_positional builtin", lambda: g._accepted_positional(print))

# ---------- layer 2: real widget session under Xvfb ----------
def ui_session():
    g.window_open(name="Main", title="Smoke", size=(600, 400))
    g.panel(name="top", owner="Main", orientation="horizontal", expand=True)

    g.button(name="btn", owner="top", text="Go",
             on_click=lambda: None)  # zero-arg: must not crash thanks to _wrap_cb
    g.text(name="lbl", owner="top", text="Hello")
    g.textedit(name="entry", owner="top", multiline=False, value="abc")
    g.checkbox(name="chk", owner="top", text="Check", value=True)
    g.choice(name="ch", owner="top", choices=["a", "b", "c"])
    g.slider(name="sl", owner="Main", min_val=0, max_val=10, value=5)
    g.gauge(name="pg", owner="Main", max_val=100, value=40)

    # --- grid (new API) ---
    g.grid_ctrl(name="grid", owner="Main", rows=3, cols=3,
                col_labels=["A", "B", "C"], on_cell_changed=lambda: None)
    assert g.grid_ctrl_count("grid") == (3, 3), g.grid_ctrl_count("grid")
    assert g.grid_ctrl_set("grid", 0, 0, "hello")
    assert not g.grid_ctrl_set("grid", 99, 99, "nope")   # bounds check
    assert g.grid_ctrl_get("grid", 0, 0) == "hello"
    assert g.grid_ctrl_get("grid", 99, 99) is None
    g.grid_ctrl_set_data("grid", [["1", "2"], ["3", "4"], ["5", "6"], ["7", "8"]])
    assert g.grid_ctrl_count("grid") == (4, 2)
    assert g.grid_ctrl_row("grid", 1) == ["3", "4"]
    assert g.grid_ctrl_col("grid", 1) == ["2", "4", "6", "8"]
    assert g.grid_ctrl_get_data("grid")[3] == ["7", "8"]
    assert g.grid_ctrl_select("grid", 2, 1)
    assert g.grid_ctrl_selected("grid") == (2, 1)
    assert g.grid_ctrl_selection("grid") == (2, 1, 2, 1)
    assert g.grid_ctrl_insert_rows("grid", 1, 1)
    assert g.grid_ctrl_append_cols("grid", 1)
    assert g.grid_ctrl_delete_cols("grid", 2, 1)
    assert g.grid_ctrl_delete_rows("grid", 0, 1)
    assert g.grid_ctrl_append_rows("grid", 2)
    assert g.grid_ctrl_set_col_label("grid", 0, "First")
    assert g.grid_ctrl_get_col_label("grid", 0) == "First"
    assert g.grid_ctrl_set_row_label("grid", 0, "r1")
    assert g.grid_ctrl_get_row_label("grid", 0) == "r1"
    assert g.grid_ctrl_set_col_width("grid", 0, 120)
    g.grid_ctrl_autosize("grid")
    assert g.grid_ctrl_cell_readonly("grid", 0, 0, True)
    g.grid_ctrl_clear("grid")

    # prop system on the grid
    assert g.set_prop("grid", "cell", (0, 1, "XY"))
    assert g.grid_ctrl_select("grid", 0, 1)
    assert g.get_prop("grid", "value") == "XY", g.get_prop("grid", "value")
    assert g.get_prop("grid", "count") == g.grid_ctrl_count("grid")
    assert g.set_prop("grid", "selection", (1, 1))
    assert g.get_prop("grid", "selection") == (1, 1)
    assert g.set_prop("grid", "readonly", True) is True
    assert g.set_prop("grid", "value", "zzz") is False  # no silent success

    # csv round trip
    import csv, tempfile, os
    fd, path = tempfile.mkstemp(suffix=".csv"); os.close(fd)
    g.grid_ctrl_set_data("grid", [["a", "b"], ["c", "d"]])
    assert g.grid_ctrl_to_csv("grid", path)
    assert g.grid_ctrl_from_csv("grid", path, has_header=True) == 1
    assert g.grid_ctrl_get("grid", 0, 0) == "c"
    os.remove(path)

    # --- other widgets ---
    g.listctrl(name="lc", owner="Main", columns=["Name", "Qty"])
    g.listctrl_add("lc", ["apple", 3])
    g.listctrl_add("lc", ["banana", 2])
    assert g.listctrl_count("lc") == 2
    g.data_table(name="dt", owner="Main", columns=["A", "B"], padx=4, pady=2,
                 rows=[["1", "x"], ["2", "y"]])
    g.data_table_filter("dt", "x")
    g.data_table_clear_filter("dt")
    g.treebox(name="tree", owner="Main")
    g.tree_add("tree", item_name="n1", text="Node 1")
    g.tree_set_text("n1" and "tree", "n1", "Node 1 renamed")
    g.treelist(name="tl", owner="Main", columns=["C1", "C2"]) if True else None
    g.text(name="status", owner="Main", text="tail")

    # layout primitives
    g.grid_layout(name="gl", owner="Main", rows=2, cols=2)
    g.button(name="gb1", owner="gl", text="G1")
    g.grid_add("gl", g.button, "gb2", text="G2")
    g.grid_add("gl", g.button, "gb3", text="G3", owner="gl")  # explicit owner tolerated
    g.flex_grid(name="fg", owner="Main", rows=2, cols=2, growable=[0], growable_rows=[0])
    g.gridbag(name="gb", owner="Main")
    w = g.button(name="gb4", owner="gb", text="G4")
    g.gridbag_add("gb", w, 0, 0, rowspan=1, colspan=2, expand=True)
    g.splitter(name="sp", owner="Main", border=4, align="center")
    g.static_box(name="sb", owner="Main", label="Group")
    g.button(name="sb1", owner="sb", text="Inside")
    g.wrap_layout(name="wl", owner="Main")
    g.panel_scrolled(name="sc", owner="Main")

    # props / events / misc
    assert g.set_prop("lbl", "text", "Changed")
    assert g.get_prop("lbl", "text") == "Changed"
    g.set_props("lbl", fg="#ff0000", font_size=14)
    assert g.bind("btn", "buttonclick", lambda e: None)
    assert g.bind("btn", "bogus_event", lambda e: None) is False
    assert g.unbind("btn", "buttonclick")
    g.block_events("btn"); g.restore_events("btn")
    g.emit("btn", {"x": 1})
    g.widget_enable("btn", False); g.widget_enable("btn", True)
    g.widget_show("btn", False); g.widget_show("btn", True)
    assert g.widget_focus("btn")
    vals = g.read_form("entry", "chk")
    g.write_form({"entry": "hello"})
    assert g.get_prop("entry", "value") == "hello"
    ok, errs = g.validate(("entry", lambda v: bool(v), "need text"))
    assert ok and not errs
    g.after(50, lambda: None)
    t = g.every(50, lambda: None)
    g.stop_timer(t)
    g.busy(True); g.busy(False)
    g.clipboard_set_text("hi")
    assert g.clipboard_get_text() == "hi"
    g.save_state("state_test.json"); g.load_state("state_test.json")
    g.set_state("k", 1); assert g.get_state("k") == 1
    g.settings_set("s", 2); assert g.settings_get("s") == 2
    g.theme_apply("dark"); g.theme_apply("light")
    g.refresh(); g.refresh_all(); g.layout("Main"); g.fit_window("Main")
    assert g.names() and g.all_widgets()

# timers: verify after()/every() actually fire (regression test for the SetId fix)
fired = {"after": False, "every": 0}

def timer_session():
    g.window_open(name="TimerWin", title="Timers", size=(200, 100))
    def _after_cb():
        fired["after"] = True
    def _every_cb():
        fired["every"] += 1
    g.after(150, _after_cb)
    g.every(100, _every_cb)

def run_all():
    ui_session()
    timer_session()
    # run the loop for ~600 ms, then quit from a one-shot timer
    import wx
    def _quit():
        wx.GetApp().ExitMainLoop()
    g.after(700, _quit)
    g.run()

check("widget session + timers + run()", run_all)

def verify_timers_fired():
    assert fired["after"] is True, "after() callback never fired"
    assert fired["every"] >= 3, f"every() fired only {fired['every']} times"
check("after()/every() callbacks actually fire", verify_timers_fired)

def demo_run():
    g.after(1500, g.quit_app)   # _demo() enters its own run()/MainLoop
    g._demo()
check("full _demo() builds and runs", demo_run)

fails = [r for r in results if r[1] == "FAIL"]
for name, status, err in results:
    print(f"[{status:4}] {name}" + (f" -> {err}" if err else ""))
print("=== %d passed, %d failed ===" % (len(results) - len(fails), len(fails)))
sys.exit(1 if fails else 0)
