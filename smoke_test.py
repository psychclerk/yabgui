"""Smoke test for yabgui: import, pure helpers, and a real widget session
under Xvfb (wx GTK3, no real display needed)."""
import os, sys, time, traceback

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
    g.after(2500, g.quit_app)   # _demo() enters its own run()/MainLoop
    g._demo()
    kids = g.view("row_phone").GetChildren()
    assert len(kids) == 2, [type(c).__name__ for c in kids]
    tp = g.widget_get("txt_phone")
    assert tp is not None and isinstance(tp, wx.TextCtrl)
    assert g.widget_get("lbl_phone").GetLabel() == "Phone"
    assert g.widget_get("sheet") is not None      # spreadsheet tab built
    assert g.widget_get("sh_grid") is not None    # grid_ctrl tab built
    assert g.grid_ctrl_count("sheet") == (10, 6)
    assert g.sheet_get("sheet", "B2") == "150", g.sheet_get("sheet", "B2")
    # docs tab controls must have real heights (no collapsed strips);
    # inactive notebook pages are not laid out, so select each tab first
    g.tabview_select("tabs", "Docs")
    def _check_docs():
        for n in ("rt", "ed", "md_view"):
            h = g.widget_get(n).GetSize().GetHeight()
            assert h >= 100, f"{n} height={h}"
        bmp0 = g.widget_get("imgv.__img").GetBitmap()
        assert g.image_viewer_zoom("imgv", 1.5) is True
        bmp1 = g.widget_get("imgv.__img").GetBitmap()
        assert (bmp1.GetWidth(), bmp1.GetHeight()) != (bmp0.GetWidth(), bmp0.GetHeight())
        g.tabview_select("tabs", "Media")
        g.after(200, _check_media)

    def _check_media():
        assert g.image_viewer_fit("imgv") is True
        assert g.image_viewer_zoom_to("imgv", 2.0) is True
        g.quit_app()

    g.after(200, _check_docs)
    import wx as _wx
    _wx.GetApp().MainLoop()
    # image viewer zoom must work and must not crash
    bmp0 = g.widget_get("imgv.__img").GetBitmap()
    assert g.image_viewer_zoom("imgv", 1.5) is True
    bmp1 = g.widget_get("imgv.__img").GetBitmap()
    assert (bmp1.GetWidth(), bmp1.GetHeight()) != (bmp0.GetWidth(), bmp0.GetHeight())
    assert g.image_viewer_fit("imgv") is True
    assert g.image_viewer_zoom_to("imgv", 2.0) is True
check("full _demo() builds and runs (docs sizes, image zoom)", demo_run)

def image_viewer_guards():
    g.window_open(name="ImgWin", title="Images", size=(400, 300))
    g.image_viewer(name="iv_bad", owner="ImgWin", path="", proportion=1, expand=True)
    assert g.image_viewer_zoom("iv_bad", 1.5) is False
    assert g.image_viewer_fit("iv_bad") is False
    assert g.image_viewer_load("iv_bad", "does_not_exist.png") is False
    import tempfile
    fd, p = tempfile.mkstemp(suffix=".png"); os.close(fd)
    os.remove(p)
    g._demo_assets = None  # not needed here; draw via canvas-style bitmap
    import wx
    bmp = wx.Bitmap(120, 80)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(10, 200, 90)))
    dc.Clear()
    dc.SelectObject(wx.NullBitmap)
    assert bmp.SaveFile(p, wx.BITMAP_TYPE_PNG)
    assert g.image_viewer_load("iv_bad", p) is True
    assert g.image_viewer_zoom("iv_bad", 2.0) is True
    b = g.widget_get("iv_bad.__img").GetBitmap()
    assert (b.GetWidth(), b.GetHeight()) == (240, 160), (b.GetWidth(), b.GetHeight())
    os.remove(p)
check("image_viewer zoom/load/fit guards", image_viewer_guards)

def autofit_check():
    g.window_open(name="FitWin", title="Fit", size=(220, 120), autofit=True)
    g.text(name="fit_lbl", owner="FitWin", text="X" * 60, border=6)
    def _check():
        fr = g.frame("FitWin")
        w0 = fr.GetSize().GetWidth()
        assert w0 >= 400, f"autofit width={w0} (content is ~420 wide)"
        g.window_set("FitWin", "size", (700, 500))
        assert g.window_autofit("FitWin", grow_only=True) is False, \
            "grow-only autofit should leave a large enough window alone"
        assert fr.GetSize().GetWidth() == 700, fr.GetSize().Get()
        assert g.window_autofit("FitWin", grow_only=False) is True
        assert fr.GetSize().GetWidth() < 700, fr.GetSize().Get()
        g.fit_window("FitWin")
        g.quit_app()
    g.after(600, _check)
    g.run()
check("window autofit (option, window_autofit, fit_window)", autofit_check)

def spreadsheet_checks():
    g.window_open(name="SheetWin", title="Sheets", size=(600, 300))
    g.spreadsheet(name="sh", owner="SheetWin", rows=6, cols=4)
    assert g.grid_ctrl_count("sh") == (6, 4)
    assert g.grid_ctrl_get_col_label("sh", 0) == "A"
    assert g.grid_ctrl_get_col_label("sh", 3) == "D"
    for i, v in enumerate(["10", "20", "30"]):
        assert g.sheet_set("sh", f"A{i+1}", v)
    assert g.sheet_get("sh", "A1") == "10"
    assert g.sheet_set("sh", "B1", "=A1+A2")
    assert g.sheet_get("sh", "B1") == "30", g.sheet_get("sh", "B1")
    assert g.sheet_set("sh", "B2", "=SUM(A1:A3)")
    assert g.sheet_get("sh", "B2") == "60", g.sheet_get("sh", "B2")
    assert g.sheet_set("sh", "B3", "=AVG(A1:A3)")
    assert g.sheet_get("sh", "B3") == "20", g.sheet_get("sh", "B3")
    assert g.sheet_set("sh", "B4", "=MIN(A1:A3)*2")
    assert g.sheet_get("sh", "B4") == "20", g.sheet_get("sh", "B4")
    assert g.sheet_set("sh", "B5", "=MAX(A1:A3)")
    assert g.sheet_get("sh", "B5") == "30", g.sheet_get("sh", "B5")
    assert g.sheet_set("sh", "C1", "=COUNT(A1:A3)")
    assert g.sheet_get("sh", "C1") == "3", g.sheet_get("sh", "C1")
    assert g.sheet_set("sh", "C2", "=1/0")
    assert g.sheet_get("sh", "C2") == "#DIV/0", g.sheet_get("sh", "C2")
    assert g.sheet_set("sh", "C3", "=nosuchfunc(A1)")
    assert g.sheet_get("sh", "C3") == "#ERR", g.sheet_get("sh", "C3")
    assert g.sheet_set("sh", "C4", "=A1+A1")
    assert g.sheet_get("sh", "C4") == "20", g.sheet_get("sh", "C4")
    assert g.sheet_raw("sh", "B1") == "=A1+A2"
    assert g.sheet_set("sh", "D1", "=B2+5")
    assert g.sheet_get("sh", "D1") == "65", g.sheet_get("sh", "D1")
    assert g.sheet_set("sh", "A1", "15")
    assert g.sheet_get("sh", "B2") == "65", g.sheet_get("sh", "B2")
    assert g.sheet_get("sh", "D1") == "70", g.sheet_get("sh", "D1")
    assert g.sheet_set("sh", "Z99", "out") is False
    assert g.sheet_get("sh", "bogus") is None
    assert g.sheet_clear("sh")
    assert g.grid_ctrl_get("sh", 0, 0) == ""
    assert g.sheet_to_csv is not None and g.sheet_raw is not None
check("spreadsheet formulas + refs + errors", spreadsheet_checks)

def orphan_check():
    g.window_open(name="MaskWin", title="Mask", size=(400, 200))
    g.box(name="mrow", owner="MaskWin", orientation="horizontal", expand=True)
    g.masked_input(name="mtxt", owner="mrow", mask="!!!-bad-mask", placeholder="x")
    kids = g.view("mrow").GetChildren()
    assert len(kids) == 1, [type(c).__name__ for c in kids]
    assert isinstance(g.widget_get("mtxt"), wx.TextCtrl)
check("masked_input leaves no orphan on bad mask", orphan_check)

def script_mode_check():
    import subprocess, tempfile
    # 'python yabgui.py' must reach the MainLoop with no traceback (catches
    # entry-point-before-definition ordering bugs that imports never hit).
    env = dict(os.environ)
    with open(os.devnull, "w") as devnull:
        proc = subprocess.Popen([sys.executable, "yabgui.py"],
                                cwd=os.path.dirname(os.path.abspath(__file__)),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                env=env, text=True)
        try:
            time.sleep(8)
            crashed = proc.poll() is not None
            if crashed:
                out, err = proc.communicate()
                raise AssertionError("yabgui.py exited early:\n" + (err or out)[-800:])
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
check("python yabgui.py runs as a script", script_mode_check)

def image_api_check():
    import tempfile
    # Off-screen image generation API: create, draw, save, verify PNG, free.
    tmp = tempfile.mkdtemp(prefix="yabgui_img_")
    p1 = os.path.join(tmp, "smoke.png")
    p2 = os.path.join(tmp, "smoke.jpg")
    ok = g.image_new("t1", 120, 80, "#1e293b")
    assert ok, "image_new returned False"
    assert g.image_text("t1", 10, 10, "smoke", "#ffffff", 12, True)
    assert g.image_rect("t1", 5, 40, 30, 20, "#ef4444", True)
    assert g.image_circle("t1", 90, 40, 15, "#facc15", True)
    assert g.image_line("t1", 0, 79, 119, 79, "#22c55e", 2)
    assert g.image_save("t1", p1) and os.path.isfile(p1) and os.path.getsize(p1) > 0
    assert g.image_save("t1", p2, "jpg") and os.path.isfile(p2) and os.path.getsize(p2) > 0
    assert g.image_free("t1")
    assert not g.image_save("t1", p1), "save after free must fail"
    # Drawing on a non-existent name is a guarded no-op, not a crash.
    assert not g.image_rect("missing", 0, 0, 5, 5)
    # Saved file loads back into an image() widget inside a real window.
    g.window_open(name="t1_win", title="img api")
    w = g.image(name="t1_view", owner="t1_win", path=p1)
    assert w is not None
    g.window_close("t1_win")
check("image_new/text/rect/circle/line/save/free API", image_api_check)

def autofit_shrink_check():
    # autofit=true frames must fit content both ways, respect a manual
    # enlargement, and never snap a user-shrunk window down.
    g.window_open(name="ShrinkWin", title="Shrink", size=(800, 600), autofit=True)
    g.text(name="shrink_lbl", owner="ShrinkWin", text="hello world, this is content")
    g.button(name="shrink_btn", owner="ShrinkWin", text="OK button")
    g.refresh("ShrinkWin")
    fr = g.frame("ShrinkWin")
    fitted = tuple(fr.GetSize())
    assert fitted[0] < 800, f"autofit must shrink to content, got {fitted}"
    g.window_set("ShrinkWin", "size", (900, 700))
    g.refresh("ShrinkWin")
    assert fr.GetSize() == (900, 700), fr.GetSize()
    g.window_set("ShrinkWin", "size", (400, 300))
    g.refresh("ShrinkWin")
    assert fr.GetSize() == (400, 300), fr.GetSize()
    assert g.window_autofit("ShrinkWin") is True
    assert tuple(fr.GetSize()) == fitted, fr.GetSize()
    g.window_close("ShrinkWin")
check("autofit fits both ways, respects manual resize", autofit_shrink_check)

def editor_wrap_check():
    g.window_open(name="WrapWin", title="Wrap")
    ed = g.editor(name="wrap_ed", owner="WrapWin", value="a\nb\nc")
    assert ed is not None
    assert g.editor_set_wrap("wrap_ed", "word") is True
    assert g.editor_set_wrap("wrap_ed", "none") is True
    assert g.editor_set_wrap("missing_ed", "word") is False
    g.window_close("WrapWin")
check("editor_set_wrap word/none/guards", editor_wrap_check)

def tabview_set_text_check():
    g.window_open(name="TvWin", title="Tabs")
    g.tabview("tv", owner="TvWin")
    g.tabview_add("tv_p1", "tv", text="Alpha")
    g.tabview_add("tv_p2", "tv", text="Beta")
    assert g.tabview_text("tv", 0) == "Alpha"
    assert g.tabview_set_text("tv", 0, "Alpha *") is True
    assert g.tabview_text("tv", 0) == "Alpha *"
    assert g.tabview_set_text("tv", 9, "Nope") is False
    g.window_close("TvWin")
check("tabview_set_text rename + guards", tabview_set_text_check)

def editor_language_check():
    g.window_open(name="LangWin", title="Lang")
    ed = g.editor(name="lang_ed", owner="LangWin", value="FUNCTION F()\n",
                  language="text")
    assert ed is not None
    assert g.editor_get_language("lang_ed") == "text"
    assert g.editor_set_language("lang_ed", "pylua") is True
    assert g.editor_get_language("lang_ed") == "pylua"
    assert g.editor_set_language("lang_ed", "json") is True
    assert g.editor_get_language("lang_ed") == "json"
    assert g.editor_set_language("lang_ed", "klingon") is False
    g.window_close("LangWin")
check("editor_set_language pylua/text + tracking", editor_language_check)

def editor_gutter_check():
    g.window_open(name="GutWin", title="Gutter")
    ed = g.editor(name="gut_ed", owner="GutWin", value="a\nb\nc")
    assert ed is not None
    assert g.editor_set_linenums("gut_ed", False) is True
    assert g.editor_set_linenums("gut_ed", True) is True
    assert g.editor_set_fold("gut_ed", True) is True
    assert g.editor_set_fold("gut_ed", False) is True
    g.editor_set_breakpoints("gut_ed", True)
    assert g.editor_breakpoints("gut_ed") == []
    g.editor_toggle_breakpoint("gut_ed", 1)
    assert g.editor_breakpoints("gut_ed") == [1]
    g.editor_toggle_breakpoint("gut_ed", 1)
    assert g.editor_breakpoints("gut_ed") == []
    g.window_close("GutWin")
check("editor gutters: linenums/fold/breakpoints", editor_gutter_check)



fails = [r for r in results if r[1] == "FAIL"]
for name, status, err in results:
    print(f"[{status:4}] {name}" + (f" -> {err}" if err else ""))
print("=== %d passed, %d failed ===" % (len(results) - len(fails), len(fails)))
sys.exit(1 if fails else 0)
