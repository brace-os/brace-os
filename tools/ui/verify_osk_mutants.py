import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WIDGETS_STV = ROOT / "ui" / "widgets" / "src" / "lib.stv"
RUNTIME_STV = ROOT / "ui" / "phone_runtime" / "src" / "lib.stv"
GFX2D_STV = ROOT / "ui" / "gfx2d" / "src" / "lib.stv"
SECURE_HUD_STV = ROOT / "ux" / "secure_hud" / "src" / "lib.stv"


def i32(x):
    v = int(x) & 0xFFFFFFFF
    return v - 0x100000000 if v >= 0x80000000 else v


def sat_add_i32(a, b):
    s = int(a) + int(b)
    if s > 2147483647:
        return 2147483647
    if s < -2147483648:
        return -2147483648
    return s


def sat_sub_i32(a, b):
    return sat_add_i32(int(a), -int(b))


def sat_mul_i32(a, b):
    p = int(a) * int(b)
    if p > 2147483647:
        return 2147483647
    if p < -2147483648:
        return -2147483648
    return p


def stv_div(a, b):
    a = int(a)
    b = int(b)
    if (a < 0) ^ (b < 0):
        return -(abs(a) // abs(b))
    return a // b


def extract_u32_const(src, name):
    m = re.search(rf"pub\s+const\s+{re.escape(name)}\s*:\s*(?:u32|usize)\s*=\s*(\d+)(?:u32|usize)\s*;", src)
    if not m:
        raise ValueError(f"missing const {name}")
    return int(m.group(1))


def extract_fn_body(src, fn_name):
    m = re.search(rf"(?:pub\s+)?fn\s+{re.escape(fn_name)}\s*\(", src)
    if not m:
        raise ValueError(f"missing function {fn_name}")
    brace_start = src.find("{", m.end())
    if brace_start < 0:
        raise ValueError(f"missing body for {fn_name}")
    depth = 0
    for idx in range(brace_start, len(src)):
        ch = src[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src[brace_start + 1:idx]
    raise ValueError(f"unclosed body for {fn_name}")


def parse_match_u8_to_u32(body):
    table = {}
    for m in re.finditer(r"(\d+)u8\s*=>\s*\{\s*return\s+(\d+)u32\s*;\s*\}", body):
        table[int(m.group(1))] = int(m.group(2))
    return table


def parse_row_char_table(body):
    layers = {}
    for lm in re.finditer(r"OskLayer\.(\w+)\s*=>\s*\{\s*match\s+col\s*\{", body):
        lname = lm.group(1)
        brace_start = lm.end() - 1
        depth = 0
        end_idx = brace_start
        for idx in range(brace_start, len(body)):
            if body[idx] == "{":
                depth += 1
            elif body[idx] == "}":
                depth -= 1
                if depth == 0:
                    end_idx = idx
                    break
        mbody = body[brace_start + 1:end_idx]
        mapping = {}
        default_val = None
        for arm in re.finditer(r"(\d+)i32\s*=>\s*\{\s*return\s+(\d+)u8\s*;\s*\}", mbody):
            mapping[int(arm.group(1))] = int(arm.group(2))
        dm = re.search(r"_\s*=>\s*\{\s*return\s+(\d+)u8\s*;\s*\}", mbody)
        if dm:
            default_val = int(dm.group(1))
        layers[lname] = (mapping, default_val)
    return layers


def scale_dp(scale_q8, dp):
    sc = 256 if scale_q8 == 0 else (65536 if scale_q8 > 65536 else scale_q8)
    prod = int(dp) * int(sc)
    rounded = stv_div(prod + 128, 256) if prod >= 0 else stv_div(prod - 128, 256)
    return i32(max(-2147483648, min(2147483647, rounded)))


def dp_min(scale_q8, dp_val, min_px):
    px = scale_dp(scale_q8, dp_val)
    return min_px if px < min_px else px


def rect_contains_pt(r, px, py):
    rx, ry, rw, rh = r
    if rw <= 0 or rh <= 0:
        return False
    return rx <= px < rx + rw and ry <= py < ry + rh


class OskModel:
    def __init__(self, widgets_src, runtime_src, secure_hud_src):
        self.widgets_src = widgets_src
        self.runtime_src = runtime_src
        self.secure_hud_src = secure_hud_src
        self.z_osk = extract_u32_const(widgets_src, "Z_OSK_OVERLAY")
        self.max_bytes = extract_u32_const(widgets_src, "OSK_INPUT_MAX_BYTES")
        self.z_ime = extract_u32_const(secure_hud_src, "Z_IME_KEYBOARD")
        self.z_qs = extract_u32_const(secure_hud_src, "Z_QUICK_SETTINGS")
        self.z_perm = extract_u32_const(secure_hud_src, "Z_SYSTEM_PERMISSION")
        self.z_hud = extract_u32_const(secure_hud_src, "Z_SYSTEM_HUD")

        kc_body = extract_fn_body(widgets_src, "osk_linux_keycode_for_ascii")
        self.keycode_map = parse_match_u8_to_u32(kc_body)

        shift_body = extract_fn_body(widgets_src, "osk_ascii_needs_shift")
        self.shift_upper_guard = "ch >= 65u8 && ch <= 90u8" in shift_body
        self.shift_sym_set = set()
        for sm in re.finditer(r"(\d+)u8\s*=>\s*\{\s*return\s+true\s*;\s*\}", shift_body):
            self.shift_sym_set.add(int(sm.group(1)))

        self.row0_tbl = parse_row_char_table(extract_fn_body(widgets_src, "osk_row0_char"))
        self.row1_tbl = parse_row_char_table(extract_fn_body(widgets_src, "osk_row1_char"))
        self.row2_tbl = parse_row_char_table(extract_fn_body(widgets_src, "osk_row2_char"))

        panel_body = extract_fn_body(widgets_src, "osk_panel_rect")
        m_pct = re.search(r"raw_h\s*=\s*\(\(\(sh as i64\)\s*\*\s*(\d+)i64\)\s*/\s*100i64\)", panel_body)
        if not m_pct:
            raise ValueError("missing raw_h percentage in osk_panel_rect")
        self.panel_pct = int(m_pct.group(1))
        m_res = re.search(r"gesture_reserve\s*=\s*dp_min\(\*surf,\s*(\d+)i32,\s*(\d+)i32\)", panel_body)
        if not m_res:
            raise ValueError("missing gesture_reserve in osk_panel_rect")
        self.gesture_reserve_dp = (int(m_res.group(1)), int(m_res.group(2)))
        self.has_half_clamp = "max_by_sh = sh -| gesture_reserve -| half_sh" in panel_body

        eff_body = extract_fn_body(widgets_src, "osk_effective_visible")
        self.perm_suppresses = bool(re.search(r"if\s+show_permission_sheet\s*\{\s*return\s+false\s*;\s*\}", eff_body))

        push_body = extract_fn_body(widgets_src, "push_key")
        m_cap = re.search(r"if\s+self\.len\s*>=\s*(OSK_INPUT_MAX_BYTES|\d+usize)", push_body)
        if not m_cap:
            raise ValueError("missing clamp check in push_key")
        self.push_cap = self.max_bytes if m_cap.group(1) == "OSK_INPUT_MAX_BYTES" else int(m_cap.group(1).replace("usize", ""))

        bs_body = extract_fn_body(widgets_src, "backspace")
        self.bs_guards_zero = bool(re.search(r"if\s+self\.len\s*==\s*0usize\s*\{\s*return\s+false\s*;\s*\}", bs_body))

        tap_body = extract_fn_body(widgets_src, "osk_handle_tap")
        self.dismiss_hides = "is_dismiss: true" in tap_body and bool(
            re.search(r"osk_topbar_dismiss_rect\(.*?\)\s*\{\s*state\.visible\s*=\s*false\s*;", tap_body, re.S)
        )
        self.shift_to_upper = "OskLayer.Lower => { state.layer = OskLayer.Upper; }" in tap_body
        self.sym_toggles = "OskLayer.UrlSymbols => { state.layer = OskLayer.Lower; }" in tap_body

        rt_render_body = extract_fn_body(runtime_src, "runtime_render_frame")
        self.rt_renders_osk_guarded = (
            "widgets.osk_effective_visible(&rt.osk, rt.view_model.show_permission_sheet)" in rt_render_body
            and "widgets.draw_osk_overlay(&rt.surf, fb, &rt.osk, &rt.palette);" in rt_render_body
        )
        osk_pos = rt_render_body.find("draw_osk_overlay")
        app_pos = rt_render_body.find("render_active_app_layer")
        shade_pos = rt_render_body.find("render_quick_settings_shade_z500")
        hud_pos = rt_render_body.find("render_status_bar_and_privacy_capsule_z1000")
        self.rt_z_order_ok = 0 <= app_pos < osk_pos < shade_pos < hud_pos

        rt_key_body = extract_fn_body(runtime_src, "handle_key_command")
        self.rt_key_107_toggles = bool(re.search(r"107u8\s*=>\s*\{.*?rt\.osk\.visible\s*=\s*!rt\.osk\.visible", rt_key_body, re.S))
        rt_tap_body = extract_fn_body(runtime_src, "handle_tap")
        self.rt_routes_osk_tap = (
            "widgets.osk_effective_visible(&rt.osk, rt.view_model.show_permission_sheet)" in rt_tap_body
            and "widgets.osk_handle_tap(&mut rt.osk, &rt.surf, x, y)" in rt_tap_body
        )

    def linux_keycode_for_ascii(self, ch):
        lower = ch + 32 if 65 <= ch <= 90 else ch
        return self.keycode_map.get(lower, 0)

    def ascii_needs_shift(self, ch):
        if self.shift_upper_guard and 65 <= ch <= 90:
            return True
        return ch in self.shift_sym_set

    def row_char(self, tbl, layer, col):
        mapping, default_val = tbl[layer]
        return mapping.get(col, default_val)

    def top_hud_bottom_px(self, scale_q8):
        return sat_add_i32(dp_min(scale_q8, 10, 4), dp_min(scale_q8, 32, 22))

    def gesture_bar_top_px(self, sh, scale_q8):
        return sat_sub_i32(sh, dp_min(scale_q8, 14, 6))

    def panel_rect(self, sw, sh, scale_q8):
        margin = dp_min(scale_q8, 6, 2)
        reserve = dp_min(scale_q8, self.gesture_reserve_dp[0], self.gesture_reserve_dp[1])
        raw_h = stv_div(sh * self.panel_pct, 100)
        if self.has_half_clamp:
            max_by_sh = sat_sub_i32(sat_sub_i32(sh, reserve), stv_div(sh, 2))
            panel_h = raw_h if raw_h < max_by_sh else (max_by_sh if max_by_sh > 0 else 0)
        else:
            panel_h = raw_h
        panel_y = sat_sub_i32(sat_sub_i32(sh, reserve), panel_h)
        panel_w = sat_sub_i32(sw, sat_mul_i32(margin, 2))
        return (margin, panel_y, panel_w if panel_w > 0 else 0, panel_h)

    def band_rect(self, panel, scale_q8, band_idx):
        px, py, pw, ph = panel
        pad = dp_min(scale_q8, 6, 3)
        row_gap = dp_min(scale_q8, 5, 2)
        ix = sat_add_i32(px, pad)
        iw = sat_sub_i32(pw, pad * 2)
        iy = sat_add_i32(py, pad)
        total_h = ph - (pad * 2) - (row_gap * 4)
        pct_bar = stv_div(total_h * 18, 100)
        min_bar = row_gap * 12
        cap_bar = stv_div(total_h, 3)
        pref_bar = pct_bar if pct_bar > min_bar else min_bar
        bar_h = pref_bar if pref_bar < cap_bar else cap_bar
        key_h = stv_div(total_h - bar_h, 4)
        if band_idx <= 0:
            return (ix, iy, iw, bar_h)
        k_idx = 4 if band_idx > 4 else band_idx
        y = iy + bar_h + row_gap + (k_idx - 1) * (key_h + row_gap)
        return (ix, y, iw, key_h)

    def span_rect(self, band, key_gap, start_pct, end_pct, trim_right):
        bx, by, bw, bh = band
        x0 = bx + stv_div(bw * start_pct, 100)
        x1 = bx + stv_div(bw * end_pct, 100)
        raw_w = x1 - x0
        w = raw_w - key_gap if trim_right else raw_w
        return (x0, by, w if w > 0 else 0, bh)

    def equal_key_rect(self, band, key_gap, idx, count):
        bx, by, bw, bh = band
        x0 = bx + stv_div(bw * idx, count)
        x1 = bx + stv_div(bw * (idx + 1), count)
        raw_w = x1 - x0
        w = raw_w - (key_gap if idx + 1 < count else 0)
        return (x0, by, w if w > 0 else 0, bh)

    def row2_key_rect(self, band, key_gap, idx):
        if idx == 0:
            return self.span_rect(band, key_gap, 0, 16, True)
        if idx >= 8:
            return self.span_rect(band, key_gap, 85, 100, False)
        s = 16 + stv_div((idx - 1) * 69, 7)
        e = 16 + stv_div(idx * 69, 7)
        return self.span_rect(band, key_gap, s, e, True)

    def row3_key_rect(self, band, key_gap, idx):
        if idx == 0:
            return self.span_rect(band, key_gap, 0, 20, True)
        if idx == 1:
            return self.span_rect(band, key_gap, 20, 76, True)
        return self.span_rect(band, key_gap, 76, 100, False)

    def effective_visible(self, visible, show_permission_sheet):
        if self.perm_suppresses and show_permission_sheet:
            return False
        return visible

    def new_state(self, visible=True, layer="Lower"):
        return {
            "visible": visible,
            "layer": layer,
            "bytes": [0] * 128,
            "len": 0,
            "last_key": None,
        }

    def push_key(self, buf_bytes, buf_len, ch):
        if buf_len >= self.push_cap:
            return (buf_bytes, self.push_cap, False)
        if buf_len >= len(buf_bytes):
            return (buf_bytes, buf_len + 1, False)
        nxt = list(buf_bytes)
        nxt[buf_len] = ch & 0xFF
        return (nxt, buf_len + 1, True)

    def backspace(self, buf_bytes, buf_len):
        if not self.bs_guards_zero and buf_len == 0:
            return (buf_bytes, -1, True)
        if buf_len == 0:
            return (buf_bytes, 0, False)
        nxt = list(buf_bytes)
        pos = self.max_bytes - 1 if buf_len > self.max_bytes else buf_len - 1
        nxt[pos] = 0
        return (nxt, pos, True)

    def clear(self):
        return ([0] * 128, 0)

    def handle_tap(self, state, sw, sh, scale_q8, x, y):
        if not state["visible"]:
            return None
        panel = self.panel_rect(sw, sh, scale_q8)
        if not rect_contains_pt(panel, x, y):
            return None
        key_gap = dp_min(scale_q8, 4, 2)
        b0 = self.band_rect(panel, scale_q8, 0)
        if rect_contains_pt(self.span_rect(b0, 0, 82, 100, False), x, y):
            if self.dismiss_hides:
                state["visible"] = False
            out = (0, 1, False, False, True)
            state["last_key"] = out
            return out
        b1 = self.band_rect(panel, scale_q8, 1)
        for c0 in range(10):
            if rect_contains_pt(self.equal_key_rect(b1, key_gap, c0, 10), x, y):
                ch = self.row_char(self.row0_tbl, state["layer"], c0)
                state["bytes"], state["len"], _ = self.push_key(state["bytes"], state["len"], ch)
                out = (ch, self.linux_keycode_for_ascii(ch), False, False, False)
                state["last_key"] = out
                return out
        b2 = self.band_rect(panel, scale_q8, 2)
        for c1 in range(9):
            if rect_contains_pt(self.equal_key_rect(b2, key_gap, c1, 9), x, y):
                ch = self.row_char(self.row1_tbl, state["layer"], c1)
                state["bytes"], state["len"], _ = self.push_key(state["bytes"], state["len"], ch)
                out = (ch, self.linux_keycode_for_ascii(ch), False, False, False)
                state["last_key"] = out
                return out
        b3 = self.band_rect(panel, scale_q8, 3)
        if rect_contains_pt(self.row2_key_rect(b3, key_gap, 0), x, y):
            if state["layer"] == "Lower":
                state["layer"] = "Upper" if self.shift_to_upper else "Lower"
            elif state["layer"] == "Upper":
                state["layer"] = "Lower"
            else:
                state["layer"] = "Upper"
            out = (0, 42, False, False, False)
            state["last_key"] = out
            return out
        for c2 in range(7):
            if rect_contains_pt(self.row2_key_rect(b3, key_gap, c2 + 1), x, y):
                ch = self.row_char(self.row2_tbl, state["layer"], c2)
                state["bytes"], state["len"], _ = self.push_key(state["bytes"], state["len"], ch)
                out = (ch, self.linux_keycode_for_ascii(ch), False, False, False)
                state["last_key"] = out
                return out
        if rect_contains_pt(self.row2_key_rect(b3, key_gap, 8), x, y):
            state["bytes"], state["len"], _ = self.backspace(state["bytes"], state["len"])
            out = (8, 14, False, True, False)
            state["last_key"] = out
            return out
        b4 = self.band_rect(panel, scale_q8, 4)
        if rect_contains_pt(self.row3_key_rect(b4, key_gap, 0), x, y):
            if state["layer"] == "UrlSymbols":
                state["layer"] = "Lower" if self.sym_toggles else "UrlSymbols"
            else:
                state["layer"] = "UrlSymbols"
            out = (0, 0, False, False, False)
            state["last_key"] = out
            return out
        if rect_contains_pt(self.row3_key_rect(b4, key_gap, 1), x, y):
            state["bytes"], state["len"], _ = self.push_key(state["bytes"], state["len"], 32)
            out = (32, self.linux_keycode_for_ascii(32), False, False, False)
            state["last_key"] = out
            return out
        if rect_contains_pt(self.row3_key_rect(b4, key_gap, 2), x, y):
            out = (10, self.linux_keycode_for_ascii(10), True, False, False)
            state["last_key"] = out
            return out
        return None


def rect_center(r):
    return (r[0] + r[2] // 2, r[1] + r[3] // 2)


def run_suite(model):
    assert model.z_osk == 400, f"expected Z_OSK_OVERLAY=400, got {model.z_osk}"
    assert model.z_osk == model.z_ime, "Z_OSK_OVERLAY must match Z_IME_KEYBOARD"
    assert model.z_osk < model.z_qs, "Z_OSK_OVERLAY must be < Z_QUICK_SETTINGS"
    assert model.z_osk < model.z_perm, "Z_OSK_OVERLAY must be < Z_SYSTEM_PERMISSION"
    assert model.z_osk < model.z_hud, "Z_OSK_OVERLAY must be < Z_SYSTEM_HUD"
    assert model.max_bytes == 128, f"expected OSK_INPUT_MAX_BYTES=128, got {model.max_bytes}"

    assert model.rt_renders_osk_guarded, "runtime_render_frame must guard draw_osk_overlay with osk_effective_visible"
    assert model.rt_z_order_ok, "runtime_render_frame Z-order invalid"
    assert model.rt_key_107_toggles, "KeyCommand(107u8) must toggle rt.osk.visible"
    assert model.rt_routes_osk_tap, "handle_tap must route taps inside osk_panel_rect"

    assert model.effective_visible(True, True) is False, "permission sheet must suppress OSK"
    assert model.effective_visible(True, False) is True, "OSK should be visible without permission sheet"
    assert model.effective_visible(False, False) is False, "hidden OSK must remain hidden"

    resolutions = (
        (1080, 2340, 720),
        (540, 1170, 360),
        (320, 640, 256),
        (360, 800, 256),
        (720, 1600, 512),
        (1080, 2400, 768),
    )
    for sw, sh, sc in resolutions:
        panel = model.panel_rect(sw, sh, sc)
        px, py, pw, ph = panel
        hud_bot = model.top_hud_bottom_px(sc)
        gest_top = model.gesture_bar_top_px(sh, sc)
        assert pw > 0 and ph > 0, f"empty panel at {sw}x{sh}"
        assert py >= hud_bot, f"panel y={py} overlaps HUD bottom={hud_bot} at {sw}x{sh}"
        assert py + ph <= gest_top, f"panel bottom={py + ph} overlaps gesture bar top={gest_top} at {sw}x{sh}"
        assert px >= 0 and px + pw <= sw, f"panel X out of bounds at {sw}x{sh}"

    expected_keycodes = {
        ord("a"): 30,
        ord("A"): 30,
        ord("q"): 16,
        ord("p"): 25,
        ord("l"): 38,
        ord("z"): 44,
        ord("m"): 50,
        ord("1"): 2,
        ord("2"): 3,
        ord("3"): 4,
        ord("4"): 5,
        ord("5"): 6,
        ord("6"): 7,
        ord("7"): 8,
        ord("8"): 9,
        ord("9"): 10,
        ord("0"): 11,
        ord("-"): 12,
        ord("_"): 12,
        ord("="): 13,
        ord("."): 52,
        ord("/"): 53,
        ord("?"): 53,
        ord(":"): 39,
        ord(" "): 57,
        10: 28,
        8: 14,
    }
    for ch, kc in expected_keycodes.items():
        got = model.linux_keycode_for_ascii(ch)
        assert got == kc, f"keycode mismatch for {ch}: got {got}, expected {kc}"

    for ch in ("A", "M", "Z", "_", "+", ":", "?", "&", "@", "#", "%", "~", "!"):
        assert model.ascii_needs_shift(ord(ch)) is True, f"expected shift for {ch!r}"
    for ch in ("a", "m", "z", ".", "/", "0", "9", "-", "=", ";", ",", " "):
        assert model.ascii_needs_shift(ord(ch)) is False, f"unexpected shift for {ch!r}"

    golden_targets = ((1080, 2340, 720), (540, 1170, 360))
    for sw, sh, sc in golden_targets:
        panel = model.panel_rect(sw, sh, sc)
        key_gap = dp_min(sc, 4, 2)
        b0 = model.band_rect(panel, sc, 0)
        b1 = model.band_rect(panel, sc, 1)
        b2 = model.band_rect(panel, sc, 2)
        b3 = model.band_rect(panel, sc, 3)
        b4 = model.band_rect(panel, sc, 4)

        st = model.new_state(True, "Lower")
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.equal_key_rect(b1, key_gap, 0, 10)))
        assert out == (ord("q"), 16, False, False, False), f"bad Lower q: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.equal_key_rect(b2, key_gap, 0, 9)))
        assert out == (ord("a"), 30, False, False, False), f"bad Lower a: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row2_key_rect(b3, key_gap, 0)))
        assert out == (0, 42, False, False, False) and st["layer"] == "Upper", f"Shift failed: {out} {st['layer']}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.equal_key_rect(b1, key_gap, 0, 10)))
        assert out == (ord("Q"), 16, False, False, False), f"bad Upper Q: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.equal_key_rect(b2, key_gap, 7, 9)))
        assert out == (ord("K"), 37, False, False, False), f"bad Upper K: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row2_key_rect(b3, key_gap, 1)))
        assert out == (ord("Z"), 44, False, False, False), f"bad Upper Z: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row2_key_rect(b3, key_gap, 0)))
        assert st["layer"] == "Lower", "second Shift must return to Lower"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row3_key_rect(b4, key_gap, 0)))
        assert st["layer"] == "UrlSymbols", "Sym must enter UrlSymbols"

        url_syms = [
            (b2, 0, 9, "/", 53, True),
            (b2, 1, 9, ":", 39, True),
            (b2, 2, 9, ".", 52, True),
            (b2, 3, 9, "-", 12, True),
            (b2, 4, 9, "_", 12, True),
            (b2, 5, 9, "?", 53, True),
            (b2, 6, 9, "=", 13, True),
        ]
        for band, idx, cnt, ch_s, kc, eq in url_syms:
            r = model.equal_key_rect(band, key_gap, idx, cnt)
            out = model.handle_tap(st, sw, sh, sc, *rect_center(r))
            assert out == (ord(ch_s), kc, False, False, False), f"bad UrlSymbols {ch_s}: {out}"
        for d_idx in range(10):
            r = model.equal_key_rect(b1, key_gap, d_idx, 10)
            exp_ch = "1234567890"[d_idx]
            exp_kc = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11][d_idx]
            out = model.handle_tap(st, sw, sh, sc, *rect_center(r))
            assert out == (ord(exp_ch), exp_kc, False, False, False), f"bad digit {exp_ch}: {out}"

        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row3_key_rect(b4, key_gap, 1)))
        assert out == (32, 57, False, False, False), f"bad Space: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row2_key_rect(b3, key_gap, 8)))
        assert out == (8, 14, False, True, False), f"bad Backspace: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row3_key_rect(b4, key_gap, 2)))
        assert out == (10, 28, True, False, False), f"bad Enter: {out}"
        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.row3_key_rect(b4, key_gap, 0)))
        assert st["layer"] == "Lower", "ABC must return to Lower"
        assert bytes(st["bytes"][:st["len"]]).decode("ascii") == "qaQKZ/:.-_?=1234567890", f"unexpected typed buffer at {sw}x{sh}"

        out = model.handle_tap(st, sw, sh, sc, *rect_center(model.span_rect(b0, 0, 82, 100, False)))
        assert out == (0, 1, False, False, True) and st["visible"] is False, f"Dismiss failed at {sw}x{sh}"
        assert model.handle_tap(st, sw, sh, sc, *rect_center(model.equal_key_rect(b1, key_gap, 0, 10))) is None

        assert model.handle_tap(model.new_state(True, "Lower"), sw, sh, sc, sw // 2, 10) is None

    buf = [0] * 128
    blen = 0
    buf, blen, ok = model.backspace(buf, blen)
    assert blen == 0 and ok is False, f"empty backspace failed: len={blen} ok={ok}"
    for i in range(150):
        buf, blen, ok = model.push_key(buf, blen, 65 + (i % 26))
        if i < 128:
            assert ok is True and blen == i + 1
        else:
            assert ok is False and blen == 128
    assert blen == 128, f"expected clamp at 128, got {blen}"
    buf, blen, ok = model.backspace(buf, blen)
    assert blen == 127 and ok is True
    buf, blen = model.clear()
    assert blen == 0 and all(b == 0 for b in buf)


def mutate_once(src, old, new, label):
    if old not in src:
        raise RuntimeError(f"mutant anchor missing for {label}")
    return src.replace(old, new, 1)


def main():
    widgets_src = WIDGETS_STV.read_text(encoding="utf-8")
    runtime_src = RUNTIME_STV.read_text(encoding="utf-8")
    secure_hud_src = SECURE_HUD_STV.read_text(encoding="utf-8")

    baseline = OskModel(widgets_src, runtime_src, secure_hud_src)
    run_suite(baseline)
    print("[OSK-GOLDEN] baseline checks PASS (1080x2340@720, 540x1170@360, 320x640@256)")

    mutants = [
        ("M01_z_osk_equals_permission", "widgets", "pub const Z_OSK_OVERLAY: u32 = 400u32;", "pub const Z_OSK_OVERLAY: u32 = 600u32;"),
        ("M02_z_osk_above_hud", "widgets", "pub const Z_OSK_OVERLAY: u32 = 400u32;", "pub const Z_OSK_OVERLAY: u32 = 1001u32;"),
        ("M03_permission_sheet_no_suppress", "widgets", "if show_permission_sheet {\n        return false;\n    }", "if show_permission_sheet {\n        return state.visible;\n    }"),
        ("M04_panel_overlaps_top_hud", "widgets", "let raw_h = (((sh as i64) * 36i64) / 100i64) as% i32;\n    let half_sh = sh / 2i32;\n    let max_by_sh = sh -| gesture_reserve -| half_sh;", "let raw_h = (((sh as i64) * 95i64) / 100i64) as% i32;\n    let half_sh = sh / 2i32;\n    let disabled = sh -| gesture_reserve -| half_sh;"),
        ("M05_panel_overlaps_gesture_bar", "widgets", "let gesture_reserve = dp_min(*surf, 20i32, 10i32);", "let gesture_reserve = dp_min(*surf, 4i32, 2i32);"),
        ("M06_buffer_no_clamp_128", "widgets", "if self.len >= OSK_INPUT_MAX_BYTES {", "if self.len >= 256usize {"),
        ("M07_backspace_empty_underflow", "widgets", "if self.len == 0usize {\n            return false;\n        }", "let unused_len = self.len;"),
        ("M08_wrong_keycode_a", "widgets", "97u8 => { return 30u32; }", "97u8 => { return 31u32; }"),
        ("M09_wrong_keycode_enter", "widgets", "10u8 => { return 28u32; }", "10u8 => { return 29u32; }"),
        ("M10_wrong_keycode_slash", "widgets", "47u8 => { return 53u32; }", "47u8 => { return 54u32; }"),
        ("M11_wrong_keycode_dot", "widgets", "46u8 => { return 52u32; }", "46u8 => { return 50u32; }"),
        ("M12_dismiss_does_not_hide", "widgets", "if gfx2d.rect_contains_pt(osk_topbar_dismiss_rect(b0, key_gap), x_px, y_px) {\n        state.visible = false;", "if gfx2d.rect_contains_pt(osk_topbar_dismiss_rect(b0, key_gap), x_px, y_px) {\n        state.visible = true;"),
        ("M13_shift_no_upper", "widgets", "OskLayer.Lower => { state.layer = OskLayer.Upper; }", "OskLayer.Lower => { state.layer = OskLayer.Lower; }"),
        ("M14_runtime_missing_osk_guard", "runtime", "if !is_lock_screen_active(rt) && widgets.osk_effective_visible(&rt.osk, rt.view_model.show_permission_sheet) {", "if !is_lock_screen_active(rt) && rt.osk.visible {"),
        ("M15_shift_missing_colon", "widgets", "58u8 => { return true; }", "58u8 => { return false; }"),
        ("M16_shift_missing_upper_range", "widgets", "if ch >= 65u8 && ch <= 90u8 {", "if false {"),
        ("M17_shift_marks_slash", "widgets", "33u8 => { return true; }", "33u8 => { return true; }\n        47u8 => { return true; }"),
    ]

    killed = 0
    for name, target, old, new in mutants:
        w_src = widgets_src
        r_src = runtime_src
        if target == "widgets":
            w_src = mutate_once(w_src, old, new, name)
        else:
            r_src = mutate_once(r_src, old, new, name)
        m = OskModel(w_src, r_src, secure_hud_src)
        survived = False
        try:
            run_suite(m)
            survived = True
        except AssertionError:
            killed += 1
            print(f"[OSK-MUTANT] KILLED {name}")
        if survived:
            print(f"[OSK-MUTANT] SURVIVED {name}", file=sys.stderr)
            return 1

    print(f"[OSK-MUTANT] summary: {killed}/{len(mutants)} killed PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
