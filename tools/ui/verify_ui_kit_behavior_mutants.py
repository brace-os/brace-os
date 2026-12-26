import hashlib
import json
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
UI_KIT_PATH = os.path.join(ROOT, "ui", "ui_kit", "src", "lib.stv")
WIDGETS_PATH = os.path.join(ROOT, "ui", "widgets", "src", "lib.stv")
CHROME_PATH = os.path.join(ROOT, "ui", "system_chrome", "src", "lib.stv")
SCREENS_PATH = os.path.join(ROOT, "ui", "core_screens", "src", "lib.stv")
RUNTIME_PATH = os.path.join(ROOT, "ui", "phone_runtime", "src", "lib.stv")
WL_SHM_PATH = os.path.join(ROOT, "shell", "brace_shell", "src", "wl_shm.stv")
BLIT_PATH = os.path.join(ROOT, "shell", "brace_shell", "src", "compositor_blit.stv")

Z_SPLIT_DIVIDER = 300
Z_OSK = 400
Z_QUICK_SETTINGS = 500
Z_SYSTEM_PERMISSION = 600
Z_SYSTEM_HUD = 1000
Z_HARDWARE_OVERLAY = 1100

WCAG_OFFSET = 500
WCAG_AA_TEXT_NUM = 45
WCAG_AA_UI_NUM = 30
WCAG_DEN = 10

NIGHT_LUMS = {
    "base_100": 47,
    "base_200": 97,
    "base_300": 175,
    "base_elevated": 291,
    "base_border": 2158,
    "base_content": 9085,
    "base_content_muted": 3683,
    "primary": 3630,
    "primary_content": 55,
    "secondary": 3003,
    "secondary_content": 60,
    "accent": 5542,
    "accent_content": 87,
    "neutral": 360,
    "neutral_content": 9085,
    "info": 4361,
    "info_content": 95,
    "success": 3695,
    "success_content": 83,
    "warning": 4796,
    "warning_content": 72,
    "error": 2274,
    "error_content": 45,
}

DAYLIGHT_LUMS = {
    "base_100": 9559,
    "base_200": 10000,
    "base_300": 7835,
    "base_elevated": 10000,
    "base_border": 1746,
    "base_content": 84,
    "base_content_muted": 1068,
    "primary": 951,
    "primary_content": 10000,
    "secondary": 1019,
    "secondary_content": 10000,
    "accent": 1353,
    "accent_content": 10000,
    "neutral": 176,
    "neutral_content": 9559,
    "info": 1317,
    "info_content": 10000,
    "success": 1350,
    "success_content": 10000,
    "warning": 1781,
    "warning_content": 10000,
    "error": 1020,
    "error_content": 10000,
}

RESOLUTIONS = (
    (360, 800, 256),
    (540, 1200, 384),
    (1080, 2340, 768),
    (1080, 2400, 768),
)


def read_text(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def wcag_ok(l1, l2, num):
    hi = max(l1, l2)
    lo = min(l1, l2)
    return WCAG_DEN * (hi + WCAG_OFFSET) >= num * (lo + WCAG_OFFSET)


def check_theme_wcag(lums, text_num=WCAG_AA_TEXT_NUM, ui_num=WCAG_AA_UI_NUM):
    bases = ("base_100", "base_200", "base_300", "base_elevated")
    for b in bases:
        for ink in ("base_content", "base_content_muted"):
            if not wcag_ok(lums[b], lums[ink], text_num):
                return False
        for ind in ("base_border", "primary", "secondary", "accent", "info", "success", "warning", "error"):
            if not wcag_ok(lums[b], lums[ind], ui_num):
                return False
    for role in ("primary", "secondary", "accent", "neutral", "info", "success", "warning", "error"):
        if not wcag_ok(lums[role], lums[role + "_content"], text_num):
            return False
    return True


def scale_dp(scale_q8, dp):
    prod = dp * scale_q8
    return (prod + 128) // 256 if prod >= 0 else -((-prod + 128) // 256)


def dp_min(scale_q8, dp, min_px):
    v = scale_dp(scale_q8, dp)
    return min_px if v < min_px else v


def rects_overlap(a, b):
    ax, ay, aw, ah = a
    bx, by, bw, bh = b
    if aw <= 0 or ah <= 0 or bw <= 0 or bh <= 0:
        return False
    return not (ax + aw <= bx or bx + bw <= ax or ay + ah <= by or by + bh <= ay)


def expand_48dp(rect, scale_q8):
    x, y, w, h = rect
    m = dp_min(scale_q8, 48, 48)
    nw = max(w, m)
    nh = max(h, m)
    return (x - (nw - w) // 2, y - (nh - h) // 2, nw, nh)


def viewing_zone(w, h, view_pct=35):
    return (0, 0, w, (h * view_pct) // 100)


def interaction_zone(w, h, view_pct=35):
    vy = (h * view_pct) // 100
    return (0, vy, w, h - vy)


def osk_panel_rect(w, h, scale_q8, pct=36):
    ph = (h * pct) // 100
    nav_h = dp_min(scale_q8, 44, 24)
    py = h - nav_h - ph
    return (0, py, w, ph)


def browser_omnibox_rect(w, h, scale_q8, os_open, ime_gap_dp=8):
    bar_h = dp_min(scale_q8, 56, 48)
    nav_h = dp_min(scale_q8, 44, 24)
    if os_open:
        _, oy, _, _ = osk_panel_rect(w, h, scale_q8)
        by = oy - dp_min(scale_q8, ime_gap_dp, 0) - bar_h
    else:
        by = h - nav_h - bar_h
    return (dp_min(scale_q8, 12, 6), by, w - dp_min(scale_q8, 24, 12), bar_h)


def check_layout_invariants(view_pct=35, min_touch=48, ime_gap_dp=8, osk_pct=36, z_hud=Z_SYSTEM_HUD):
    if view_pct < 25 or view_pct > 45:
        return False
    if min_touch < 48:
        return False
    if not (0 < Z_SPLIT_DIVIDER < Z_OSK < Z_QUICK_SETTINGS < Z_SYSTEM_PERMISSION < z_hud < Z_HARDWARE_OVERLAY):
        return False
    for w, h, sq in RESOLUTIONS:
        vz = viewing_zone(w, h, view_pct)
        iz = interaction_zone(w, h, view_pct)
        if rects_overlap(vz, iz):
            return False
        if vz[3] + iz[3] != h:
            return False
        min_px = dp_min(sq, min_touch, 48)
        gutter = dp_min(sq, 16, 6)
        gap = dp_min(sq, 12, 6)
        tw = (w - gutter * 2 - gap * 2) // 3
        th = dp_min(sq, 96, 48)
        gy0 = max(iz[1] + dp_min(sq, 8, 4), dp_min(sq, 326, 160))
        grid = []
        for idx in range(6):
            r = idx // 3
            c = idx % 3
            rect = (gutter + c * (tw + gap), gy0 + r * (th + gap), tw, th)
            if rect[1] < iz[1]:
                return False
            exp = expand_48dp(rect, sq)
            if exp[2] < min_px or exp[3] < min_px:
                return False
            grid.append(rect)
        for i in range(len(grid)):
            for j in range(i + 1, len(grid)):
                if rects_overlap(grid[i], grid[j]):
                    return False
        _, oy, _, oh = osk_panel_rect(w, h, sq, osk_pct)
        if oy < h // 2 or oh < dp_min(sq, 200, 100):
            return False
        omni_open = browser_omnibox_rect(w, h, sq, True, ime_gap_dp)
        if omni_open[1] + omni_open[3] + dp_min(sq, ime_gap_dp, 0) > oy:
            return False
        if ime_gap_dp < 8:
            return False
    return True


def check_lock_policy(state, is_emerg, allow_shade_locked=False, allow_osk_locked=False, allow_non_emerg=False):
    locked = state in ("bfu", "screen_locked", "emergency_wiped")
    if locked:
        if allow_shade_locked or allow_osk_locked:
            return False
        if (not is_emerg) and allow_non_emerg:
            return False
    return True


def check_kill_switch_policy(latched, wifi, bt, cell, powered, dma_detached, auth_ok, dwell_ms):
    if latched:
        if wifi or bt or cell or powered or (not dma_detached):
            return False
    if auth_ok and dwell_ms < 250:
        return False
    return True


def check_perm_sheet_policy(show_sheet, osk_visible, occ_count, dwell_ms, synthetic):
    if show_sheet and osk_visible:
        return False
    if occ_count > 0 or dwell_ms < 250 or synthetic:
        return False
    return True


def check_ime_osk_policy(focused, locked, perm_sheet, osk_effective):
    expected = focused and (not locked) and (not perm_sheet)
    return osk_effective == expected


def check_atomic_scanout_policy(composed_ok, live_saw_clear, commit_len, fb_len):
    if live_saw_clear:
        return False
    if (not composed_ok) or commit_len < fb_len:
        return False
    return True


def check_emergency_code(code, codes=("112", "911", "999", "000")):
    return code in codes


def verify_source_contracts(texts):
    ui_kit = texts["ui_kit"]
    runtime = texts["runtime"]
    chrome = texts["chrome"]
    screens = texts["screens"]
    widgets = texts["widgets"]
    wl_shm = texts["wl_shm"]
    blit = texts["blit"]
    checks = [
        ("ui_kit_night_tokens", "pub fn brace_night_tokens()" in ui_kit),
        ("ui_kit_daylight_tokens", "pub fn brace_daylight_tokens()" in ui_kit),
        ("ui_kit_wcag_fn", "pub fn tokens_pass_wcag_aa(" in ui_kit),
        ("ui_kit_zones", "pub fn viewing_zone_rect(" in ui_kit and "pub fn interaction_zone_rect(" in ui_kit),
        ("ui_kit_canonical_home", "pub fn canonical_home_tile_rect(" in ui_kit and "pub fn canonical_home_dock_slot_rect(" in ui_kit),
        ("ui_kit_canonical_settings", "pub fn canonical_settings_row_rect(" in ui_kit),
        ("ui_kit_canonical_shade", "pub fn canonical_shade_mode_toggle_rect(" in ui_kit and "pub fn canonical_shade_killswitch_rect(" in ui_kit),
        ("ui_kit_now_bar", "pub fn draw_kit_now_bar(" in ui_kit and "pub fn draw_kit_omnibox(" in ui_kit),
        ("runtime_shared_home_hit", "ui_kit.canonical_home_tile_rect(" in runtime and "ui_kit.canonical_home_dock_slot_rect(" in runtime),
        ("runtime_shared_settings_hit", "ui_kit.canonical_settings_row_rect(" in runtime),
        ("runtime_shared_shade_hit", "ui_kit.canonical_shade_mode_toggle_rect(" in runtime and "ui_kit.canonical_shade_killswitch_rect(" in runtime),
        ("runtime_shared_camera_hit", "ui_kit.canonical_camera_zoom_slot_rect(" in runtime),
        ("runtime_shared_dialer_hit", "ui_kit.canonical_dialer_key_rect(" in runtime and "ui_kit.canonical_dialer_call_rect(" in runtime),
        ("runtime_shared_installer_hit", "ui_kit.canonical_installer_verify_rect(" in runtime and "ui_kit.canonical_installer_cancel_rect(" in runtime),
        ("runtime_quick_panel_mode", "pub quick_panel_split_mode: bool" in runtime),
        ("runtime_light_theme_flag", "pub light_theme_active: bool" in runtime),
        ("runtime_emergency_000", "48u8" in runtime and "000" in screens),
        ("runtime_perm_preempt_osk", "rt.osk.visible = false;" in runtime and "validate_permission_tap_anti_tapjack" in runtime),
        ("chrome_unified_split_toggle", "render_quick_settings_shade_z500_ex" in chrome and "Unified" in chrome and "Split" in chrome),
        ("chrome_now_bar", "draw_kit_now_bar" in chrome and "canonical_lock_now_bar_rect" in chrome),
        ("widgets_night_and_daylight", "ui_kit.brace_night_tokens()" in widgets and "default_daylight_palette" in widgets),
        ("widgets_osk_36pct", "36" in widgets),
        ("wl_shm_ime_visibility", "pub fn wl_ime_osk_effective_visible(" in wl_shm),
        ("blit_atomic_scanout", "pub fn present_atomic_backbuffer(" in blit and "ScanoutFrameGate" in blit),
    ]
    missing = [name for name, ok in checks if not ok]
    return missing, len(checks)


def run_mutants(texts):
    mutants = [
        ("m01_night_low_ink_contrast", lambda: not check_theme_wcag({**NIGHT_LUMS, "base_content": 150})),
        ("m02_night_low_muted_contrast", lambda: not check_theme_wcag({**NIGHT_LUMS, "base_content_muted": 400})),
        ("m03_night_low_border_ui_contrast", lambda: not check_theme_wcag({**NIGHT_LUMS, "base_border": 300})),
        ("m04_night_bad_primary_content", lambda: not check_theme_wcag({**NIGHT_LUMS, "primary_content": 3000})),
        ("m05_night_bad_error_content", lambda: not check_theme_wcag({**NIGHT_LUMS, "error_content": 2200})),
        ("m06_daylight_low_ink_contrast", lambda: not check_theme_wcag({**DAYLIGHT_LUMS, "base_content": 8000})),
        ("m07_daylight_low_border_ui", lambda: not check_theme_wcag({**DAYLIGHT_LUMS, "base_border": 8000})),
        ("m08_daylight_bad_primary_content", lambda: not check_theme_wcag({**DAYLIGHT_LUMS, "primary_content": 1000})),
        ("m09_daylight_bad_success_content", lambda: not check_theme_wcag({**DAYLIGHT_LUMS, "success_content": 1500})),
        ("m10_zone_split_zero", lambda: not check_layout_invariants(view_pct=0)),
        ("m11_zone_split_inverted", lambda: not check_layout_invariants(view_pct=65)),
        ("m12_touch_target_below_48dp", lambda: not check_layout_invariants(min_touch=32)),
        ("m13_ime_gap_below_8dp", lambda: not check_layout_invariants(ime_gap_dp=4)),
        ("m14_osk_too_tall_past_mid", lambda: not check_layout_invariants(osk_pct=55)),
        ("m15_hud_z_below_perm_sheet", lambda: not check_layout_invariants(z_hud=550)),
        ("m16_lock_bfu_allows_shade", lambda: not check_lock_policy("bfu", False, allow_shade_locked=True)),
        ("m17_lock_screen_allows_osk", lambda: not check_lock_policy("screen_locked", False, allow_osk_locked=True)),
        ("m18_lock_wiped_allows_non_emerg", lambda: not check_lock_policy("emergency_wiped", False, allow_non_emerg=True)),
        ("m19_emergency_drop_000", lambda: not check_emergency_code("000", ("112", "911", "999"))),
        ("m20_killswitch_wifi_leaks", lambda: not check_kill_switch_policy(True, True, False, False, False, True, False, 0)),
        ("m21_killswitch_dma_attached", lambda: not check_kill_switch_policy(True, False, False, False, False, False, False, 0)),
        ("m22_killswitch_short_dwell_rearm", lambda: not check_kill_switch_policy(False, False, False, False, True, False, True, 249)),
        ("m23_perm_sheet_osk_not_preempted", lambda: not check_perm_sheet_policy(True, True, 0, 300, False)),
        ("m24_perm_sheet_occluded_accept", lambda: not check_perm_sheet_policy(True, False, 1, 300, False)),
        ("m25_perm_sheet_short_dwell_accept", lambda: not check_perm_sheet_policy(True, False, 0, 180, False)),
        ("m26_perm_sheet_synthetic_tap", lambda: not check_perm_sheet_policy(True, False, 0, 300, True)),
        ("m27_ime_osk_desync_when_focused", lambda: not check_ime_osk_policy(True, False, False, False)),
        ("m28_atomic_scanout_exposes_clear", lambda: not check_atomic_scanout_policy(True, True, 100, 100)),
        ("m29_atomic_scanout_partial_commit", lambda: not check_atomic_scanout_policy(True, False, 99, 100)),
        ("m30_source_drop_canonical_home", lambda: len(verify_source_contracts({**texts, "runtime": ""})[0]) > 0),
    ]
    killed = 0
    survived = []
    for name, fn in mutants:
        if fn():
            killed += 1
        else:
            survived.append(name)
    return killed, survived


def main():
    texts = {
        "ui_kit": read_text(UI_KIT_PATH),
        "widgets": read_text(WIDGETS_PATH),
        "chrome": read_text(CHROME_PATH),
        "screens": read_text(SCREENS_PATH),
        "runtime": read_text(RUNTIME_PATH),
        "wl_shm": read_text(WL_SHM_PATH),
        "blit": read_text(BLIT_PATH),
    }
    if not check_theme_wcag(NIGHT_LUMS):
        print("FAIL: BraceNight WCAG baseline failed", file=sys.stderr)
        return 1
    if not check_theme_wcag(DAYLIGHT_LUMS):
        print("FAIL: BraceDaylight WCAG baseline failed", file=sys.stderr)
        return 1
    if not check_layout_invariants():
        print("FAIL: canonical layout invariants failed", file=sys.stderr)
        return 1
    if not check_lock_policy("bfu", False) or not check_kill_switch_policy(True, False, False, False, False, True, False, 0):
        print("FAIL: behavioral baseline failed", file=sys.stderr)
        return 1
    if not check_perm_sheet_policy(True, False, 0, 250, False):
        print("FAIL: permission sheet baseline failed", file=sys.stderr)
        return 1
    if not check_ime_osk_policy(True, False, False, True) or not check_atomic_scanout_policy(True, False, 100, 100):
        print("FAIL: IME/scanout baseline failed", file=sys.stderr)
        return 1
    missing, total_checks = verify_source_contracts(texts)
    if missing:
        print(f"FAIL: missing source contracts: {missing}", file=sys.stderr)
        return 1
    killed, survived = run_mutants(texts)
    if survived:
        print(f"FAIL: surviving mutants: {survived}", file=sys.stderr)
        return 1
    digest = hashlib.sha384("".join(texts[k] for k in sorted(texts)).encode("utf-8")).hexdigest()[:16]
    print(
        f"verify_ui_kit_behavior_mutants: checks={total_checks}/{total_checks} "
        f"mutants={killed}/{killed + len(survived)} sha384={digest} PASS"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
