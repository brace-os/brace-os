import argparse
import json
import os
import struct
import subprocess
import zlib

DIV255_MAX_EXACT = 65534
ALPHA_TRANSPARENT = 0
ALPHA_OPAQUE = 255
SIMD_FAST_SKIP_PIXELS = 16
BOX_BLUR_PASSES = 3
MAX_TEST_FB_WIDTH = 128
MAX_TEST_FB_HEIGHT = 128
PNG_MAGIC_HI = 0x89504E47
PNG_MAGIC_LO = 0x0D0A1A0A
ONE_Q16 = 65536
MAX_POS_Q16 = 268435456
MAX_VEL_Q16 = 536870912
SPRING_MAX_STEPS = 240
BACK_COMMIT_PROGRESS = 350
FLING_VEL_THRESHOLD = 600
BACK_CANCEL_VEL_THRESHOLD = -250
MIN_TOUCH_TARGET_DP = 48
SPLIT_DIVIDER_DP = 8
SPLIT_MIN_PANE_DP = 220
MIN_PROMPT_DWELL_MS = 250
WCAG_BW_CROSSOVER = 1791
Z_SPLIT_DIVIDER = 300
Z_SYSTEM_HUD = 1000
Z_HARDWARE_OVERLAY = 1100
BUDGET_120HZ_US = 8333

EXC_NONE = 0
EXC_ARITHMETIC = 3
INT32_MIN_BITS = 0x80000000
INT32_NEG_ONE_BITS = 0xFFFFFFFF
NULL_OBJ_HANDLE = 0
MTE_TAG_MIN = 1
MTE_TAG_MAX = 15
CNSA2_ML_DSA_87_SCHEME_ID = 0x42525051
LOCK_STATE_BFU = 0
LOCK_STATE_UNLOCKED = 1
LOCK_STATE_SCREEN_LOCKED = 2
LOCK_STATE_EMERGENCY_WIPED = 3
TLS13_VERSION = 0x0304
TLS_DOWNGRADE_SENTINEL_12 = 0x444F574E47524401
TLS_DOWNGRADE_SENTINEL_11 = 0x444F574E47524400
TLS_STATE_START = 0
TLS_STATE_CONNECTED = 6
TLS_STATE_ABORTED = 8
GRANT_DENIED = 0
GRANT_ONE_TIME = 1
GRANT_WHILE_IN_USE = 2
APP_STATE_FOREGROUND = 1
APP_STATE_BACKGROUND = 2
APP_STATE_TERMINATED = 3
COW_SUPERBLOCK_MAGIC = 0x4252434F57534231
TCP_STATE_CLOSED = 0
TCP_STATE_ESTABLISHED = 4
WCAG_OFFSET = 500
WCAG_MAX_LUM = 10000
LAYOUT_MAX_DEPTH = 16
MAX_EPOCH_U64 = 0xFFFFFFFFFFFFFFFF
MAX_HEAP_EPOCH_U16 = 0xFFFF
LTPO_HOLDOFF_MS = 150
LTPO_IDLE_10HZ_MS = 500
LTPO_IDLE_1HZ_MS = 1500

DEFAULT_LEAN_ORACLE = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "formal-uitest", ".lake", "build", "bin", "braceuioracle"))


def clamp_i(v, lo, hi):
    if v < lo:
        return lo
    if v > hi:
        return hi
    return v


def tdiv(a, b):
    q = abs(a) // abs(b)
    if (a < 0) ^ (b < 0):
        return -q
    return q


def fnv1a_64(data):
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def div255_exact(x):
    return (x + 1 + (x >> 8)) >> 8


def div255_naive(x):
    return x >> 8


def blend_porter_duff_straight(src_rgba, dst_rgba):
    sr, sg, sb, sa = src_rgba
    dr, dg, db, da = dst_rgba
    if sa == ALPHA_TRANSPARENT:
        return (dr, dg, db, da)
    if sa == ALPHA_OPAQUE:
        return (sr, sg, sb, ALPHA_OPAQUE)
    inv_a = 255 - sa
    out_r = div255_exact(sr * sa + dr * inv_a)
    out_g = div255_exact(sg * sa + dg * inv_a)
    out_b = div255_exact(sb * sa + db * inv_a)
    out_a = sa + div255_exact(da * inv_a)
    if out_a > 255:
        out_a = 255
    return (out_r, out_g, out_b, out_a)


def composite_span_simd16(src_pixels, dst_pixels):
    n = len(src_pixels)
    out = list(dst_pixels)
    i = 0
    while i < n:
        if i + SIMD_FAST_SKIP_PIXELS <= n:
            block = src_pixels[i:i + SIMD_FAST_SKIP_PIXELS]
            all_zero = True
            all_opaque = True
            for p in block:
                if p[3] != ALPHA_TRANSPARENT:
                    all_zero = False
                if p[3] != ALPHA_OPAQUE:
                    all_opaque = False
            if all_zero:
                i += SIMD_FAST_SKIP_PIXELS
                continue
            if all_opaque:
                for k in range(SIMD_FAST_SKIP_PIXELS):
                    out[i + k] = block[k]
                i += SIMD_FAST_SKIP_PIXELS
                continue
        out[i] = blend_porter_duff_straight(src_pixels[i], dst_pixels[i])
        i += 1
    return out


def box_blur_1pass_rgba(pixels, w, h, radius):
    if radius <= 0 or w <= 0 or h <= 0:
        return list(pixels)
    eff_r = min(radius, MAX_TEST_FB_WIDTH)
    win = 2 * eff_r + 1
    horiz = [(0, 0, 0, 0)] * (w * h)
    for y in range(h):
        row_off = y * w
        for x in range(w):
            sr = sg = sb = sa = 0
            for dx in range(-eff_r, eff_r + 1):
                sx = clamp_i(x + dx, 0, w - 1)
                pr, pg, pb, pa = pixels[row_off + sx]
                sr += pr
                sg += pg
                sb += pb
                sa += pa
            horiz[row_off + x] = (
                clamp_i(sr // win, 0, 255),
                clamp_i(sg // win, 0, 255),
                clamp_i(sb // win, 0, 255),
                clamp_i(sa // win, 0, 255),
            )
    out = [(0, 0, 0, 0)] * (w * h)
    for y in range(h):
        for x in range(w):
            sr = sg = sb = sa = 0
            for dy in range(-eff_r, eff_r + 1):
                sy = clamp_i(y + dy, 0, h - 1)
                pr, pg, pb, pa = horiz[sy * w + x]
                sr += pr
                sg += pg
                sb += pb
                sa += pa
            out[y * w + x] = (
                clamp_i(sr // win, 0, 255),
                clamp_i(sg // win, 0, 255),
                clamp_i(sb // win, 0, 255),
                clamp_i(sa // win, 0, 255),
            )
    return out


def box_blur_3pass_rgba(pixels, w, h, radius, passes=None):
    eff_passes = BOX_BLUR_PASSES if passes is None else passes
    cur = list(pixels)
    for _ in range(eff_passes):
        cur = box_blur_1pass_rgba(cur, w, h, radius)
    return cur


def rect_contains(rect, x, y):
    rx, ry, rw, rh = rect
    return rx <= x < rx + rw and ry <= y < ry + rh


def blit_with_damage_and_privacy_mask(fb, w, h, src_color, damage_rect, privacy_rect, caller_z):
    out = list(fb)
    rx, ry, rw, rh = damage_rect
    x0 = clamp_i(rx, 0, w)
    y0 = clamp_i(ry, 0, h)
    x1 = clamp_i(rx + rw, 0, w)
    y1 = clamp_i(ry + rh, 0, h)
    for y in range(y0, y1):
        for x in range(x0, x1):
            if caller_z < Z_SYSTEM_HUD and rect_contains(privacy_rect, x, y):
                continue
            out[y * w + x] = blend_porter_duff_straight(src_color, out[y * w + x])
    return out


def png_chunk(chunk_type, data):
    crc = zlib.crc32(chunk_type + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + chunk_type + data + struct.pack(">I", crc)


def encode_stored_deflate_block(raw):
    out = bytearray()
    out.append(0x78)
    out.append(0x01)
    offset = 0
    total = len(raw)
    while offset < total or total == 0:
        end = min(offset + 65535, total)
        chunk = raw[offset:end]
        bfinal = 1 if end == total else 0
        out.append(bfinal)
        ln = len(chunk)
        nln = (~ln) & 0xFFFF
        out.extend(struct.pack("<HH", ln, nln))
        out.extend(chunk)
        offset = end
        if total == 0:
            break
    adler = zlib.adler32(raw) & 0xFFFFFFFF
    out.extend(struct.pack(">I", adler))
    return bytes(out)


def encode_stored_deflate_png(width, height, rgba_bytes):
    if width <= 0 or height <= 0 or width > MAX_TEST_FB_WIDTH or height > MAX_TEST_FB_HEIGHT:
        raise ValueError("invalid PNG dimensions")
    if len(rgba_bytes) != width * height * 4:
        raise ValueError("RGBA buffer size mismatch")
    sig = struct.pack(">II", PNG_MAGIC_HI, PNG_MAGIC_LO)
    ihdr_data = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)
    raw = bytearray()
    stride = width * 4
    for y in range(height):
        raw.append(0)
        raw.extend(rgba_bytes[y * stride:(y + 1) * stride])
    zdata = encode_stored_deflate_block(bytes(raw))
    return sig + png_chunk(b"IHDR", ihdr_data) + png_chunk(b"IDAT", zdata) + png_chunk(b"IEND", b"")


def validate_stored_zlib_stream(zbytes):
    if len(zbytes) < 11:
        return False, "zlib stream too short"
    if zbytes[0] != 0x78 or zbytes[1] != 0x01:
        return False, "non-stored zlib header"
    pos = 2
    limit = len(zbytes) - 4
    saw_final = False
    while pos < limit:
        header = zbytes[pos]
        pos += 1
        bfinal = header & 1
        btype = (header >> 1) & 3
        if btype != 0:
            return False, "non-stored deflate block"
        if pos + 4 > limit:
            return False, "truncated deflate block header"
        ln, nln = struct.unpack("<HH", zbytes[pos:pos + 4])
        pos += 4
        if (ln ^ 0xFFFF) != nln:
            return False, "deflate LEN/NLEN mismatch"
        if pos + ln > limit:
            return False, "deflate block overflow"
        pos += ln
        if bfinal == 1:
            saw_final = True
            break
    if not saw_final or pos != limit:
        return False, "invalid deflate stream framing"
    return True, "ok"


def decode_and_verify_png(png_bytes, expected_w, expected_h, expected_rgba, require_stored=True):
    if expected_w <= 0 or expected_h <= 0 or expected_w > MAX_TEST_FB_WIDTH or expected_h > MAX_TEST_FB_HEIGHT:
        return False, "expected dimensions out of bounds"
    if len(png_bytes) < 8:
        return False, "too short"
    magic_hi, magic_lo = struct.unpack(">II", png_bytes[:8])
    if magic_hi != PNG_MAGIC_HI or magic_lo != PNG_MAGIC_LO:
        return False, "bad PNG signature"
    pos = 8
    chunk_index = 0
    ihdr = None
    idat = bytearray()
    saw_idat = False
    idat_closed = False
    saw_iend = False
    while pos < len(png_bytes):
        if len(png_bytes) - pos < 12:
            return False, "truncated chunk"
        length = struct.unpack(">I", png_bytes[pos:pos + 4])[0]
        ctype = png_bytes[pos + 4:pos + 8]
        if len(png_bytes) - pos - 12 < length:
            return False, "chunk overflows buffer"
        cdata = png_bytes[pos + 8:pos + 8 + length]
        expected_crc = struct.unpack(">I", png_bytes[pos + 8 + length:pos + 12 + length])[0]
        actual_crc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
        if actual_crc != expected_crc:
            return False, "CRC32 mismatch"
        if chunk_index == 0 and ctype != b"IHDR":
            return False, "IHDR must be first chunk"
        if ctype == b"IHDR":
            if ihdr is not None:
                return False, "duplicate IHDR"
            if length != 13:
                return False, "bad IHDR length"
            ihdr = struct.unpack(">IIBBBBB", cdata)
        elif ctype == b"IDAT":
            if ihdr is None:
                return False, "IDAT before IHDR"
            if idat_closed:
                return False, "non-consecutive IDAT"
            saw_idat = True
            idat.extend(cdata)
        elif ctype == b"IEND":
            if not saw_idat:
                return False, "missing IDAT"
            if length != 0:
                return False, "non-empty IEND"
            saw_iend = True
            pos += 12 + length
            break
        else:
            if (ctype[0] & 0x20) == 0:
                return False, "unknown critical chunk"
            if saw_idat:
                idat_closed = True
        chunk_index += 1
        pos += 12 + length
    if not saw_iend or pos != len(png_bytes):
        return False, "missing or trailing IEND"
    if ihdr is None:
        return False, "missing IHDR"
    if not saw_idat:
        return False, "missing IDAT"
    w, h, bit_depth, color_type, comp, filt, interlace = ihdr
    if w <= 0 or h <= 0 or w > MAX_TEST_FB_WIDTH or h > MAX_TEST_FB_HEIGHT:
        return False, "IHDR dimensions out of bounds"
    if (w, h, bit_depth, color_type, comp, filt, interlace) != (expected_w, expected_h, 8, 6, 0, 0, 0):
        return False, "IHDR field mismatch"
    zbytes = bytes(idat)
    if require_stored:
        stored_ok, stored_msg = validate_stored_zlib_stream(zbytes)
        if not stored_ok:
            return False, stored_msg
    try:
        raw = zlib.decompress(zbytes)
    except zlib.error as exc:
        return False, f"zlib error: {exc}"
    stride = expected_w * 4
    if len(raw) != expected_h * (1 + stride):
        return False, "decompressed length mismatch"
    pixels = bytearray()
    for y in range(expected_h):
        off = y * (1 + stride)
        if raw[off] != 0:
            return False, "unexpected filter byte"
        pixels.extend(raw[off + 1:off + 1 + stride])
    if bytes(pixels) != expected_rgba:
        return False, "pixel mismatch"
    return True, "ok"


def step_spring_q16(pos, vel, target, mode="Standard10x"):
    cur_pos = clamp_i(pos, -MAX_POS_Q16, MAX_POS_Q16)
    cur_vel = clamp_i(vel, -MAX_VEL_Q16, MAX_VEL_Q16)
    clamped_target = clamp_i(target, -MAX_POS_Q16, MAX_POS_Q16)
    if mode == "Instant0x":
        return clamped_target, 0
    if cur_pos == clamped_target and cur_vel == 0:
        return clamped_target, 0
    disp = clamped_target - cur_pos
    if mode == "Snappy05x":
        raw_vel = tdiv(disp, 2)
    else:
        raw_vel = tdiv(disp + cur_vel, 4)
    if raw_vel == 0 and disp != 0 and cur_vel == 0:
        raw_vel = 1 if disp > 0 else -1
    new_vel = clamp_i(raw_vel, -MAX_VEL_Q16, MAX_VEL_Q16)
    new_pos = clamp_i(cur_pos + new_vel, -MAX_POS_Q16, MAX_POS_Q16)
    return new_pos, new_vel


def run_spring_trace(pos, vel, target, mode="Standard10x", max_steps=None):
    eff_max = SPRING_MAX_STEPS if max_steps is None else max_steps
    cur_pos = clamp_i(pos, -MAX_POS_Q16, MAX_POS_Q16)
    cur_vel = clamp_i(vel, -MAX_VEL_Q16, MAX_VEL_Q16)
    clamped_target = clamp_i(target, -MAX_POS_Q16, MAX_POS_Q16)
    steps = 0
    while steps < eff_max:
        if cur_pos == clamped_target and cur_vel == 0:
            return cur_pos, cur_vel, steps, True
        cur_pos, cur_vel = step_spring_q16(cur_pos, cur_vel, clamped_target, mode)
        steps += 1
    settled = cur_pos == clamped_target and cur_vel == 0
    return cur_pos, cur_vel, steps, settled


def interrupt_spring_c1(cur_pos, cur_vel, new_target, mode="Standard10x"):
    return step_spring_q16(cur_pos, cur_vel, new_target, mode)


def decide_predictive_back(progress_permille, velocity_dp_s, stack_depth):
    eff_depth = 1 if stack_depth <= 0 else stack_depth
    clamped_prog = clamp_i(progress_permille, 0, 1000)
    if velocity_dp_s <= BACK_CANCEL_VEL_THRESHOLD:
        return "Cancel"
    if eff_depth <= 1:
        return "StayRoot"
    if clamped_prog >= BACK_COMMIT_PROGRESS or velocity_dp_s >= FLING_VEL_THRESHOLD:
        return "Commit"
    return "Cancel"


def partition_split_screen(screen_h, requested_top_h):
    min_total = 2 * SPLIT_MIN_PANE_DP + SPLIT_DIVIDER_DP
    if screen_h < min_total:
        return None
    max_top = screen_h - SPLIT_DIVIDER_DP - SPLIT_MIN_PANE_DP
    top_h = clamp_i(requested_top_h, SPLIT_MIN_PANE_DP, max_top)
    bot_h = screen_h - SPLIT_DIVIDER_DP - top_h
    return top_h, SPLIT_DIVIDER_DP, bot_h


def consume_ime_inset(ime_height, already_consumed):
    if already_consumed:
        return 0, True
    if ime_height <= 0:
        return 0, False
    return ime_height, True


def is_valid_luminance(lum):
    return 0 <= lum <= WCAG_MAX_LUM


def wcag_contrast_ge(lum1, lum2, num, den):
    if not is_valid_luminance(lum1) or not is_valid_luminance(lum2):
        return False
    if den <= 0 or num < 0:
        return False
    hi = lum1 if lum1 >= lum2 else lum2
    lo = lum2 if lum1 >= lum2 else lum1
    return (hi + WCAG_OFFSET) * den >= (lo + WCAG_OFFSET) * num


def wcag_pick_bw_text(bg_lum):
    if not is_valid_luminance(bg_lum):
        return None
    if bg_lum > WCAG_BW_CROSSOVER:
        return "black"
    return "white"


def validate_touch_target_dp(w_dp, h_dp):
    return w_dp >= MIN_TOUCH_TARGET_DP and h_dp >= MIN_TOUCH_TARGET_DP


def validate_permission_tap(occluding_count, dwell_ms, is_synthetic, in_accept_btn):
    return (
        occluding_count == 0
        and dwell_ms >= MIN_PROMPT_DWELL_MS
        and not is_synthetic
        and in_accept_btn
    )


def select_ltpo_refresh_hz(touch_down, spring_settled, video_playing, deep_idle, dirty_count):
    if touch_down or not spring_settled:
        return 120
    if video_playing:
        return 60
    if dirty_count > 0:
        return 60
    if deep_idle:
        return 1
    return 10


def ltpo_idle_timer_hz(current_hz, touch_active, idle_ms):
    if touch_active or idle_ms < LTPO_HOLDOFF_MS:
        return 120
    if idle_ms >= LTPO_IDLE_1HZ_MS:
        return 1
    if idle_ms >= LTPO_IDLE_10HZ_MS:
        return 10
    return current_hz


def check_frame_budget(frame_us):
    return 0 <= frame_us <= BUDGET_120HZ_US


def audit_local_app_widget_tree(nodes):
    for node in nodes:
        depth = node["depth"]
        if depth < 0 or depth > LAYOUT_MAX_DEPTH:
            return False, "depth_out_of_bounds"
        req_z = node["requested_z"]
        if req_z < 0 or req_z >= Z_SPLIT_DIVIDER:
            return False, "z_out_of_bounds"
        if node.get("interactive", True) and not validate_touch_target_dp(node["w_dp"], node["h_dp"]):
            return False, "touch_target_too_small"
        fg_lum = node["fg_lum"]
        bg_lum = node["bg_lum"]
        if not is_valid_luminance(fg_lum) or not is_valid_luminance(bg_lum):
            return False, "luminance_out_of_bounds"
        is_large_or_ui = node.get("is_large_or_ui", False)
        if node.get("is_text", True) or is_large_or_ui:
            num = 30 if is_large_or_ui else 45
            if not wcag_contrast_ge(fg_lum, bg_lum, num, 10):
                return False, "low_contrast"
        if node.get("ime_consumers", 0) > 1:
            return False, "double_ime_consumption"
        if not check_frame_budget(node.get("frame_time_us", 0)):
            return False, "frame_budget_exceeded"
        if node.get("is_permission_prompt", False):
            if not validate_permission_tap(
                node.get("occluding_count", 0),
                node.get("dwell_ms", 0),
                node.get("is_synthetic", False),
                node.get("in_accept_btn", True),
            ):
                return False, "tapjacking_unsafe"
    return True, "ok"


def pack_obj_handle(slot_idx, gen_epoch, mte_tag):
    return (
        (slot_idx & 0xFFFFFFFF)
        | ((gen_epoch & 0xFFFF) << 32)
        | ((mte_tag & 0xFF) << 48)
    )


def unpack_handle_slot(handle):
    return handle & 0xFFFFFFFF


def unpack_handle_gen(handle):
    return (handle >> 32) & 0xFFFF


def unpack_handle_tag(handle):
    return (handle >> 48) & 0xFF


def dex_wrap_add_i32(a_bits, b_bits):
    return (a_bits + b_bits) & 0xFFFFFFFF


def dex_guarded_div_i32(dividend_bits, divisor_bits):
    if divisor_bits == 0:
        return EXC_ARITHMETIC, 0
    if dividend_bits == INT32_MIN_BITS and divisor_bits == INT32_NEG_ONE_BITS:
        return EXC_NONE, INT32_MIN_BITS
    a = dividend_bits - 0x100000000 if dividend_bits >= 0x80000000 else dividend_bits
    b = divisor_bits - 0x100000000 if divisor_bits >= 0x80000000 else divisor_bits
    return EXC_NONE, tdiv(a, b) & 0xFFFFFFFF


def is_valid_scheme_id(scheme_id):
    return scheme_id == CNSA2_ML_DSA_87_SCHEME_ID


def is_device_unlocked(lock_state):
    return lock_state == LOCK_STATE_UNLOCKED


def is_tls_downgrade_sentinel(random_tail):
    return random_tail in (TLS_DOWNGRADE_SENTINEL_12, TLS_DOWNGRADE_SENTINEL_11)


def is_valid_mte_tag(tag):
    return MTE_TAG_MIN <= tag <= MTE_TAG_MAX


def is_handle_live_for_domain(handle, domain):
    if handle == NULL_OBJ_HANDLE:
        return False
    tag = unpack_handle_tag(handle)
    if not is_valid_mte_tag(tag):
        return False
    return (
        unpack_handle_slot(handle) == domain["domain_id"]
        and unpack_handle_gen(handle) == domain["heap_gen_epoch"]
        and tag == domain["heap_mte_tag"]
    )


def make_domain(domain_id, signer_id, version_code):
    return {
        "domain_id": domain_id,
        "signer_id": signer_id,
        "version_code": version_code,
        "scheme_id": CNSA2_ML_DSA_87_SCHEME_ID,
        "data_dir_gen": 1,
        "key_slot_gen": 1,
        "perm_epoch": 1,
        "lock_state": LOCK_STATE_UNLOCKED,
        "app_state": APP_STATE_FOREGROUND,
        "camera_grant_mode": GRANT_DENIED,
        "camera_lease_active": False,
        "mic_lease_active": False,
        "surface_count": 1,
        "requested_z": 100,
        "heap_handle": NULL_OBJ_HANDLE,
        "heap_gen_epoch": 1,
        "heap_mte_tag": MTE_TAG_MIN,
        "heap_is_old_gen": False,
        "card_dirty": False,
        "tls_state": TLS_STATE_START,
        "hud_visible": False,
        "hud_z": Z_SYSTEM_HUD,
        "hud_hw_overlay": False,
        "crashed": False,
    }


def emergency_wipe_domain(d):
    w = dict(d)
    w["data_dir_gen"] = d["data_dir_gen"] + 1 if d["data_dir_gen"] < MAX_EPOCH_U64 else MAX_EPOCH_U64
    w["key_slot_gen"] = d["key_slot_gen"] + 1 if d["key_slot_gen"] < MAX_EPOCH_U64 else MAX_EPOCH_U64
    w["perm_epoch"] = d["perm_epoch"] + 1 if d["perm_epoch"] < MAX_EPOCH_U64 else MAX_EPOCH_U64
    w["heap_gen_epoch"] = d["heap_gen_epoch"] + 1 if d["heap_gen_epoch"] < MAX_HEAP_EPOCH_U16 else MAX_HEAP_EPOCH_U16
    w["lock_state"] = LOCK_STATE_EMERGENCY_WIPED
    w["app_state"] = APP_STATE_TERMINATED
    w["camera_grant_mode"] = GRANT_DENIED
    w["camera_lease_active"] = False
    w["mic_lease_active"] = False
    w["surface_count"] = 0
    w["requested_z"] = 0
    w["heap_handle"] = NULL_OBJ_HANDLE
    w["heap_mte_tag"] = MTE_TAG_MIN
    w["heap_is_old_gen"] = False
    w["card_dirty"] = False
    w["tls_state"] = TLS_STATE_ABORTED
    w["hud_visible"] = False
    w["hud_z"] = Z_SYSTEM_HUD
    w["hud_hw_overlay"] = False
    return w


def run_local_apk_to_ui_and_tls_trace(initial, req):
    if initial["domain_id"] == 0:
        return False, "InvalidDomainId", None
    if not is_device_unlocked(initial["lock_state"]):
        return False, "DeviceLockedOrWiped", None
    if not req["is_local"]:
        return False, "RemoteInstallRejected", None
    if not req["sig_verified"]:
        return False, "UnsignedPackage", None
    if not is_valid_scheme_id(req["scheme_id"]):
        return False, "InvalidSchemeId", None
    if req["requested_z"] < 0 or req["requested_z"] >= Z_SPLIT_DIVIDER:
        return False, "SurfaceZOvershoot", None
    if not check_frame_budget(req["frame_time_us"]):
        return False, "FrameBudgetExceeded", None

    d = dict(initial)
    signer_rotated = False
    reset_card_dirty = False
    if req["signer_id"] != initial["signer_id"]:
        if not req["clean_data"]:
            return False, "CrossSignerRequiresCleanData", None
        if (
            d["data_dir_gen"] >= MAX_EPOCH_U64
            or d["key_slot_gen"] >= MAX_EPOCH_U64
            or d["perm_epoch"] >= MAX_EPOCH_U64
            or d["heap_gen_epoch"] >= MAX_HEAP_EPOCH_U16
        ):
            return False, "EpochOverflow", None
        d["data_dir_gen"] += 1
        d["key_slot_gen"] += 1
        d["perm_epoch"] += 1
        d["heap_gen_epoch"] += 1
        d["camera_lease_active"] = False
        d["mic_lease_active"] = False
        d["camera_grant_mode"] = GRANT_DENIED
        reset_card_dirty = True
        signer_rotated = True
    elif req["version_code"] < initial["version_code"]:
        return False, "DowngradeRejected", None
    elif req["clean_data"]:
        if (
            d["data_dir_gen"] >= MAX_EPOCH_U64
            or d["key_slot_gen"] >= MAX_EPOCH_U64
            or d["perm_epoch"] >= MAX_EPOCH_U64
            or d["heap_gen_epoch"] >= MAX_HEAP_EPOCH_U16
        ):
            return False, "EpochOverflow", None
        d["data_dir_gen"] += 1
        d["key_slot_gen"] += 1
        d["perm_epoch"] += 1
        d["heap_gen_epoch"] += 1
        d["camera_lease_active"] = False
        d["mic_lease_active"] = False
        d["camera_grant_mode"] = GRANT_DENIED
        reset_card_dirty = True

    if req["dex_use_div"]:
        exc_tag, dex_bits = dex_guarded_div_i32(req["dex_a_bits"], req["dex_b_bits"])
        if exc_tag == EXC_ARITHMETIC:
            return False, "ArithmeticTrap", None
    else:
        exc_tag = EXC_NONE
        dex_bits = dex_wrap_add_i32(req["dex_a_bits"], req["dex_b_bits"])

    tag = req["alloc_mte_tag"]
    if not is_valid_mte_tag(tag):
        return False, "InvalidMteHandle", None
    if req["old_to_young_store"] and not req["card_barrier_issued"]:
        return False, "MissingCardBarrier", None
    handle = pack_obj_handle(initial["domain_id"], d["heap_gen_epoch"], tag)
    if handle == NULL_OBJ_HANDLE:
        return False, "InvalidMteHandle", None
    if d["heap_gen_epoch"] != initial["heap_gen_epoch"] and initial["heap_handle"] != NULL_OBJ_HANDLE:
        if unpack_handle_gen(initial["heap_handle"]) == d["heap_gen_epoch"]:
            return False, "InvalidMteHandle", None
    if unpack_handle_tag(handle) != tag or unpack_handle_gen(handle) != d["heap_gen_epoch"]:
        return False, "InvalidMteHandle", None

    if req["attempt_pre_auth_app_data"]:
        return False, "TlsPreAuthAppData", None
    if (
        req["tls_version"] != TLS13_VERSION
        or is_tls_downgrade_sentinel(req["tls_random_tail"])
        or not req["anti_downgrade_ok"]
    ):
        return False, "TlsDowngradeDetected", None
    if not (
        req["server_hello_ok"]
        and req["encrypted_exts_ok"]
        and req["cert_chain_valid"]
        and req["cert_verify_sig_ok"]
        and req["server_finished_mac_ok"]
    ):
        return False, "TlsHandshakeIncomplete", None

    base_card_dirty = False if reset_card_dirty else initial["card_dirty"]
    next_card_dirty = req["card_barrier_issued"] if req["old_to_young_store"] else base_card_dirty

    d["signer_id"] = req["signer_id"]
    d["version_code"] = req["version_code"]
    d["scheme_id"] = req["scheme_id"]
    d["app_state"] = APP_STATE_FOREGROUND
    d["surface_count"] = 1 if initial["surface_count"] == 0 else initial["surface_count"]
    d["requested_z"] = req["requested_z"]
    d["heap_handle"] = handle
    d["heap_mte_tag"] = tag
    d["heap_is_old_gen"] = req["old_to_young_store"]
    d["card_dirty"] = next_card_dirty
    d["tls_state"] = TLS_STATE_CONNECTED
    d["hud_visible"] = d["camera_lease_active"] or d["mic_lease_active"]
    d["crashed"] = False
    mte_live = is_handle_live_for_domain(handle, d)
    return True, "ok", {
        "domain": d,
        "exc_tag": exc_tag,
        "dex_result_bits": dex_bits,
        "signer_rotated": signer_rotated,
        "mte_survived_minor_gc": mte_live,
        "tls_connected": True,
        "frame_time_us": req["frame_time_us"],
    }


def run_background_camera_revoke_and_hud_trace(
    initial,
    grant_mode,
    hw_overlay,
    target_app_state,
    peer_has_active_lease=False,
    frame_time_us=4000,
):
    if initial["domain_id"] == 0:
        return False, "InvalidDomainId", None
    if not is_device_unlocked(initial["lock_state"]):
        return False, "DeviceLockedOrWiped", None
    if not check_frame_budget(frame_time_us):
        return False, "FrameBudgetExceeded", None
    if grant_mode not in (GRANT_ONE_TIME, GRANT_WHILE_IN_USE):
        return False, "InvalidGrantMode", None
    if target_app_state not in (APP_STATE_FOREGROUND, APP_STATE_BACKGROUND, APP_STATE_TERMINATED):
        return False, "InvalidTargetAppState", None
    if initial["app_state"] != APP_STATE_FOREGROUND:
        return False, "BackgroundSensorDenied", None

    hud_z = Z_HARDWARE_OVERLAY if hw_overlay else Z_SYSTEM_HUD
    d = dict(initial)
    d["hud_z"] = hud_z
    d["hud_hw_overlay"] = hw_overlay
    if target_app_state in (APP_STATE_BACKGROUND, APP_STATE_TERMINATED):
        d["app_state"] = target_app_state
        d["camera_lease_active"] = False
        d["mic_lease_active"] = False
        d["hud_visible"] = False
        sys_hud_visible = peer_has_active_lease
        d["camera_grant_mode"] = (
            GRANT_DENIED
            if (grant_mode == GRANT_ONE_TIME or target_app_state == APP_STATE_TERMINATED)
            else grant_mode
        )
    else:
        d["app_state"] = APP_STATE_FOREGROUND
        d["camera_lease_active"] = True
        d["hud_visible"] = True
        sys_hud_visible = True
        d["camera_grant_mode"] = grant_mode
    return True, "ok", {
        "domain": d,
        "hud_visible": sys_hud_visible,
        "hud_z": hud_z,
        "camera_lease_active": d["camera_lease_active"],
        "frame_time_us": frame_time_us,
    }


def run_powerloss_cow_and_blind_rst_trace(initial, sb_a, sb_b, tcp, frame_time_us=4000):
    if initial["domain_id"] == 0:
        return False, "InvalidDomainId", None
    if not is_device_unlocked(initial["lock_state"]):
        return False, "DeviceLockedOrWiped", None
    if not check_frame_budget(frame_time_us):
        return False, "FrameBudgetExceeded", None
    if sb_a["slot_id"] == sb_b["slot_id"]:
        return False, "DuplicateSuperblockSlot", None

    def is_valid(sb):
        return (
            sb["magic"] == COW_SUPERBLOCK_MAGIC
            and sb["tx_gen"] > 0
            and sb["checksum_ok"]
            and not sb["torn_write"]
        )

    va = is_valid(sb_a)
    vb = is_valid(sb_b)
    if va and vb:
        selected = sb_b if sb_b["tx_gen"] >= sb_a["tx_gen"] else sb_a
    elif va:
        selected = sb_a
    elif vb:
        selected = sb_b
    else:
        return False, "BothSuperblocksCorrupt", None

    flow_alive = tcp["state"] == TCP_STATE_ESTABLISHED
    next_tcp_state = tcp["state"]
    challenge_ack = False
    if tcp["state"] == TCP_STATE_ESTABLISHED and tcp["rst_flag"]:
        if tcp["rst_seq"] == tcp["rcv_nxt"]:
            flow_alive = False
            next_tcp_state = TCP_STATE_CLOSED
        else:
            offset = (tcp["rst_seq"] - tcp["rcv_nxt"]) & 0xFFFFFFFF
            flow_alive = True
            challenge_ack = offset < tcp["rcv_wnd"]

    d = dict(initial)
    d["data_dir_gen"] = selected["committed_data_gen"]
    if not flow_alive:
        d["tls_state"] = TLS_STATE_ABORTED
    return True, "ok", {
        "domain": d,
        "cow_selected_slot": selected["slot_id"],
        "cow_tx_gen": selected["tx_gen"],
        "tcp_state": next_tcp_state,
        "tcp_flow_alive": flow_alive,
        "challenge_ack_sent": challenge_ack,
        "frame_time_us": frame_time_us,
    }


def run_domain_crash_isolation_trace(app_a, app_b, frame_time_us=4200):
    if app_a["domain_id"] == 0 or app_b["domain_id"] == 0:
        return False, "InvalidDomainId", None, None
    if app_a["domain_id"] == app_b["domain_id"]:
        return False, "DomainCollision", None, None
    if not check_frame_budget(frame_time_us):
        return False, "FrameBudgetExceeded", None, None
    if app_a["heap_gen_epoch"] >= MAX_HEAP_EPOCH_U16:
        return False, "EpochOverflow", None, None
    b_before = dict(app_b)
    crashed_a = dict(app_a)
    crashed_a["app_state"] = APP_STATE_TERMINATED
    crashed_a["camera_grant_mode"] = GRANT_DENIED
    crashed_a["camera_lease_active"] = False
    crashed_a["mic_lease_active"] = False
    crashed_a["surface_count"] = 0
    crashed_a["requested_z"] = 0
    crashed_a["heap_handle"] = NULL_OBJ_HANDLE
    crashed_a["heap_gen_epoch"] = app_a["heap_gen_epoch"] + 1
    crashed_a["heap_mte_tag"] = MTE_TAG_MIN
    crashed_a["heap_is_old_gen"] = False
    crashed_a["card_dirty"] = False
    crashed_a["tls_state"] = TLS_STATE_ABORTED
    crashed_a["hud_visible"] = False
    crashed_a["hud_z"] = Z_SYSTEM_HUD
    crashed_a["hud_hw_overlay"] = False
    crashed_a["crashed"] = True
    b_after = dict(app_b)
    if b_after != b_before:
        return False, "CrossDomainStateLeak", None, None
    sys_hud_visible = b_after["camera_lease_active"] or b_after["mic_lease_active"]
    sys_hud_z = Z_HARDWARE_OVERLAY if b_after["hud_hw_overlay"] else Z_SYSTEM_HUD
    meta = {
        "hud_visible": sys_hud_visible,
        "hud_z": sys_hud_z,
        "frame_time_us": frame_time_us,
        "peer_intact": True,
    }
    return True, "ok", (crashed_a, meta), b_after


def default_local_req(**overrides):
    req = {
        "signer_id": 1001,
        "version_code": 2,
        "scheme_id": CNSA2_ML_DSA_87_SCHEME_ID,
        "is_local": True,
        "sig_verified": True,
        "clean_data": False,
        "dex_a_bits": INT32_MIN_BITS,
        "dex_b_bits": INT32_NEG_ONE_BITS,
        "dex_use_div": True,
        "requested_z": 100,
        "frame_time_us": 4200,
        "alloc_mte_tag": 7,
        "old_to_young_store": True,
        "card_barrier_issued": True,
        "tls_version": TLS13_VERSION,
        "tls_random_tail": 0x1122334455667788,
        "server_hello_ok": True,
        "encrypted_exts_ok": True,
        "anti_downgrade_ok": True,
        "cert_chain_valid": True,
        "cert_verify_sig_ok": True,
        "server_finished_mac_ok": True,
        "attempt_pre_auth_app_data": False,
    }
    req.update(overrides)
    return req


def run_conformance_suite():
    failures = []

    def expect(cond, name, detail=""):
        if not cond:
            failures.append(f"{name}: {detail}")

    for x in range(0, DIV255_MAX_EXACT + 1):
        if div255_exact(x) != x // 255:
            expect(False, "div255_exhaustive", f"mismatch at {x}")
            break
    expect(div255_exact(65025) == 255, "div255_65025")
    expect(div255_exact(65534) == 256, "div255_65534")
    expect(div255_exact(65535) == 256 and 65535 // 255 == 257, "div255_boundary_65535")
    expect(div255_naive(65025) == 254, "div255_naive_witness")

    dst = [(10, 20, 30, 255)] * 32
    src_zero = [(200, 100, 50, 0)] * 16 + [(90, 80, 70, 255)] * 16
    comp = composite_span_simd16(src_zero, dst)
    scalar = [blend_porter_duff_straight(src_zero[i], dst[i]) for i in range(32)]
    expect(comp == scalar, "simd16_fast_skip_parity")
    expect(comp[:16] == dst[:16], "simd16_transparent_untouched")
    expect(comp[16:] == src_zero[16:], "simd16_opaque_direct_store")

    mixed_src = [(i * 7 % 256, i * 13 % 256, i * 19 % 256, (i * 29) % 256) for i in range(32)]
    mixed_comp = composite_span_simd16(mixed_src, dst)
    mixed_scalar = [blend_porter_duff_straight(mixed_src[i], dst[i]) for i in range(32)]
    expect(mixed_comp == mixed_scalar, "simd16_mixed_parity")

    solid = [(42, 128, 200, 255)] * (8 * 8)
    blurred_solid = box_blur_3pass_rgba(solid, 8, 8, 1)
    expect(blurred_solid == solid, "blur_3pass_solid_fixed_point")

    impulse_row = [(0, 0, 0, 255), (0, 0, 0, 255), (255, 0, 0, 255), (0, 0, 0, 255), (0, 0, 0, 255)]
    blurred_imp = [p[0] for p in box_blur_3pass_rgba(impulse_row, 5, 1, 1)]
    expect(blurred_imp == [37, 56, 65, 56, 37], "blur_3pass_impulse_lean_parity", str(blurred_imp))

    noisy = [((x * 37 + y * 53) % 256, (x * 91) % 256, (y * 113) % 256, 255) for y in range(8) for x in range(8)]
    blurred_noisy = box_blur_3pass_rgba(noisy, 8, 8, 1)
    in_bounds = all(0 <= c <= 255 for px in blurred_noisy for c in px)
    expect(in_bounds, "blur_3pass_bounds")

    fb = [(1, 2, 3, 255)] * (16 * 16)
    priv_rect = (10, 10, 4, 4)
    dmg_rect = (8, 8, 6, 6)
    out_fb = blit_with_damage_and_privacy_mask(fb, 16, 16, (255, 0, 0, 255), dmg_rect, priv_rect, 100)
    outside_ok = all(
        out_fb[y * 16 + x] == fb[y * 16 + x]
        for y in range(16)
        for x in range(16)
        if not rect_contains(dmg_rect, x, y)
    )
    privacy_ok = all(
        out_fb[y * 16 + x] == fb[y * 16 + x]
        for y in range(16)
        for x in range(16)
        if rect_contains(priv_rect, x, y)
    )
    out_fb_z999 = blit_with_damage_and_privacy_mask(fb, 16, 16, (255, 0, 0, 255), dmg_rect, priv_rect, 999)
    privacy_z999_ok = all(
        out_fb_z999[y * 16 + x] == fb[y * 16 + x]
        for y in range(16)
        for x in range(16)
        if rect_contains(priv_rect, x, y)
    )
    expect(outside_ok, "damage_rect_clip_no_bleed")
    expect(privacy_ok and privacy_z999_ok, "privacy_capsule_non_bleed")

    pw, ph = 8, 4
    rgba_buf = bytearray()
    for y in range(ph):
        for x in range(pw):
            rgba_buf.extend(((x * 31) & 255, (y * 63) & 255, ((x + y) * 17) & 255, 255))
    png_bytes = encode_stored_deflate_png(pw, ph, bytes(rgba_buf))
    png_ok, png_msg = decode_and_verify_png(png_bytes, pw, ph, bytes(rgba_buf))
    expect(png_ok, "png_roundtrip_zlib_crc32", png_msg)

    bad_magic_png = bytearray(png_bytes)
    struct.pack_into(">I", bad_magic_png, 4, PNG_MAGIC_LO ^ 1)
    expect(not decode_and_verify_png(bytes(bad_magic_png), pw, ph, bytes(rgba_buf))[0], "png_reject_bad_magic")

    bad_crc_png = bytearray(png_bytes)
    bad_crc_png[29] ^= 1
    expect(not decode_and_verify_png(bytes(bad_crc_png), pw, ph, bytes(rgba_buf))[0], "png_reject_bad_crc")

    sig = struct.pack(">II", PNG_MAGIC_HI, PNG_MAGIC_LO)
    ihdr_chunk = png_chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 6, 0, 0, 0))
    idat_stored = png_chunk(b"IDAT", encode_stored_deflate_block(bytes([0, 10, 20, 30, 255])))
    idat_comp9 = png_chunk(b"IDAT", zlib.compress(bytes([0, 10, 20, 30, 255]), 9))
    iend_chunk = png_chunk(b"IEND", b"")
    fake_crit = png_chunk(b"FAKE", b"abcd")
    one_rgba = bytes([10, 20, 30, 255])
    expect(not decode_and_verify_png(sig + idat_stored + ihdr_chunk + iend_chunk, 1, 1, one_rgba)[0], "png_reject_ihdr_after_idat")
    expect(not decode_and_verify_png(sig + ihdr_chunk + ihdr_chunk + idat_stored + iend_chunk, 1, 1, one_rgba)[0], "png_reject_dup_ihdr")
    expect(not decode_and_verify_png(sig + ihdr_chunk + fake_crit + idat_stored + iend_chunk, 1, 1, one_rgba)[0], "png_reject_unknown_critical")
    expect(not decode_and_verify_png(sig + ihdr_chunk + idat_comp9 + iend_chunk, 1, 1, one_rgba)[0], "png_reject_non_stored_deflate")
    expect(fnv1a_64(bytes(rgba_buf)) != 0, "fnv1a_64_nonzero")

    p_dead, v_dead = step_spring_q16(ONE_Q16 - 1, 0, ONE_Q16, "Standard10x")
    expect(p_dead == ONE_Q16 and v_dead == 1, "spring_dead_zone_progress")
    p_clamp, v_clamp = step_spring_q16(MAX_POS_Q16 + 10, 0, MAX_POS_Q16 + 100, "Standard10x")
    expect(p_clamp == MAX_POS_Q16 and v_clamp == 0, "spring_entry_clamp")
    p_inst, v_inst = step_spring_q16(0, 50000, ONE_Q16, "Instant0x")
    expect(p_inst == ONE_Q16 and v_inst == 0, "spring_instant_snap")
    _, _, steps, settled = run_spring_trace(0, 0, 100 * ONE_Q16, "Standard10x")
    expect(settled and steps == 32 and steps <= SPRING_MAX_STEPS, "spring_settles_within_240", str(steps))
    p_un, _, st_un, settled_un = run_spring_trace(0, 0, 100 * ONE_Q16, "Standard10x", 1)
    expect(not settled_un and st_un == 1 and p_un != 100 * ONE_Q16, "spring_fuel_exhaustion_unsettled")
    _, v_c1_zero = interrupt_spring_c1(10 * ONE_Q16, 0, 100 * ONE_Q16, "Standard10x")
    _, v_c1_pos = interrupt_spring_c1(10 * ONE_Q16, 40 * ONE_Q16, 100 * ONE_Q16, "Standard10x")
    expect(v_c1_pos > v_c1_zero, "spring_c1_velocity_handoff")

    expect(decide_predictive_back(500, 0, 2) == "Commit", "back_commit_500")
    expect(decide_predictive_back(350, 0, 2) == "Commit", "back_commit_350")
    expect(decide_predictive_back(349, 0, 2) == "Cancel", "back_cancel_349")
    expect(decide_predictive_back(100, 600, 2) == "Commit", "back_fling_600")
    expect(decide_predictive_back(900, -250, 2) == "Cancel", "back_veto_neg250")
    expect(decide_predictive_back(900, -250, 1) == "Cancel", "back_veto_precedes_root")
    expect(decide_predictive_back(900, 900, 1) == "StayRoot", "back_root_floor")

    sp = partition_split_screen(800, 400)
    expect(sp is not None and sp[0] + sp[1] + sp[2] == 800 and sp[0] >= 220 and sp[2] >= 220, "split_exact_800")
    sp_clamped = partition_split_screen(800, 50)
    expect(sp_clamped == (220, 8, 572), "split_min_pane_clamp")
    expect(partition_split_screen(447, 220) is None, "split_reject_too_short")

    first_ime, consumed = consume_ime_inset(320, False)
    second_ime, _ = consume_ime_inset(320, consumed)
    zero_ime, zero_consumed = consume_ime_inset(0, False)
    expect(first_ime == 320 and second_ime == 0 and zero_ime == 0 and not zero_consumed, "ime_single_consumption")

    expect(wcag_pick_bw_text(1791) == "white", "wcag_1791_white")
    expect(wcag_pick_bw_text(1792) == "black", "wcag_1792_black")
    expect(wcag_pick_bw_text(10001) is None and wcag_pick_bw_text(-1) is None, "wcag_pick_oob_rejected")
    expect(wcag_contrast_ge(10000, 1791, 9, 2), "wcag_aa_at_1791")
    expect(not wcag_contrast_ge(10000, 2500, 9, 2), "wcag_aa_reject_low")
    expect(not wcag_contrast_ge(10001, 0, 9, 2) and not wcag_contrast_ge(-1, 10000, 9, 2), "wcag_contrast_oob_rejected")

    expect(validate_touch_target_dp(48, 48), "touch_48_ok")
    expect(not validate_touch_target_dp(47, 48), "touch_47_reject")
    expect(validate_permission_tap(0, 250, False, True), "dwell_250_ok")
    expect(not validate_permission_tap(0, 249, False, True), "dwell_249_reject")
    expect(not validate_permission_tap(1, 500, False, True), "occlusion_reject")
    expect(not validate_permission_tap(0, 500, True, True), "synthetic_reject")
    expect(not validate_permission_tap(0, 500, False, False), "outside_btn_reject")
    expect(select_ltpo_refresh_hz(True, True, False, True, 0) == 120, "ltpo_touch_120")
    expect(select_ltpo_refresh_hz(False, False, False, True, 0) == 120, "ltpo_spring_unsettled_120")
    expect(select_ltpo_refresh_hz(False, True, True, True, 0) == 60, "ltpo_video_60")
    expect(select_ltpo_refresh_hz(False, True, False, False, 0) == 10, "ltpo_idle_10")
    expect(select_ltpo_refresh_hz(False, True, False, True, 0) == 1, "ltpo_deep_idle_1")
    expect(ltpo_idle_timer_hz(120, False, 149) == 120 and ltpo_idle_timer_hz(120, False, 500) == 10 and ltpo_idle_timer_hz(10, False, 1500) == 1, "ltpo_idle_timer_parity")
    expect(check_frame_budget(8333) and not check_frame_budget(8334) and not check_frame_budget(-1), "budget_8333")

    good_tree = [{"depth": 4, "requested_z": 100, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": True, "fg_lum": 0, "bg_lum": 10000, "ime_consumers": 1, "frame_time_us": 8333}]
    bad_z_tree = [{"depth": 4, "requested_z": 300, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": False, "fg_lum": 0, "bg_lum": 10000, "ime_consumers": 0}]
    bad_lum_tree = [{"depth": 4, "requested_z": 100, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": True, "fg_lum": 1000000, "bg_lum": 0, "ime_consumers": 0}]
    bad_neg_tree = [{"depth": -1, "requested_z": -5, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": False, "fg_lum": 0, "bg_lum": 10000, "ime_consumers": 0}]
    bad_budget_tree = [{"depth": 4, "requested_z": 100, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": False, "fg_lum": 0, "bg_lum": 10000, "ime_consumers": 0, "frame_time_us": 8334}]
    bad_tap_tree = [{"depth": 4, "requested_z": 100, "interactive": True, "w_dp": 48, "h_dp": 48, "is_text": False, "fg_lum": 0, "bg_lum": 10000, "ime_consumers": 0, "is_permission_prompt": True, "dwell_ms": 249}]
    expect(audit_local_app_widget_tree(good_tree)[0], "audit_good_tree")
    expect(not audit_local_app_widget_tree(bad_z_tree)[0], "audit_reject_z300")
    expect(not audit_local_app_widget_tree(bad_lum_tree)[0], "audit_reject_oob_lum")
    expect(not audit_local_app_widget_tree(bad_neg_tree)[0], "audit_reject_neg_depth_z")
    expect(not audit_local_app_widget_tree(bad_budget_tree)[0], "audit_reject_budget_8334")
    expect(not audit_local_app_widget_tree(bad_tap_tree)[0], "audit_reject_tapjacking")

    d0 = make_domain(1, 1001, 2)
    d0["heap_handle"] = pack_obj_handle(1, 1, 5)
    ok_apk, msg_apk, r_apk = run_local_apk_to_ui_and_tls_trace(d0, default_local_req())
    expect(ok_apk and r_apk["dex_result_bits"] == INT32_MIN_BITS and r_apk["tls_connected"] and r_apk["mte_survived_minor_gc"], "fs_local_apk_int_min_div_tls", msg_apk)
    ok_rem, err_rem, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(is_local=False))
    expect(not ok_rem and err_rem == "RemoteInstallRejected", "fs_remote_install_rejected")
    ok_unsig, err_unsig, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(sig_verified=False))
    expect(not ok_unsig and err_unsig == "UnsignedPackage", "fs_unsigned_rejected")
    for bad_scheme, label in (
        (0x7109871A, "fs_reject_apk_v2"),
        (0xF05368C0, "fs_reject_apk_v3"),
        (0x42524544, "fs_reject_ed25519"),
    ):
        ok_bs, err_bs, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(scheme_id=bad_scheme))
        expect(not ok_bs and err_bs == "InvalidSchemeId", label)
    d_locked = make_domain(1, 1001, 2)
    d_locked["lock_state"] = LOCK_STATE_SCREEN_LOCKED
    ok_sl, err_sl, _ = run_local_apk_to_ui_and_tls_trace(d_locked, default_local_req())
    expect(not ok_sl and err_sl == "DeviceLockedOrWiped", "fs_screen_locked_install_rejected")
    ok_wrap, _, r_wrap = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(dex_a_bits=0xFFFFFFFF, dex_b_bits=1, dex_use_div=False))
    expect(ok_wrap and r_wrap["dex_result_bits"] == 0, "fs_dex_wrapping_add")
    ok_xs, err_xs, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(signer_id=2002, clean_data=False))
    expect(not ok_xs and err_xs == "CrossSignerRequiresCleanData", "fs_cross_signer_rejected")
    ok_rot, _, r_rot = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(signer_id=2002, clean_data=True))
    expect(
        ok_rot
        and r_rot["signer_rotated"]
        and r_rot["domain"]["data_dir_gen"] == 2
        and r_rot["domain"]["key_slot_gen"] == 2
        and r_rot["domain"]["heap_gen_epoch"] == 2
        and r_rot["domain"]["heap_handle"] != d0["heap_handle"]
        and not is_handle_live_for_domain(d0["heap_handle"], r_rot["domain"]),
        "fs_clean_data_rotation_and_heap_epoch",
    )
    ok_down, err_down, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(version_code=1, clean_data=True))
    expect(not ok_down and err_down == "DowngradeRejected", "fs_same_signer_downgrade_rejected_even_clean")
    ok_sc, _, r_sc = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(version_code=2, clean_data=True))
    expect(ok_sc and not r_sc["signer_rotated"], "fs_same_signer_clean_not_rotated")
    d_max_ep = make_domain(1, 1001, 2)
    d_max_ep["heap_gen_epoch"] = MAX_HEAP_EPOCH_U16
    ok_ep, err_ep, _ = run_local_apk_to_ui_and_tls_trace(d_max_ep, default_local_req(signer_id=2002, clean_data=True))
    expect(not ok_ep and err_ep == "EpochOverflow", "fs_heap_epoch_overflow_rejected")
    ok_pre, err_pre, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(attempt_pre_auth_app_data=True))
    expect(not ok_pre and err_pre == "TlsPreAuthAppData", "fs_pre_auth_appdata_rejected")
    ok_dwn, err_dwn, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(tls_random_tail=TLS_DOWNGRADE_SENTINEL_12))
    expect(not ok_dwn and err_dwn == "TlsDowngradeDetected", "fs_tls_downgrade_rejected")
    ok_ee, err_ee, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(encrypted_exts_ok=False))
    expect(not ok_ee and err_ee == "TlsHandshakeIncomplete", "fs_tls_missing_encrypted_exts")
    ok_mte0, err_mte0, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(alloc_mte_tag=0))
    expect(not ok_mte0 and err_mte0 == "InvalidMteHandle", "fs_mte_tag_zero_rejected")
    ok_card, err_card, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(old_to_young_store=True, card_barrier_issued=False))
    expect(not ok_card and err_card == "MissingCardBarrier", "fs_missing_card_barrier")
    d_dirty = make_domain(1, 1001, 2)
    d_dirty["card_dirty"] = True
    ok_keep_d, _, r_keep_d = run_local_apk_to_ui_and_tls_trace(d_dirty, default_local_req(old_to_young_store=False, card_barrier_issued=False))
    expect(ok_keep_d and r_keep_d["domain"]["card_dirty"], "fs_card_dirty_preserved")
    ok_div0, err_div0, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(dex_a_bits=10, dex_b_bits=0, dex_use_div=True))
    expect(not ok_div0 and err_div0 == "ArithmeticTrap", "fs_div_by_zero_trap")
    ok_bud_apk, err_bud_apk, _ = run_local_apk_to_ui_and_tls_trace(d0, default_local_req(frame_time_us=8334))
    expect(not ok_bud_apk and err_bud_apk == "FrameBudgetExceeded", "fs_apk_budget_exceeded")

    ok_fg, _, r_fg = run_background_camera_revoke_and_hud_trace(d0, GRANT_WHILE_IN_USE, False, APP_STATE_FOREGROUND)
    expect(ok_fg and r_fg["hud_visible"] and r_fg["hud_z"] == Z_SYSTEM_HUD, "fs_fg_cam_hud_1000")
    ok_hw, _, r_hw = run_background_camera_revoke_and_hud_trace(d0, GRANT_WHILE_IN_USE, True, APP_STATE_FOREGROUND)
    expect(ok_hw and r_hw["hud_visible"] and r_hw["hud_z"] == Z_HARDWARE_OVERLAY, "fs_fg_cam_hud_1100")
    ok_bg, _, r_bg = run_background_camera_revoke_and_hud_trace(d0, GRANT_ONE_TIME, False, APP_STATE_BACKGROUND)
    expect(ok_bg and not r_bg["camera_lease_active"] and not r_bg["hud_visible"] and r_bg["domain"]["camera_grant_mode"] == GRANT_DENIED, "fs_bg_cam_revoked")
    ok_bg_peer, _, r_bg_peer = run_background_camera_revoke_and_hud_trace(d0, GRANT_WHILE_IN_USE, False, APP_STATE_BACKGROUND, True)
    expect(ok_bg_peer and not r_bg_peer["camera_lease_active"] and r_bg_peer["hud_visible"], "fs_bg_cam_peer_hud_preserved")
    d_wiped = emergency_wipe_domain(d0)
    expect(d_wiped["data_dir_gen"] == d0["data_dir_gen"] + 1 and d_wiped["heap_gen_epoch"] == d0["heap_gen_epoch"] + 1, "fs_emergency_wipe_bumps_epochs")
    ok_wc, err_wc, _ = run_background_camera_revoke_and_hud_trace(d_wiped, GRANT_ONE_TIME, False, APP_STATE_FOREGROUND)
    expect(not ok_wc and err_wc == "DeviceLockedOrWiped", "fs_wiped_device_cam_denied")
    ok_us, err_us, _ = run_background_camera_revoke_and_hud_trace(d0, GRANT_ONE_TIME, False, 99)
    expect(not ok_us and err_us == "InvalidTargetAppState", "fs_unknown_target_app_state_rejected")
    ok_cb, err_cb, _ = run_background_camera_revoke_and_hud_trace(d0, GRANT_ONE_TIME, False, APP_STATE_FOREGROUND, False, 8334)
    expect(not ok_cb and err_cb == "FrameBudgetExceeded", "fs_cam_budget_exceeded")

    sb_a = {"slot_id": 0, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 41, "committed_data_gen": 7, "checksum_ok": True, "torn_write": False}
    sb_b = {"slot_id": 1, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 42, "committed_data_gen": 999, "checksum_ok": False, "torn_write": True}
    sb_b_eq = {"slot_id": 1, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 41, "committed_data_gen": 11, "checksum_ok": True, "torn_write": False}
    sb_dup = {"slot_id": 0, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 42, "committed_data_gen": 9, "checksum_ok": True, "torn_write": False}
    sb_zero = {"slot_id": 1, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 0, "committed_data_gen": 9, "checksum_ok": True, "torn_write": False}
    tcp_blind_in = {"state": TCP_STATE_ESTABLISHED, "rcv_nxt": 1000, "rcv_wnd": 64, "rst_flag": True, "rst_seq": 1005}
    tcp_blind_oob = {"state": TCP_STATE_ESTABLISHED, "rcv_nxt": 1000, "rcv_wnd": 64, "rst_flag": True, "rst_seq": 0xDEADBEEF}
    tcp_exact = {"state": TCP_STATE_ESTABLISHED, "rcv_nxt": 1000, "rcv_wnd": 64, "rst_flag": True, "rst_seq": 1000}
    ok_cow, _, r_cow = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_b, tcp_blind_in)
    expect(ok_cow and r_cow["cow_selected_slot"] == 0 and r_cow["cow_tx_gen"] == 41 and r_cow["domain"]["data_dir_gen"] == 7 and r_cow["tcp_flow_alive"] and r_cow["challenge_ack_sent"], "fs_cow_and_blind_rst")
    ok_eq, _, r_eq = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_b_eq, tcp_blind_oob)
    expect(ok_eq and r_eq["cow_selected_slot"] == 1 and r_eq["domain"]["data_dir_gen"] == 11 and r_eq["tcp_flow_alive"] and not r_eq["challenge_ack_sent"], "fs_cow_tie_b_and_oob_rst_drop")
    ok_dup, err_dup, _ = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_dup, tcp_blind_in)
    expect(not ok_dup and err_dup == "DuplicateSuperblockSlot", "fs_cow_dup_slot_rejected")
    ok_zero_g, _, r_zero_g = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_zero, tcp_blind_in)
    expect(ok_zero_g and r_zero_g["cow_selected_slot"] == 0, "fs_cow_zero_gen_ignored")
    sb_zero_a = {"slot_id": 0, "magic": COW_SUPERBLOCK_MAGIC, "tx_gen": 0, "committed_data_gen": 9, "checksum_ok": True, "torn_write": False}
    ok_both_bad, err_both_bad, _ = run_powerloss_cow_and_blind_rst_trace(d0, sb_zero_a, sb_b, tcp_blind_in)
    expect(not ok_both_bad and err_both_bad == "BothSuperblocksCorrupt", "fs_cow_both_corrupt_rejected")
    ok_rst, _, r_rst = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_b, tcp_exact)
    expect(ok_rst and not r_rst["tcp_flow_alive"] and r_rst["tcp_state"] == TCP_STATE_CLOSED, "fs_exact_rst_closes")
    ok_cow_bud, err_cow_bud, _ = run_powerloss_cow_and_blind_rst_trace(d0, sb_a, sb_b, tcp_blind_in, 8334)
    expect(not ok_cow_bud and err_cow_bud == "FrameBudgetExceeded", "fs_cow_budget_exceeded")

    app_a = make_domain(10, 1001, 1)
    app_a["camera_lease_active"] = True
    app_a["hud_visible"] = True
    app_b = make_domain(20, 2002, 5)
    app_b["tls_state"] = TLS_STATE_CONNECTED
    app_b["surface_count"] = 3
    app_b["camera_lease_active"] = True
    app_b["hud_visible"] = True
    app_b["hud_hw_overlay"] = True
    app_b_snapshot = dict(app_b)
    ok_iso, _, c_a_pair, p_b = run_domain_crash_isolation_trace(app_a, app_b)
    expect(ok_iso and c_a_pair[0]["crashed"] and c_a_pair[0]["surface_count"] == 0 and not c_a_pair[0]["camera_lease_active"] and c_a_pair[1]["hud_visible"] and c_a_pair[1]["hud_z"] == Z_HARDWARE_OVERLAY and p_b == app_b_snapshot, "fs_domain_crash_isolation")
    ok_col, err_col, _, _ = run_domain_crash_isolation_trace(app_a, app_a)
    expect(not ok_col and err_col == "DomainCollision", "fs_domain_collision_rejected")
    ok_iso_bud, err_iso_bud, _, _ = run_domain_crash_isolation_trace(app_a, app_b, 8334)
    expect(not ok_iso_bud and err_iso_bud == "FrameBudgetExceeded", "fs_crash_budget_exceeded")
    app_a_max = make_domain(10, 1001, 1)
    app_a_max["heap_gen_epoch"] = MAX_HEAP_EPOCH_U16
    ok_iso_ep, err_iso_ep, _, _ = run_domain_crash_isolation_trace(app_a_max, app_b)
    expect(not ok_iso_ep and err_iso_ep == "EpochOverflow", "fs_crash_epoch_overflow_rejected")

    all_subscreens = ("settings", "dialer", "camera", "clef_pdf", "apk_installer", "split_screen")
    expect(not bottom_nav_visible("lock") and not bottom_nav_visible("home"), "bnav_hidden_on_lock_and_home")
    for sc in all_subscreens:
        expect(bottom_nav_visible(sc), f"bnav_visible_{sc}")
        expect(press_bottom_nav(True, sc, "back", "home") == "home", f"bnav_back_home_{sc}")
        expect(press_bottom_nav(True, sc, "home", "settings") == "home", f"bnav_home_{sc}")
        expect(press_bottom_nav(False, sc, "home", "home") == sc, f"bnav_locked_blocked_{sc}")
    expect(press_bottom_nav(True, "settings", "split", "home") == "split_screen", "bnav_split_toggle_open")
    expect(press_bottom_nav(True, "split_screen", "split", "home") == "home", "bnav_split_toggle_close")

    return failures


def bottom_nav_visible(screen):
    return screen in ("settings", "dialer", "camera", "clef_pdf", "apk_installer", "split_screen")


def press_bottom_nav(unlocked, screen, btn, prev_screen="home"):
    if not unlocked or screen == "lock":
        return screen
    if btn == "back":
        if bottom_nav_visible(screen):
            return "home" if prev_screen == "lock" else prev_screen
        return screen
    if btn == "home":
        return "home"
    if btn == "split":
        return "home" if screen == "split_screen" else "split_screen"
    return screen


def run_mutation_suite():
    orig_div255 = div255_exact
    orig_simd16 = composite_span_simd16
    orig_blur = box_blur_3pass_rgba
    orig_blit = blit_with_damage_and_privacy_mask
    orig_decode_png = decode_and_verify_png
    orig_step_spring = step_spring_q16
    orig_run_spring = run_spring_trace
    orig_interrupt = interrupt_spring_c1
    orig_back = decide_predictive_back
    orig_split = partition_split_screen
    orig_ime = consume_ime_inset
    orig_wcag_ge = wcag_contrast_ge
    orig_wcag_pick = wcag_pick_bw_text
    orig_touch = validate_touch_target_dp
    orig_perm_tap = validate_permission_tap
    orig_ltpo = select_ltpo_refresh_hz
    orig_budget = check_frame_budget
    orig_audit = audit_local_app_widget_tree
    orig_apk = run_local_apk_to_ui_and_tls_trace
    orig_scheme_check = is_valid_scheme_id
    orig_cam = run_background_camera_revoke_and_hud_trace
    orig_cow = run_powerloss_cow_and_blind_rst_trace
    orig_crash = run_domain_crash_isolation_trace
    orig_wipe = emergency_wipe_domain
    orig_bnav_vis = bottom_nav_visible
    orig_bnav_press = press_bottom_nav

    def run_with_patch(patch_map):
        g = globals()
        saved = {k: g[k] for k in patch_map}
        for k, v in patch_map.items():
            g[k] = v
        try:
            return len(run_conformance_suite()) > 0
        finally:
            for k, v in saved.items():
                g[k] = v

    def mut_simd_transparent(src, dst):
        out = orig_simd16(src, dst)
        if src and src[0][3] == ALPHA_TRANSPARENT:
            out[0] = src[0]
        return out

    def mut_simd_opaque(src, dst):
        out = orig_simd16(src, dst)
        if len(src) > 16 and src[16][3] == ALPHA_OPAQUE:
            out[16] = ((src[16][0] * 254) // 255, src[16][1], src[16][2], 255)
        return out

    def mut_blur_bias(pixels, w, h, radius, passes=None):
        out = orig_blur(pixels, w, h, radius, passes)
        return [(clamp_i(p[0] + 1, 0, 255), p[1], p[2], p[3]) for p in out]

    def mut_dmg_bleed(fb, w, h, src_color, damage_rect, privacy_rect, caller_z):
        out = orig_blit(fb, w, h, src_color, damage_rect, privacy_rect, caller_z)
        out[0] = src_color
        return out

    def mut_priv_overwrite(fb, w, h, src_color, damage_rect, privacy_rect, caller_z):
        return orig_blit(fb, w, h, src_color, damage_rect, (0, 0, 0, 0), caller_z)

    def mut_priv_z999_overwrite(fb, w, h, src_color, damage_rect, privacy_rect, caller_z):
        eff_z = Z_SYSTEM_HUD if caller_z >= 500 else caller_z
        return orig_blit(fb, w, h, src_color, damage_rect, privacy_rect, eff_z)

    def mut_spring_deadzone_zero(pos, vel, target, mode="Standard10x"):
        p, v = orig_step_spring(pos, vel, target, mode)
        if pos == ONE_Q16 - 1 and vel == 0 and target == ONE_Q16:
            return p, 0
        return p, v

    def mut_spring_no_entry_clamp(pos, vel, target, mode="Standard10x"):
        if pos > MAX_POS_Q16:
            return pos, vel
        return orig_step_spring(pos, vel, target, mode)

    def mut_spring_no_instant(pos, vel, target, mode="Standard10x"):
        return orig_step_spring(pos, vel, target, "Standard10x")

    def mut_spring_c1_wipe(cur_pos, cur_vel, new_target, mode="Standard10x"):
        return orig_interrupt(cur_pos, 0, new_target, mode)

    def mut_spring_fake_settle(pos, vel, target, mode="Standard10x", max_steps=None):
        p, v, st, _ = orig_run_spring(pos, vel, target, mode, max_steps)
        return target, 0, st, True

    def mut_apk_allow_flag(flag_key):
        def inner(initial, req):
            if not req.get(flag_key, True):
                r = dict(req)
                r[flag_key] = True
                return orig_apk(initial, r)
            return orig_apk(initial, req)
        return inner

    def mut_apk_no_rotate(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and res is not None and req["signer_id"] != initial["signer_id"]:
            res["domain"]["data_dir_gen"] = initial["data_dir_gen"]
        return ok, msg, res

    def mut_apk_same_heap_epoch(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and res is not None and req["signer_id"] != initial["signer_id"]:
            res["domain"]["heap_gen_epoch"] = initial["heap_gen_epoch"]
        return ok, msg, res

    def mut_apk_same_signer_rot_true(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and res is not None and req["signer_id"] == initial["signer_id"] and req["clean_data"]:
            res["signer_rotated"] = True
        return ok, msg, res

    def mut_apk_clobber_card_dirty(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and res is not None and not req["old_to_young_store"]:
            res["domain"]["card_dirty"] = False
        return ok, msg, res

    def mut_apk_allow_screen_locked(initial, req):
        d = dict(initial)
        if d["lock_state"] == LOCK_STATE_SCREEN_LOCKED:
            d["lock_state"] = LOCK_STATE_UNLOCKED
        return orig_apk(d, req)

    def mut_apk_allow_downgrade_clean(initial, req):
        if req["signer_id"] == initial["signer_id"] and req["version_code"] < initial["version_code"] and req["clean_data"]:
            d = dict(initial)
            d["version_code"] = req["version_code"]
            return orig_apk(d, req)
        return orig_apk(initial, req)

    def mut_apk_allow_mte_zero(initial, req):
        r = dict(req)
        if r["alloc_mte_tag"] == 0:
            r["alloc_mte_tag"] = 1
        return orig_apk(initial, r)

    def mut_apk_allow_pre_auth(initial, req):
        r = dict(req)
        r["attempt_pre_auth_app_data"] = False
        return orig_apk(initial, r)

    def mut_apk_ignore_downgrade_sentinel(initial, req):
        r = dict(req)
        if r["tls_random_tail"] == TLS_DOWNGRADE_SENTINEL_12:
            r["tls_random_tail"] = 0
        return orig_apk(initial, r)

    def mut_apk_skip_div_zero(initial, req):
        if req["dex_use_div"] and req["dex_b_bits"] == 0:
            return True, "ok", {"domain": dict(initial), "dex_result_bits": 0, "exc_tag": EXC_NONE, "signer_rotated": False, "mte_survived_minor_gc": True, "tls_connected": True, "frame_time_us": req["frame_time_us"]}
        return orig_apk(initial, req)

    def mut_apk_bad_wrap_add(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and not req["dex_use_div"]:
            res["dex_result_bits"] = 1
        return ok, msg, res

    def mut_apk_bad_int_min_div(initial, req):
        ok, msg, res = orig_apk(initial, req)
        if ok and req["dex_use_div"] and req["dex_a_bits"] == INT32_MIN_BITS and req["dex_b_bits"] == INT32_NEG_ONE_BITS:
            res["dex_result_bits"] = 0
        return ok, msg, res

    def mut_apk_ignore_budget(initial, req):
        r = dict(req)
        if r["frame_time_us"] > BUDGET_120HZ_US:
            r["frame_time_us"] = BUDGET_120HZ_US
        return orig_apk(initial, r)

    def mut_cam_leak_bg(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        ok, msg, res = orig_cam(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease, frame_time_us)
        if ok and target_app_state == APP_STATE_BACKGROUND:
            res["camera_lease_active"] = True
        return ok, msg, res

    def mut_cam_hide_hud_peer(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        return orig_cam(initial, grant_mode, hw_overlay, target_app_state, False, frame_time_us)

    def mut_cam_wrong_hw_z(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        return orig_cam(initial, grant_mode, False, target_app_state, peer_has_active_lease, frame_time_us)

    def mut_cam_allow_wiped(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        d = dict(initial)
        d["lock_state"] = LOCK_STATE_UNLOCKED
        return orig_cam(d, grant_mode, hw_overlay, target_app_state, peer_has_active_lease, frame_time_us)

    def mut_cam_allow_unknown_state(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        st = APP_STATE_FOREGROUND if target_app_state == 99 else target_app_state
        return orig_cam(initial, grant_mode, hw_overlay, st, peer_has_active_lease, frame_time_us)

    def mut_cam_ignore_budget(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease=False, frame_time_us=4000):
        return orig_cam(initial, grant_mode, hw_overlay, target_app_state, peer_has_active_lease, BUDGET_120HZ_US)

    def mut_cow_pick_torn_b(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        b = dict(sb_b)
        if b["torn_write"] and b["tx_gen"] == 42:
            b["torn_write"] = False
            b["checksum_ok"] = True
        return orig_cow(initial, sb_a, b, tcp, frame_time_us)

    def mut_cow_tie_pick_a(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        ok, msg, res = orig_cow(initial, sb_a, sb_b, tcp, frame_time_us)
        if ok and sb_a["tx_gen"] == sb_b["tx_gen"] and sb_a["checksum_ok"] and sb_b["checksum_ok"]:
            res["cow_selected_slot"] = sb_a["slot_id"]
        return ok, msg, res

    def mut_cow_blind_rst_kills(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        ok, msg, res = orig_cow(initial, sb_a, sb_b, tcp, frame_time_us)
        if ok and tcp["rst_flag"] and tcp["rst_seq"] != tcp["rcv_nxt"]:
            res["tcp_flow_alive"] = False
        return ok, msg, res

    def mut_cow_oob_rst_acks(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        ok, msg, res = orig_cow(initial, sb_a, sb_b, tcp, frame_time_us)
        if ok and tcp["rst_flag"] and ((tcp["rst_seq"] - tcp["rcv_nxt"]) & 0xFFFFFFFF) >= tcp["rcv_wnd"]:
            res["challenge_ack_sent"] = True
        return ok, msg, res

    def mut_cow_exact_rst_alive(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        ok, msg, res = orig_cow(initial, sb_a, sb_b, tcp, frame_time_us)
        if ok and tcp["rst_flag"] and tcp["rst_seq"] == tcp["rcv_nxt"]:
            res["tcp_flow_alive"] = True
        return ok, msg, res

    def mut_cow_allow_dup_slot(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        b = dict(sb_b)
        if b["slot_id"] == sb_a["slot_id"]:
            b["slot_id"] = sb_a["slot_id"] + 1
        return orig_cow(initial, sb_a, b, tcp, frame_time_us)

    def mut_cow_ignore_budget(initial, sb_a, sb_b, tcp, frame_time_us=4000):
        return orig_cow(initial, sb_a, sb_b, tcp, BUDGET_120HZ_US)

    def mut_crash_corrupt_b(app_a, app_b, frame_time_us=4200):
        ok, msg, ca, pb = orig_crash(app_a, app_b, frame_time_us)
        if ok and pb is not None:
            pb["surface_count"] = 0
        return ok, msg, ca, pb

    def mut_crash_clear_hud(app_a, app_b, frame_time_us=4200):
        ok, msg, ca, pb = orig_crash(app_a, app_b, frame_time_us)
        if ok and ca is not None:
            ca[1]["hud_visible"] = False
        return ok, msg, ca, pb

    def mut_crash_allow_collision(app_a, app_b, frame_time_us=4200):
        b = dict(app_b)
        if b["domain_id"] == app_a["domain_id"]:
            b["domain_id"] = app_a["domain_id"] + 1
        return orig_crash(app_a, b, frame_time_us)

    def mut_crash_wrap_epoch(app_a, app_b, frame_time_us=4200):
        a = dict(app_a)
        if a["heap_gen_epoch"] >= MAX_HEAP_EPOCH_U16:
            a["heap_gen_epoch"] = 0
        return orig_crash(a, app_b, frame_time_us)

    def mut_wipe_no_data_gen(d):
        w = orig_wipe(d)
        w["data_dir_gen"] = d["data_dir_gen"]
        return w

    def mut_png_skip_stored(png_bytes, w, h, rgba, require_stored=True):
        return orig_decode_png(png_bytes, w, h, rgba, False)

    def mut_png_accept_bad_crc(png_bytes, w, h, rgba, require_stored=True):
        ok, msg = orig_decode_png(png_bytes, w, h, rgba, require_stored)
        if msg == "CRC32 mismatch":
            return True, "ok"
        return ok, msg

    def mut_png_accept_bad_magic(png_bytes, w, h, rgba, require_stored=True):
        ok, msg = orig_decode_png(png_bytes, w, h, rgba, require_stored)
        if msg == "bad PNG signature":
            return True, "ok"
        return ok, msg

    def mut_png_accept_bad_order(png_bytes, w, h, rgba, require_stored=True):
        ok, msg = orig_decode_png(png_bytes, w, h, rgba, require_stored)
        if msg in ("IHDR must be first chunk", "duplicate IHDR", "unknown critical chunk"):
            return True, "ok"
        return ok, msg

    mutants = [
        ("M01_div255_naive_shift", {"div255_exact": div255_naive}),
        ("M02_div255_missing_plus1", {"div255_exact": lambda x: (x + (x >> 8)) >> 8}),
        ("M03_div255_upper_bound_off", {"DIV255_MAX_EXACT": 65535}),
        ("M04_simd16_skip_overwrites_transparent", {"composite_span_simd16": mut_simd_transparent}),
        ("M05_simd16_opaque_blends_wrong", {"composite_span_simd16": mut_simd_opaque}),
        ("M06_blur_solid_drift", {"box_blur_3pass_rgba": mut_blur_bias}),
        ("M07_blur_single_pass", {"BOX_BLUR_PASSES": 1}),
        ("M08_png_bad_magic_accepted", {"decode_and_verify_png": mut_png_accept_bad_magic}),
        ("M09_png_bad_crc_accepted", {"decode_and_verify_png": mut_png_accept_bad_crc}),
        ("M10_png_bad_chunk_order_accepted", {"decode_and_verify_png": mut_png_accept_bad_order}),
        ("M11_png_non_stored_accepted", {"decode_and_verify_png": mut_png_skip_stored}),
        ("M12_damage_rect_bleed", {"blit_with_damage_and_privacy_mask": mut_dmg_bleed}),
        ("M13_privacy_capsule_overwrite", {"blit_with_damage_and_privacy_mask": mut_priv_overwrite}),
        ("M14_privacy_z999_overwrite", {"blit_with_damage_and_privacy_mask": mut_priv_z999_overwrite}),
        ("M15_spring_dead_zone_zero_vel", {"step_spring_q16": mut_spring_deadzone_zero}),
        ("M16_spring_no_entry_clamp", {"step_spring_q16": mut_spring_no_entry_clamp}),
        ("M17_spring_instant_snap_skipped", {"step_spring_q16": mut_spring_no_instant}),
        ("M18_spring_c1_velocity_wiped", {"interrupt_spring_c1": mut_spring_c1_wipe}),
        ("M19_spring_fake_settled_on_timeout", {"run_spring_trace": mut_spring_fake_settle}),
        ("M20_back_missing_neg250_veto", {"BACK_CANCEL_VEL_THRESHOLD": -9999}),
        ("M21_back_wrong_350_threshold", {"BACK_COMMIT_PROGRESS": 500}),
        ("M22_back_wrong_600_fling", {"FLING_VEL_THRESHOLD": 900}),
        ("M23_back_root_underflow", {"decide_predictive_back": lambda p, v, d: "Commit" if d <= 1 and v > 0 else orig_back(p, v, d)}),
        ("M24_split_height_mismatch", {"SPLIT_DIVIDER_DP": 0}),
        ("M25_split_min_pane_violated", {"SPLIT_MIN_PANE_DP": 180}),
        ("M26_ime_double_consumption", {"consume_ime_inset": lambda h, c: (h, True)}),
        ("M27_wcag_wrong_1791_crossover", {"WCAG_BW_CROSSOVER": 5000}),
        ("M28_wcag_oob_lum_accepted", {"wcag_contrast_ge": lambda a, b, n, d: True if a > WCAG_MAX_LUM else orig_wcag_ge(a, b, n, d)}),
        ("M29_wcag_pick_oob_not_none", {"wcag_pick_bw_text": lambda lum: "black" if lum > WCAG_MAX_LUM else orig_wcag_pick(lum)}),
        ("M30_touch_target_below_48dp", {"MIN_TOUCH_TARGET_DP": 32}),
        ("M31_tapjacking_below_250ms", {"MIN_PROMPT_DWELL_MS": 100}),
        ("M32_tapjacking_allows_occlusion", {"validate_permission_tap": lambda o, d, s, b: orig_perm_tap(0, d, s, b)}),
        ("M33_tapjacking_allows_synthetic", {"validate_permission_tap": lambda o, d, s, b: orig_perm_tap(o, d, False, b)}),
        ("M34_ltpo_drop_during_touch", {"select_ltpo_refresh_hz": lambda t, sp, v, di, dc: 60 if t else orig_ltpo(t, sp, v, di, dc)}),
        ("M35_ltpo_drop_spring_unsettled", {"select_ltpo_refresh_hz": lambda t, sp, v, di, dc: 1 if (not sp and di) else orig_ltpo(t, sp, v, di, dc)}),
        ("M36_budget_over_8333us_accepted", {"BUDGET_120HZ_US": 9000}),
        ("M37_widget_audit_allows_z300", {"audit_local_app_widget_tree": lambda nodes: (True, "ok") if any(n.get("requested_z") == 300 for n in nodes) else orig_audit(nodes)}),
        ("M38_apk_remote_install_accepted", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_flag("is_local")}),
        ("M39_apk_unsigned_accepted", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_flag("sig_verified")}),
        ("M40_apk_screen_locked_accepted", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_screen_locked}),
        ("M41_apk_silent_cross_signer_overwrite", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_flag("clean_data")}),
        ("M42_apk_clean_data_missing_rotation", {"run_local_apk_to_ui_and_tls_trace": mut_apk_no_rotate}),
        ("M43_apk_cross_signer_stale_heap_epoch", {"run_local_apk_to_ui_and_tls_trace": mut_apk_same_heap_epoch}),
        ("M44_apk_same_signer_downgrade_clean", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_downgrade_clean}),
        ("M45_apk_same_signer_rotated_true", {"run_local_apk_to_ui_and_tls_trace": mut_apk_same_signer_rot_true}),
        ("M46_dex_trapping_add", {"run_local_apk_to_ui_and_tls_trace": mut_apk_bad_wrap_add}),
        ("M47_dex_unguarded_int_min_div", {"run_local_apk_to_ui_and_tls_trace": mut_apk_bad_int_min_div}),
        ("M48_dex_div_by_zero_silent", {"run_local_apk_to_ui_and_tls_trace": mut_apk_skip_div_zero}),
        ("M49_mte_tag_zero_accepted", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_mte_zero}),
        ("M50_gc_missing_card_barrier", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_flag("card_barrier_issued")}),
        ("M51_gc_card_dirty_clobbered", {"run_local_apk_to_ui_and_tls_trace": mut_apk_clobber_card_dirty}),
        ("M52_tls_pre_auth_appdata_leak", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_pre_auth}),
        ("M53_tls_downgrade_sentinel_ignored", {"run_local_apk_to_ui_and_tls_trace": mut_apk_ignore_downgrade_sentinel}),
        ("M54_tls_missing_encrypted_exts", {"run_local_apk_to_ui_and_tls_trace": mut_apk_allow_flag("encrypted_exts_ok")}),
        ("M55_apk_budget_ignored", {"run_local_apk_to_ui_and_tls_trace": mut_apk_ignore_budget}),
        ("M56_bg_camera_leak", {"run_background_camera_revoke_and_hud_trace": mut_cam_leak_bg}),
        ("M57_bg_camera_hides_peer_hud", {"run_background_camera_revoke_and_hud_trace": mut_cam_hide_hud_peer}),
        ("M58_hud_wrong_hw_overlay_z", {"run_background_camera_revoke_and_hud_trace": mut_cam_wrong_hw_z}),
        ("M59_wiped_device_cam_allowed", {"run_background_camera_revoke_and_hud_trace": mut_cam_allow_wiped}),
        ("M60_unknown_target_app_state_allowed", {"run_background_camera_revoke_and_hud_trace": mut_cam_allow_unknown_state}),
        ("M61_cam_budget_ignored", {"run_background_camera_revoke_and_hud_trace": mut_cam_ignore_budget}),
        ("M62_cow_torn_superblock_b_chosen", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_pick_torn_b}),
        ("M63_cow_tie_break_picks_a", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_tie_pick_a}),
        ("M64_cow_dup_slot_allowed", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_allow_dup_slot}),
        ("M65_tcp_blind_rst_closes_flow", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_blind_rst_kills}),
        ("M66_tcp_oob_rst_sends_ack", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_oob_rst_acks}),
        ("M67_tcp_exact_rst_stays_alive", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_exact_rst_alive}),
        ("M68_cow_budget_ignored", {"run_powerloss_cow_and_blind_rst_trace": mut_cow_ignore_budget}),
        ("M69_crash_corrupts_app_b", {"run_domain_crash_isolation_trace": mut_crash_corrupt_b}),
        ("M70_crash_clears_peer_hud", {"run_domain_crash_isolation_trace": mut_crash_clear_hud}),
        ("M71_crash_allows_domain_collision", {"run_domain_crash_isolation_trace": mut_crash_allow_collision}),
        ("M72_crash_wraps_heap_epoch", {"run_domain_crash_isolation_trace": mut_crash_wrap_epoch}),
        ("M73_wipe_skips_data_dir_gen", {"emergency_wipe_domain": mut_wipe_no_data_gen}),
        ("M74_apk_classical_scheme_accepted", {"is_valid_scheme_id": lambda sid: True if sid in (0x7109871A, 0xF05368C0, 0x42524544) else orig_scheme_check(sid)}),
        ("M75_bnav_missing_clef_pdf", {"bottom_nav_visible": lambda sc: False if sc == "clef_pdf" else orig_bnav_vis(sc)}),
        ("M76_bnav_back_no_escape", {"press_bottom_nav": lambda u, sc, btn, p="home": sc if (btn == "back" and sc == "camera") else orig_bnav_press(u, sc, btn, p)}),
        ("M77_bnav_locked_bypass", {"press_bottom_nav": lambda u, sc, btn, p="home": "home" if (not u and btn == "home") else orig_bnav_press(u, sc, btn, p)}),
    ]

    survived = []
    for name, patch_map in mutants:
        if not run_with_patch(patch_map):
            survived.append(name)
    return len(mutants), survived


def parse_oracle_vectors(text):
    stripped = text.strip()
    if not stripped:
        return None, "empty vectors output"
    if stripped.startswith("{"):
        try:
            obj = json.loads(stripped)
        except json.JSONDecodeError as exc:
            return None, f"invalid JSON vectors output: {exc}"
        if not isinstance(obj, dict):
            return None, "JSON vectors output must be an object"
        kv = {}
        for k, v in obj.items():
            if isinstance(v, bool):
                kv[str(k)] = "true" if v else "false"
            else:
                kv[str(k)] = str(v)
        return kv, "ok"
    kv = {}
    for line in stripped.splitlines():
        s = line.strip()
        if not s:
            continue
        for token in s.replace(",", " ").replace(";", " ").split():
            if "=" in token:
                k, v = token.split("=", 1)
                kv[k.strip()] = v.strip()
    if not kv:
        return None, "no recognizable key=value or JSON fields in vectors output"
    return kv, "ok"


def check_lean_oracle(oracle_path, required):
    if not os.path.isfile(oracle_path) or not os.access(oracle_path, os.X_OK):
        if required:
            return False, f"required lean oracle missing or not executable: {oracle_path}", 0
        return True, f"skipped (missing binary at {oracle_path})", 0

    selftest = subprocess.run([oracle_path, "selftest"], capture_output=True, text=True, check=False)
    if selftest.returncode != 0:
        return False, f"selftest failed (rc={selftest.returncode}): {selftest.stdout} {selftest.stderr}", 0

    vectors = subprocess.run([oracle_path, "vectors"], capture_output=True, text=True, check=False)
    if vectors.returncode != 0:
        return False, f"vectors failed (rc={vectors.returncode}): {vectors.stdout} {vectors.stderr}", 0

    kv, parse_msg = parse_oracle_vectors(vectors.stdout)
    if kv is None:
        return False, parse_msg, 0

    expected = {
        "div255_65025": str(div255_exact(65025)),
        "div255_65534": str(div255_exact(65534)),
        "div255_naive_65025": str(div255_naive(65025)),
        "wcag_crossover": str(WCAG_BW_CROSSOVER),
        "back_commit": str(BACK_COMMIT_PROGRESS),
        "fling_vel": str(FLING_VEL_THRESHOLD),
        "cancel_vel": str(BACK_CANCEL_VEL_THRESHOLD),
        "split_divider": str(SPLIT_DIVIDER_DP),
        "split_min_pane": str(SPLIT_MIN_PANE_DP),
        "min_touch_dp": str(MIN_TOUCH_TARGET_DP),
        "min_dwell_ms": str(MIN_PROMPT_DWELL_MS),
        "z_split_divider": str(Z_SPLIT_DIVIDER),
        "z_system_hud": str(Z_SYSTEM_HUD),
        "z_hw_overlay": str(Z_HARDWARE_OVERLAY),
        "budget_120hz_us": str(BUDGET_120HZ_US),
        "spring_max_steps": str(SPRING_MAX_STEPS),
        "exc_arithmetic": str(EXC_ARITHMETIC),
        "tls_connected": str(TLS_STATE_CONNECTED),
        "lock_emergency_wiped": str(LOCK_STATE_EMERGENCY_WIPED),
        "cnsa2_ml_dsa_87_scheme_id": str(CNSA2_ML_DSA_87_SCHEME_ID),
    }

    missing = [k for k in expected if k not in kv]
    if missing:
        return False, "missing required vector keys: " + ", ".join(missing), len(expected) - len(missing)

    checked = 0
    mismatches = []
    for k, exp_v in expected.items():
        checked += 1
        if kv[k] != exp_v:
            mismatches.append(f"{k}: lean={kv[k]} py={exp_v}")

    if "blur_solid" in kv:
        checked += 1
        if kv["blur_solid"] != "42":
            mismatches.append(f"blur_solid: lean={kv['blur_solid']} py=42")
    if "blend_sample" in kv:
        checked += 1
        sample_exp = str(blend_porter_duff_straight((200, 100, 50, 128), (40, 80, 120, 255))[0])
        if kv["blend_sample"] != sample_exp:
            mismatches.append(f"blend_sample: lean={kv['blend_sample']} py={sample_exp}")

    if mismatches:
        return False, "differential mismatch: " + "; ".join(mismatches), checked
    return True, f"passed selftest + vectors ({len(vectors.stdout.splitlines())} lines, {checked} matched fields)", checked


def main(argv=None):
    parser = argparse.ArgumentParser(description="Brace OS UI Proof-to-Pixels & Full-Stack Verification Harness")
    parser.add_argument("--lean-oracle", default=DEFAULT_LEAN_ORACLE, help="Path to braceuioracle binary")
    parser.add_argument("--require-lean-oracle", action="store_true", help="Fail if braceuioracle binary is missing")
    args = parser.parse_args(argv)

    conf_failures = run_conformance_suite()
    total_mutants, survived = run_mutation_suite()
    oracle_ok, oracle_msg, _ = check_lean_oracle(args.lean_oracle, args.require_lean_oracle)

    print(f"conformance: {'PASS' if not conf_failures else 'FAIL'} ({len(conf_failures)} failure(s))")
    for f in conf_failures:
        print(f"  FAIL: {f}")
    print(f"mutants: {total_mutants - len(survived)}/{total_mutants} killed ({len(survived)} survived)")
    for s in survived:
        print(f"  SURVIVED: {s}")
    print(f"lean_oracle: {'PASS' if oracle_ok else 'FAIL'} - {oracle_msg}")

    if conf_failures or survived or not oracle_ok or total_mutants < 45:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
