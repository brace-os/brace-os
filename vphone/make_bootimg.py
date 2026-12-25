import argparse
import hashlib
import os
import struct
import sys
import tempfile

BOOT_MAGIC = b"ANDROID!"
V2_HEADER_FMT = "<8s10I16s512s8I1024sIQIIQ"
V2_HEADER_SIZE = 1660
V4_HEADER_FMT = "<8s4I4II1536sI"
V4_HEADER_SIZE = 1584
DEFAULT_PAGE_SIZE = 4096
MAX_PAGE_SIZE = 65536

assert struct.calcsize(V2_HEADER_FMT) == V2_HEADER_SIZE
assert struct.calcsize(V4_HEADER_FMT) == V4_HEADER_SIZE


def validate_page_size(page_size, min_size=DEFAULT_PAGE_SIZE, exact=None):
    if isinstance(page_size, bool) or not isinstance(page_size, int):
        raise ValueError(f"page_size must be an integer, got {type(page_size).__name__}")
    if exact is not None:
        if page_size != exact:
            raise ValueError(f"page_size must be {exact}, got {page_size}")
        return page_size
    if page_size <= 0 or (page_size & (page_size - 1)) != 0:
        raise ValueError(f"page_size must be a positive power of two, got {page_size}")
    if page_size < min_size or page_size > MAX_PAGE_SIZE:
        raise ValueError(f"page_size {page_size} out of range [{min_size}, {MAX_PAGE_SIZE}]")
    return page_size


def align_up(value, alignment):
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"value must be a non-negative integer, got {value!r}")
    if isinstance(alignment, bool) or not isinstance(alignment, int) or alignment <= 0:
        raise ValueError(f"alignment must be a positive power of two, got {alignment!r}")
    if (alignment & (alignment - 1)) != 0:
        raise ValueError(f"alignment must be a power of two, got {alignment}")
    return (value + alignment - 1) & ~(alignment - 1)


def pad_to_page(data, page_size=DEFAULT_PAGE_SIZE):
    if isinstance(page_size, bool) or not isinstance(page_size, int) or page_size <= 0:
        raise ValueError(f"page_size must be a positive power of two, got {page_size!r}")
    if (page_size & (page_size - 1)) != 0:
        raise ValueError(f"page_size must be a power of two, got {page_size}")
    rem = len(data) % page_size
    if rem == 0:
        return data
    return data + b"\x00" * (page_size - rem)


def encode_fixed(text, size):
    raw = text.encode("utf-8")
    if len(raw) >= size:
        raise ValueError(f"string exceeds {size - 1} bytes")
    return raw + b"\x00" * (size - len(raw))


def decode_fixed(raw):
    prefix = raw.split(b"\x00", 1)[0]
    try:
        return prefix.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"invalid UTF-8 in boot image header field: {exc}") from exc


def slice_checked(blob, offset, size, name):
    if offset < 0 or size < 0 or offset > len(blob) or size > len(blob) - offset:
        raise ValueError(f"truncated boot image section {name}: offset={offset} size={size} len={len(blob)}")
    return blob[offset : offset + size]


def compute_sha384_commitment(kernel, ramdisk, second=b"", recovery_dtbo=b"", dtb=b""):
    h = hashlib.sha384()
    for blob in (kernel, ramdisk, second, recovery_dtbo, dtb):
        h.update(blob)
        h.update(struct.pack("<I", len(blob)))
    return h.digest()


def compute_v2_legacy_id(kernel, ramdisk, second, recovery_dtbo, dtb):
    digest = compute_sha384_commitment(kernel, ramdisk, second, recovery_dtbo, dtb)
    return struct.unpack("<8I", digest[:32])


def compute_v2_id(kernel, ramdisk, second, recovery_dtbo, dtb):
    return compute_v2_legacy_id(kernel, ramdisk, second, recovery_dtbo, dtb)


def pack_v2(
    kernel,
    dtb=b"",
    ramdisk=b"",
    second=b"",
    recovery_dtbo=b"",
    page_size=DEFAULT_PAGE_SIZE,
    kernel_addr=0x00008000,
    ramdisk_addr=0x01000000,
    second_addr=0x00F00000,
    tags_addr=0x00000100,
    dtb_addr=0x01F00000,
    os_version=0,
    name="brace-fp6",
    cmdline="",
    extra_cmdline="",
):
    validate_page_size(page_size, min_size=V2_HEADER_SIZE)
    id_words = compute_v2_id(kernel, ramdisk, second, recovery_dtbo, dtb)
    hdr_pages = align_up(V2_HEADER_SIZE, page_size)
    k_padded = pad_to_page(kernel, page_size)
    r_padded = pad_to_page(ramdisk, page_size)
    s_padded = pad_to_page(second, page_size)
    recovery_offset = hdr_pages + len(k_padded) + len(r_padded) + len(s_padded) if recovery_dtbo else 0
    dtbo_padded = pad_to_page(recovery_dtbo, page_size)
    dtb_padded = pad_to_page(dtb, page_size)

    hdr = struct.pack(
        V2_HEADER_FMT,
        BOOT_MAGIC,
        len(kernel),
        kernel_addr,
        len(ramdisk),
        ramdisk_addr,
        len(second),
        second_addr,
        tags_addr,
        page_size,
        2,
        os_version,
        encode_fixed(name, 16),
        encode_fixed(cmdline, 512),
        *id_words,
        encode_fixed(extra_cmdline, 1024),
        len(recovery_dtbo),
        recovery_offset,
        V2_HEADER_SIZE,
        len(dtb),
        dtb_addr,
    )
    return pad_to_page(hdr, page_size) + k_padded + r_padded + s_padded + dtbo_padded + dtb_padded


def pack_v4(
    kernel,
    ramdisk=b"",
    signature=b"",
    os_version=0,
    cmdline="",
    page_size=DEFAULT_PAGE_SIZE,
):
    validate_page_size(page_size, exact=DEFAULT_PAGE_SIZE)
    hdr = struct.pack(
        V4_HEADER_FMT,
        BOOT_MAGIC,
        len(kernel),
        len(ramdisk),
        os_version,
        V4_HEADER_SIZE,
        0,
        0,
        0,
        0,
        4,
        encode_fixed(cmdline, 1536),
        len(signature),
    )
    return (
        pad_to_page(hdr, page_size)
        + pad_to_page(kernel, page_size)
        + pad_to_page(ramdisk, page_size)
        + pad_to_page(signature, page_size)
    )


def unpack_bootimg(blob):
    if len(blob) < 44 or blob[:8] != BOOT_MAGIC:
        raise ValueError("invalid ANDROID! boot image magic")
    header_version = struct.unpack_from("<I", blob, 40)[0]
    if header_version == 4:
        if len(blob) < V4_HEADER_SIZE:
            raise ValueError(f"truncated v4 header: got {len(blob)} bytes, need {V4_HEADER_SIZE}")
        fields = struct.unpack_from(V4_HEADER_FMT, blob, 0)
        magic, ksize, rsize, os_ver, hdr_size, r0, r1, r2, r3, hdr_ver, cmdline, sig_size = fields
        if hdr_size != V4_HEADER_SIZE:
            raise ValueError(f"unexpected v4 header_size {hdr_size}")
        if (r0, r1, r2, r3) != (0, 0, 0, 0):
            raise ValueError(f"non-zero v4 reserved fields: {(r0, r1, r2, r3)}")
        off = align_up(V4_HEADER_SIZE, DEFAULT_PAGE_SIZE)
        if off > len(blob):
            raise ValueError(f"truncated v4 header padding: got {len(blob)} bytes, need {off}")
        kernel = slice_checked(blob, off, ksize, "v4.kernel")
        off += align_up(ksize, DEFAULT_PAGE_SIZE)
        ramdisk = slice_checked(blob, off, rsize, "v4.ramdisk")
        off += align_up(rsize, DEFAULT_PAGE_SIZE)
        signature = slice_checked(blob, off, sig_size, "v4.signature")
        sha384_digest = compute_sha384_commitment(kernel, ramdisk)
        return {
            "header_version": hdr_ver,
            "header_size": hdr_size,
            "page_size": DEFAULT_PAGE_SIZE,
            "os_version": os_ver,
            "cmdline": decode_fixed(cmdline),
            "kernel": kernel,
            "ramdisk": ramdisk,
            "signature": signature,
            "sha384_digest": sha384_digest,
            "id_is_legacy_truncated": False,
        }
    if header_version == 2:
        if len(blob) < V2_HEADER_SIZE:
            raise ValueError(f"truncated v2 header: got {len(blob)} bytes, need {V2_HEADER_SIZE}")
        fields = struct.unpack_from(V2_HEADER_FMT, blob, 0)
        (
            magic,
            ksize,
            kaddr,
            rsize,
            raddr,
            ssize,
            saddr,
            taddr,
            page_size,
            hdr_ver,
            os_ver,
            name,
            cmdline,
            id0,
            id1,
            id2,
            id3,
            id4,
            id5,
            id6,
            id7,
            extra_cmdline,
            dtbo_size,
            dtbo_offset,
            hdr_size,
            dtb_size,
            dtb_addr,
        ) = fields
        if hdr_size != V2_HEADER_SIZE:
            raise ValueError(f"unexpected v2 header_size {hdr_size}")
        validate_page_size(page_size, min_size=V2_HEADER_SIZE)
        off = align_up(hdr_size, page_size)
        if off > len(blob):
            raise ValueError(f"truncated v2 header padding: got {len(blob)} bytes, need {off}")
        kernel = slice_checked(blob, off, ksize, "v2.kernel")
        off += align_up(ksize, page_size)
        ramdisk = slice_checked(blob, off, rsize, "v2.ramdisk")
        off += align_up(rsize, page_size)
        second = slice_checked(blob, off, ssize, "v2.second")
        off += align_up(ssize, page_size)
        expected_dtbo_offset = off if dtbo_size > 0 else 0
        if dtbo_offset != expected_dtbo_offset:
            raise ValueError(
                f"invalid v2 recovery_dtbo_offset: got {dtbo_offset}, expected {expected_dtbo_offset}"
            )
        recovery_dtbo = slice_checked(blob, off, dtbo_size, "v2.recovery_dtbo")
        off += align_up(dtbo_size, page_size)
        dtb = slice_checked(blob, off, dtb_size, "v2.dtb")
        sha384_digest = compute_sha384_commitment(kernel, ramdisk, second, recovery_dtbo, dtb)
        expected_id = struct.unpack("<8I", sha384_digest[:32])
        actual_id = (id0, id1, id2, id3, id4, id5, id6, id7)
        if actual_id != expected_id:
            raise ValueError("v2 legacy id prefix mismatch")
        return {
            "header_version": hdr_ver,
            "header_size": hdr_size,
            "page_size": page_size,
            "kernel_addr": kaddr,
            "ramdisk_addr": raddr,
            "second_addr": saddr,
            "tags_addr": taddr,
            "dtb_addr": dtb_addr,
            "os_version": os_ver,
            "name": decode_fixed(name),
            "cmdline": decode_fixed(cmdline),
            "extra_cmdline": decode_fixed(extra_cmdline),
            "kernel": kernel,
            "ramdisk": ramdisk,
            "second": second,
            "recovery_dtbo": recovery_dtbo,
            "dtb": dtb,
            "id": actual_id,
            "id_is_legacy_truncated": True,
            "sha384_digest": sha384_digest,
            "recovery_dtbo_offset": dtbo_offset,
        }
    raise ValueError(f"unsupported boot image header_version {header_version}")


def _expect_value_error(label, fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError(f"expected ValueError for {label}")


def run_negative_tests():
    kernel = b"K" * 5000
    ramdisk = b"R" * 1000
    sig = b"S" * 200
    second = b"2" * 300
    dtbo = b"D" * 400
    dtb = b"\xd0\x0d\xfe\xed" + b"T" * 128

    valid_v2 = pack_v2(kernel=kernel, ramdisk=ramdisk, second=second, recovery_dtbo=dtbo, dtb=dtb)
    valid_v4 = pack_v4(kernel=kernel, ramdisk=ramdisk, signature=sig)

    _expect_value_error("bad magic", lambda: unpack_bootimg(b"BADMAGIC" + b"\x00" * 2000))
    _expect_value_error("unsupported version", lambda: unpack_bootimg(BOOT_MAGIC + b"\x00" * 32 + struct.pack("<I", 99) + b"\x00" * 2000))
    _expect_value_error("truncated v4 header 44B", lambda: unpack_bootimg(valid_v4[:44]))
    _expect_value_error("truncated v2 header 48B", lambda: unpack_bootimg(valid_v2[:48]))
    _expect_value_error("truncated v4 payload 4096B", lambda: unpack_bootimg(valid_v4[:4096]))
    _expect_value_error("truncated v4 signature", lambda: unpack_bootimg(valid_v4[:-4096]))
    _expect_value_error("truncated v2 payload 4096B", lambda: unpack_bootimg(valid_v2[:4096]))
    _expect_value_error("truncated v2 dtb", lambda: unpack_bootimg(valid_v2[:-4096]))

    bad_rsv = bytearray(valid_v4)
    struct.pack_into("<I", bad_rsv, 24, 0xDEADBEEF)
    _expect_value_error("v4 nonzero reserved", lambda: unpack_bootimg(bytes(bad_rsv)))

    bad_dtbo_off = bytearray(valid_v2)
    struct.pack_into("<Q", bad_dtbo_off, 1636, 0xDEAD0000DEAD0000)
    _expect_value_error("v2 tampered recovery_dtbo_offset", lambda: unpack_bootimg(bytes(bad_dtbo_off)))

    bad_id = bytearray(valid_v2)
    bad_id[580] ^= 0xFF
    _expect_value_error("v2 corrupted id digest", lambda: unpack_bootimg(bytes(bad_id)))

    bad_utf8 = bytearray(valid_v4)
    bad_utf8[44] = 0xFF
    bad_utf8[45] = 0xFE
    _expect_value_error("v4 invalid utf8 cmdline", lambda: unpack_bootimg(bytes(bad_utf8)))

    _expect_value_error("pack_v2 page_size=0", lambda: pack_v2(kernel=kernel, page_size=0))
    _expect_value_error("pack_v2 page_size=3000", lambda: pack_v2(kernel=kernel, page_size=3000))
    _expect_value_error("pack_v2 page_size=1024", lambda: pack_v2(kernel=kernel, page_size=1024))
    _expect_value_error("pack_v4 page_size=0", lambda: pack_v4(kernel=kernel, page_size=0))
    _expect_value_error("pack_v4 page_size=2048", lambda: pack_v4(kernel=kernel, page_size=2048))
    _expect_value_error("align_up zero", lambda: align_up(1660, 0))
    _expect_value_error("align_up non-pow2", lambda: align_up(1660, 3000))

    bad_ps = bytearray(valid_v2)
    struct.pack_into("<I", bad_ps, 36, 0)
    _expect_value_error("unpack v2 page_size=0", lambda: unpack_bootimg(bytes(bad_ps)))


def run_selftest():
    assert struct.calcsize(V2_HEADER_FMT) == 1660
    assert struct.calcsize(V4_HEADER_FMT) == 1584
    kernel = b"BRACE_KERNEL_PAYLOAD_" * 300
    ramdisk = b"INITRD_STUB" * 10
    second = b"SECOND_STAGE_STUB" * 12
    recovery_dtbo = b"RECOVERY_DTBO_STUB" * 20
    dtb = b"\xd0\x0d\xfe\xed" + b"MILOS_DTB_PAYLOAD" * 64
    sig = b"AVB_SIG_STUB" * 8

    img_v2 = pack_v2(
        kernel=kernel,
        dtb=dtb,
        ramdisk=ramdisk,
        second=second,
        recovery_dtbo=recovery_dtbo,
        cmdline="console=ttyMSM0",
        extra_cmdline="androidboot.slot_suffix=_a",
    )
    info_v2 = unpack_bootimg(img_v2)
    assert info_v2["header_version"] == 2
    assert info_v2["header_size"] == 1660
    assert info_v2["kernel"] == kernel
    assert info_v2["ramdisk"] == ramdisk
    assert info_v2["second"] == second
    assert info_v2["recovery_dtbo"] == recovery_dtbo
    assert info_v2["dtb"] == dtb
    assert info_v2["cmdline"] == "console=ttyMSM0"
    assert info_v2["extra_cmdline"] == "androidboot.slot_suffix=_a"
    assert info_v2["recovery_dtbo_offset"] > 0
    assert info_v2["id_is_legacy_truncated"] is True
    assert len(info_v2["sha384_digest"]) == 48
    assert struct.unpack("<8I", info_v2["sha384_digest"][:32]) == info_v2["id"]

    img_v2_2k = pack_v2(kernel=kernel, dtb=dtb, ramdisk=ramdisk, page_size=2048)
    info_v2_2k = unpack_bootimg(img_v2_2k)
    assert info_v2_2k["page_size"] == 2048
    assert info_v2_2k["kernel"] == kernel
    assert info_v2_2k["dtb"] == dtb

    img_v4 = pack_v4(kernel=kernel, ramdisk=ramdisk, signature=sig, cmdline="androidboot.hardware=fp6")
    info_v4 = unpack_bootimg(img_v4)
    assert info_v4["header_version"] == 4
    assert info_v4["header_size"] == 1584
    assert info_v4["kernel"] == kernel
    assert info_v4["ramdisk"] == ramdisk
    assert info_v4["signature"] == sig
    assert info_v4["cmdline"] == "androidboot.hardware=fp6"
    assert info_v4["id_is_legacy_truncated"] is False
    assert len(info_v4["sha384_digest"]) == 48

    with tempfile.TemporaryDirectory(prefix="bootimg_st_") as td:
        p = os.path.join(td, "boot_v2.img")
        with open(p, "wb") as f:
            f.write(img_v2)
        with open(p, "rb") as f:
            reloaded = unpack_bootimg(f.read())
        assert reloaded["dtb"] == dtb
        assert reloaded["second"] == second
        assert reloaded["recovery_dtbo"] == recovery_dtbo

    run_negative_tests()
    print(f"BOOTIMG_SELFTEST_OK v2_hdr={V2_HEADER_SIZE} v4_hdr={V4_HEADER_SIZE}")
    return 0


def read_optional(path):
    if not path:
        return b""
    with open(path, "rb") as f:
        return f.read()


def main(argv=None):
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pack = sub.add_parser("pack")
    p_pack.add_argument("--version", type=int, choices=(2, 4), default=4)
    p_pack.add_argument("--kernel", required=True)
    p_pack.add_argument("--ramdisk", default="")
    p_pack.add_argument("--second", default="")
    p_pack.add_argument("--recovery-dtbo", default="")
    p_pack.add_argument("--dtb", default="")
    p_pack.add_argument("--signature", default="")
    p_pack.add_argument("--cmdline", default="")
    p_pack.add_argument("--extra-cmdline", default="")
    p_pack.add_argument("--page-size", type=int, default=DEFAULT_PAGE_SIZE)
    p_pack.add_argument("--output", required=True)

    p_insp = sub.add_parser("inspect")
    p_insp.add_argument("image")

    sub.add_parser("selftest")

    args = parser.parse_args(argv)
    if args.cmd == "selftest":
        return run_selftest()
    if args.cmd == "pack":
        kernel = read_optional(args.kernel)
        ramdisk = read_optional(args.ramdisk)
        if args.version == 2:
            second = read_optional(args.second)
            recovery_dtbo = read_optional(args.recovery_dtbo)
            dtb = read_optional(args.dtb)
            img = pack_v2(
                kernel=kernel,
                dtb=dtb,
                ramdisk=ramdisk,
                second=second,
                recovery_dtbo=recovery_dtbo,
                page_size=args.page_size,
                cmdline=args.cmdline,
                extra_cmdline=args.extra_cmdline,
            )
        else:
            sig = read_optional(args.signature)
            img = pack_v4(
                kernel=kernel,
                ramdisk=ramdisk,
                signature=sig,
                cmdline=args.cmdline,
                page_size=args.page_size,
            )
        with open(args.output, "wb") as f:
            f.write(img)
        print(
            f"PACKED v{args.version} bytes={len(img)} out={args.output}"
            + (" warning=legacy_v2_id_truncated_use_v4_for_cnsa2" if args.version == 2 else "")
        )
        return 0
    if args.cmd == "inspect":
        with open(args.image, "rb") as f:
            info = unpack_bootimg(f.read())
        print(
            f"INSPECT v{info['header_version']} hdr_size={info['header_size']} "
            f"kernel={len(info['kernel'])} ramdisk={len(info['ramdisk'])} "
            f"dtb={len(info.get('dtb', b''))} sig={len(info.get('signature', b''))} "
            f"sha384={info['sha384_digest'].hex()} "
            f"legacy_id_truncated={info['id_is_legacy_truncated']}"
        )
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
