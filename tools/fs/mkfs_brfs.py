import argparse
import os
from pathlib import Path
import stat
import struct
import sys
import tarfile

BRFS_MAGIC = 0x42524653
BRFS_VERSION = 1
BRFS_DIR_MAGIC = 0x42524449
BRFS_BLOCK_BYTES = 4096
BRFS_MAX_INODES = 2048
BRFS_MAX_DIR_ENTRIES = 128
BRFS_MAX_NAME_LEN = 64
BRFS_MAX_EXTENTS = 12
BRFS_INODE_BYTES = 256
BRFS_INODES_PER_BLOCK = 16
BRFS_INODE_TABLE_BLOCKS = 128
BRFS_INODE_A_BLK0 = 2
BRFS_INODE_B_BLK0 = 130
BRFS_DIR_BLOCKS = 4
BRFS_DIR_BYTES = 16384
BRFS_DIR_BLK_CRC_OFF = 16380
BRFS_DIR_HDR_BYTES = 64
BRFS_DIR_ENTRY_BYTES = 96
BRFS_DATA_START_BLOCK = 258
BRFS_ROOT_INODE = 1

INODE_KIND_FILE = 1
INODE_KIND_DIR = 2
INODE_KIND_SYMLINK = 3
MAX_SYMLINK_DEPTH = 8
MAX_SYMLINK_TARGET_BYTES = 256
INODE_FLAG_READONLY = 1
INODE_FLAG_EXEC = 2

CRC32C_POLY = 0x82F63B78
CRC32C_COMMIT_TAG = 0xA5
FNV1A_OFFSET_BASIS = 0xCBF29CE484222325
FNV1A_PRIME = 0x00000100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF
MASK32 = 0xFFFFFFFF

SB_EXT_CRC_OFF = 80
SB_TRAILER_OFF = 4088
SB_BLOCK_CRC_OFF = 4092


def _build_crc32c_table():
    table = []
    for byte_val in range(256):
        crc = byte_val
        for _ in range(8):
            if crc & 1:
                crc = (crc >> 1) ^ CRC32C_POLY
            else:
                crc >>= 1
        table.append(crc & MASK32)
    return tuple(table)


CRC32C_TABLE = _build_crc32c_table()


def crc32c(data):
    crc = MASK32
    for b in data:
        crc = CRC32C_TABLE[(crc ^ b) & 0xFF] ^ (crc >> 8)
    return crc ^ MASK32


def fnv1a_64(data):
    h = FNV1A_OFFSET_BASIS
    for b in data:
        h ^= b
        h = (h * FNV1A_PRIME) & MASK64
    return h


def superblock_checksum(magic, commit_seq, root_inode):
    return crc32c(struct.pack("<IQQ", magic, commit_seq, root_inode))


def superblock_commit_trailer(magic, commit_seq, root_inode, checksum):
    return crc32c(struct.pack("<IQQIB", magic, commit_seq, root_inode, checksum, CRC32C_COMMIT_TAG))


def normalize_ro_prefixes(raw):
    prefixes = []
    for part in raw.split(","):
        stripped = part.strip()
        if not stripped:
            continue
        cleaned = "/" + stripped.strip("/")
        prefixes.append(cleaned)
    return tuple(sorted(set(prefixes)))


def path_is_readonly(rel_posix, ro_prefixes):
    if rel_posix == "":
        return "/" in ro_prefixes
    full = "/" + rel_posix
    for pref in ro_prefixes:
        if pref == "/":
            return True
        if full == pref or full.startswith(pref + "/"):
            return True
    return False


def validate_rel_parts(rel_posix):
    if not rel_posix:
        return ()
    parts = rel_posix.split("/")
    for part in parts:
        if not part or part in (".", ".."):
            raise ValueError(f"invalid path component in '{rel_posix}'")
        if "\x00" in part or "\\" in part:
            raise ValueError(f"forbidden character in '{rel_posix}'")
        if len(part.encode("utf-8")) > BRFS_MAX_NAME_LEN:
            raise ValueError(f"component exceeds {BRFS_MAX_NAME_LEN} bytes: '{part}'")
    return tuple(parts)


def validate_symlink_target(parent_parts, target_str):
    if not target_str:
        raise ValueError("empty symlink target")
    if "\x00" in target_str or "\\" in target_str:
        raise ValueError(f"forbidden character in symlink target '{target_str}'")
    if target_str.startswith("/"):
        raise ValueError(f"absolute symlink target escapes root: '{target_str}'")
    target_bytes = target_str.encode("utf-8")
    if len(target_bytes) > MAX_SYMLINK_TARGET_BYTES:
        raise ValueError(f"symlink target exceeds {MAX_SYMLINK_TARGET_BYTES} bytes: '{target_str}'")
    depth = len(parent_parts)
    for comp in target_str.split("/"):
        if not comp or comp == ".":
            continue
        if comp == "..":
            if depth == 0:
                raise ValueError(f"symlink target escapes root: '{target_str}'")
            depth -= 1
        else:
            depth += 1
    return target_bytes


def collect_from_directory(input_dir, dereference_external=False):
    root = Path(input_dir).resolve()
    if not root.is_dir():
        raise ValueError(f"input directory does not exist: {input_dir}")
    entries = {}
    for cur, dirs, files in os.walk(root, followlinks=False):
        dirs.sort()
        files.sort()
        cur_path = Path(cur)
        for name in dirs:
            p = cur_path / name
            rel = p.relative_to(root).as_posix()
            parts = validate_rel_parts(rel)
            if p.is_symlink():
                target_str = os.readlink(p)
                try:
                    tbytes = validate_symlink_target(parts[:-1], target_str)
                    entries[parts] = (INODE_KIND_SYMLINK, 0o777, tbytes)
                except ValueError:
                    if not dereference_external:
                        raise
                    resolved = p.resolve(strict=True)
                    st = os.stat(resolved)
                    if not stat.S_ISREG(st.st_mode):
                        raise ValueError(f"unsupported external symlink target in BRFS image: {p} -> {resolved}")
                    entries[parts] = (INODE_KIND_FILE, stat.S_IMODE(st.st_mode), resolved.read_bytes())
                continue
            st = os.lstat(p)
            entries[parts] = (INODE_KIND_DIR, stat.S_IMODE(st.st_mode), b"")
        for name in files:
            p = cur_path / name
            rel = p.relative_to(root).as_posix()
            parts = validate_rel_parts(rel)
            if p.is_symlink():
                target_str = os.readlink(p)
                try:
                    tbytes = validate_symlink_target(parts[:-1], target_str)
                    entries[parts] = (INODE_KIND_SYMLINK, 0o777, tbytes)
                except ValueError:
                    if not dereference_external:
                        raise
                    resolved = p.resolve(strict=True)
                    st = os.stat(resolved)
                    if not stat.S_ISREG(st.st_mode):
                        raise ValueError(f"unsupported external symlink target in BRFS image: {p} -> {resolved}")
                    entries[parts] = (INODE_KIND_FILE, stat.S_IMODE(st.st_mode), resolved.read_bytes())
                continue
            st = os.lstat(p)
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f"unsupported non-regular file in BRFS image: {p}")
            entries[parts] = (INODE_KIND_FILE, stat.S_IMODE(st.st_mode), p.read_bytes())
    return entries


def collect_from_tar(tar_path):
    entries = {}
    with tarfile.open(tar_path, "r:*") as tf:
        members = sorted(tf.getmembers(), key=lambda m: m.name)
        for m in members:
            if m.islnk():
                raise ValueError(f"hardlinks are not permitted in BRFS tar input: {m.name}")
            if not (m.isdir() or m.isfile() or m.issym()):
                raise ValueError(f"unsupported tar member type: {m.name}")
            if m.name.startswith("/") or "\x00" in m.name or "\\" in m.name:
                raise ValueError(f"invalid tar member path: {m.name}")
            raw_parts = m.name.split("/")
            if ".." in raw_parts:
                raise ValueError(f"path traversal not permitted in BRFS tar input: {m.name}")
            raw_name = m.name
            while raw_name.startswith("./"):
                raw_name = raw_name[2:]
            raw_name = raw_name.rstrip("/")
            if not raw_name or raw_name == ".":
                if not m.isdir():
                    raise ValueError(f"invalid root member in BRFS tar input: {m.name}")
                continue
            parts = validate_rel_parts(raw_name)
            if parts in entries:
                raise ValueError(f"duplicate normalized path in BRFS tar input: {m.name}")
            if m.isdir():
                entries[parts] = (INODE_KIND_DIR, m.mode & 0o777, b"")
            elif m.issym():
                tbytes = validate_symlink_target(parts[:-1], m.linkname)
                entries[parts] = (INODE_KIND_SYMLINK, 0o777, tbytes)
            else:
                fh = tf.extractfile(m)
                if fh is None:
                    raise ValueError(f"cannot read tar member: {m.name}")
                entries[parts] = (INODE_KIND_FILE, m.mode & 0o777, fh.read())
    return entries


def ensure_parent_dirs(entries):
    out = dict(entries)
    for parts in list(entries.keys()):
        for depth in range(1, len(parts)):
            parent = parts[:depth]
            if parent not in out:
                out[parent] = (INODE_KIND_DIR, 0o755, b"")
    return out


def pack_brfs_bytes(entries, total_blocks=None, size_mb=None, ro_prefixes=("/usr", "/lib"), commit_seq=1):
    if commit_seq <= 0 or commit_seq >= MASK64:
        raise ValueError("commit_seq must be in 1 .. 2^64-2")
    entries = ensure_parent_dirs(entries)
    sorted_paths = sorted(entries.keys(), key=lambda p: (len(p), p))

    if 1 + len(sorted_paths) > BRFS_MAX_INODES:
        raise ValueError(f"inode count {1 + len(sorted_paths)} exceeds MAX_INODES={BRFS_MAX_INODES}")

    inodes = [None] * BRFS_MAX_INODES
    dir_children = {BRFS_ROOT_INODE: []}
    path_to_ino = {(): BRFS_ROOT_INODE}

    root_flags = INODE_FLAG_READONLY if path_is_readonly("", ro_prefixes) else 0
    inodes[0] = {
        "valid": True,
        "kind": INODE_KIND_DIR,
        "flags": root_flags,
        "inode_id": BRFS_ROOT_INODE,
        "size_bytes": 0,
        "dir_gen": 1,
        "parent_inode": BRFS_ROOT_INODE,
        "mode": 0o755,
        "extents": [],
    }

    next_ino_id = 2
    for parts in sorted_paths:
        kind, mode, data = entries[parts]
        parent_parts = parts[:-1]
        if parent_parts not in path_to_ino:
            raise ValueError(f"missing parent directory for {parts}")
        parent_id = path_to_ino[parent_parts]
        if inodes[parent_id - 1]["kind"] != INODE_KIND_DIR:
            raise ValueError(f"parent is not a directory: {parent_parts}")

        rel_posix = "/".join(parts)
        flags = 0
        if path_is_readonly(rel_posix, ro_prefixes):
            flags |= INODE_FLAG_READONLY
        if kind == INODE_KIND_FILE and ((mode & 0o111) != 0 or data.startswith(b"\x7fELF")):
            flags |= INODE_FLAG_EXEC

        ino_id = next_ino_id
        next_ino_id += 1
        path_to_ino[parts] = ino_id
        dir_children[parent_id].append((parts[-1], ino_id))
        if len(dir_children[parent_id]) > BRFS_MAX_DIR_ENTRIES:
            raise ValueError(f"directory '{'/'.join(parent_parts)}' exceeds {BRFS_MAX_DIR_ENTRIES} entries")

        inodes[ino_id - 1] = {
            "valid": True,
            "kind": kind,
            "flags": flags,
            "inode_id": ino_id,
            "size_bytes": len(data) if kind in (INODE_KIND_FILE, INODE_KIND_SYMLINK) else 0,
            "dir_gen": 1,
            "parent_inode": parent_id,
            "mode": mode & 0o777,
            "extents": [],
            "data": data,
        }
        if kind == INODE_KIND_DIR:
            dir_children[ino_id] = []

    cursor = BRFS_DATA_START_BLOCK
    data_blocks = {}

    for idx in range(BRFS_MAX_INODES):
        ino = inodes[idx]
        if ino is None:
            continue
        if ino["kind"] == INODE_KIND_DIR:
            blk = bytearray(BRFS_DIR_BYTES)
            children = sorted(dir_children[ino["inode_id"]], key=lambda item: item[0].encode("utf-8"))
            for slot_idx, (name_str, child_id) in enumerate(children):
                name_bytes = name_str.encode("utf-8")
                base = BRFS_DIR_HDR_BYTES + slot_idx * BRFS_DIR_ENTRY_BYTES
                blk[base] = 1
                blk[base + 1] = len(name_bytes)
                struct.pack_into("<QQ", blk, base + 8, fnv1a_64(name_bytes), child_id)
                blk[base + 24:base + 24 + len(name_bytes)] = name_bytes
            entries_end = BRFS_DIR_HDR_BYTES + BRFS_MAX_DIR_ENTRIES * BRFS_DIR_ENTRY_BYTES
            entries_crc = crc32c(blk[BRFS_DIR_HDR_BYTES:entries_end])
            struct.pack_into("<IIQI", blk, 0, BRFS_DIR_MAGIC, len(children), ino["inode_id"], entries_crc)
            struct.pack_into("<Q", blk, 24, ino["dir_gen"])
            blk_crc = crc32c(blk[0:BRFS_DIR_BLK_CRC_OFF])
            struct.pack_into("<I", blk, BRFS_DIR_BLK_CRC_OFF, blk_crc)
            start_dir_blk = cursor
            for p_blk in range(BRFS_DIR_BLOCKS):
                data_blocks[cursor] = bytes(blk[p_blk * BRFS_BLOCK_BYTES:(p_blk + 1) * BRFS_BLOCK_BYTES])
                cursor += 1
            ino["extents"] = [(start_dir_blk, BRFS_DIR_BLOCKS)]
        elif ino["kind"] == INODE_KIND_SYMLINK:
            payload = ino["data"]
            if len(payload) == 0 or len(payload) > MAX_SYMLINK_TARGET_BYTES:
                raise ValueError("invalid symlink target length")
            if b"\x00" in payload or b"\\" in payload:
                raise ValueError("invalid character in symlink target")
            start_blk = cursor
            chunk = payload + b"\x00" * (BRFS_BLOCK_BYTES - len(payload))
            data_blocks[cursor] = chunk
            cursor += 1
            ino["extents"] = [(start_blk, 1)]
        elif ino["kind"] == INODE_KIND_FILE:
            payload = ino["data"]
            if len(payload) > 0:
                n_blks = (len(payload) + BRFS_BLOCK_BYTES - 1) // BRFS_BLOCK_BYTES
                start_blk = cursor
                for b_off in range(n_blks):
                    chunk = payload[b_off * BRFS_BLOCK_BYTES:(b_off + 1) * BRFS_BLOCK_BYTES]
                    if len(chunk) < BRFS_BLOCK_BYTES:
                        chunk = chunk + b"\x00" * (BRFS_BLOCK_BYTES - len(chunk))
                    data_blocks[cursor] = chunk
                    cursor += 1
                ino["extents"] = [(start_blk, n_blks)]

    next_free_block = cursor
    if size_mb is not None:
        if size_mb <= 0:
            raise ValueError("--size-mb must be positive")
        req_blocks = (size_mb * 1024 * 1024) // BRFS_BLOCK_BYTES
        if total_blocks is not None and total_blocks != req_blocks:
            raise ValueError("specify either --size-mb or --blocks, not conflicting values")
        total_blocks = req_blocks
    if total_blocks is None:
        total_blocks = max(512, next_free_block + 32)
    if total_blocks < BRFS_DATA_START_BLOCK or total_blocks < next_free_block:
        raise ValueError(f"image needs at least {max(BRFS_DATA_START_BLOCK, next_free_block)} blocks, got {total_blocks}")

    ino_table = bytearray(BRFS_INODE_TABLE_BLOCKS * BRFS_BLOCK_BYTES)
    for idx in range(BRFS_MAX_INODES):
        ino = inodes[idx]
        if ino is None:
            continue
        base = idx * BRFS_INODE_BYTES
        exts = ino["extents"]
        if len(exts) > BRFS_MAX_EXTENTS:
            raise ValueError("inode extent overflow")
        struct.pack_into(
            "<BBHBBHQQQQII",
            ino_table,
            base,
            1,
            ino["kind"],
            ino["flags"],
            len(exts),
            0,
            0,
            ino["inode_id"],
            ino["size_bytes"],
            ino["dir_gen"],
            ino["parent_inode"],
            ino["mode"],
            0,
        )
        for e_idx, (sb_blk, b_cnt) in enumerate(exts):
            struct.pack_into("<QQ", ino_table, base + 48 + e_idx * 16, sb_blk, b_cnt)

    ino_crc = crc32c(ino_table)

    sb_csum = superblock_checksum(BRFS_MAGIC, commit_seq, BRFS_ROOT_INODE)
    sb_trailer = superblock_commit_trailer(BRFS_MAGIC, commit_seq, BRFS_ROOT_INODE, sb_csum)
    sb_blk = bytearray(BRFS_BLOCK_BYTES)
    struct.pack_into(
        "<IIQQIIQQQQQII",
        sb_blk,
        0,
        BRFS_MAGIC,
        BRFS_VERSION,
        commit_seq,
        BRFS_ROOT_INODE,
        sb_csum,
        1,
        total_blocks,
        BRFS_INODE_A_BLK0,
        BRFS_INODE_TABLE_BLOCKS,
        BRFS_DATA_START_BLOCK,
        next_free_block,
        ino_crc,
        0,
    )
    ext_crc = crc32c(sb_blk[0:SB_EXT_CRC_OFF])
    struct.pack_into("<I", sb_blk, SB_EXT_CRC_OFF, ext_crc)
    struct.pack_into("<I", sb_blk, SB_TRAILER_OFF, sb_trailer)
    sb_blk_crc = crc32c(sb_blk[0:SB_BLOCK_CRC_OFF])
    struct.pack_into("<I", sb_blk, SB_BLOCK_CRC_OFF, sb_blk_crc)

    image = bytearray(total_blocks * BRFS_BLOCK_BYTES)
    image[0:BRFS_BLOCK_BYTES] = sb_blk
    ino_start_off = BRFS_INODE_A_BLK0 * BRFS_BLOCK_BYTES
    ino_end_off = (BRFS_INODE_A_BLK0 + BRFS_INODE_TABLE_BLOCKS) * BRFS_BLOCK_BYTES
    image[ino_start_off:ino_end_off] = ino_table
    for blk_idx, blk_bytes in data_blocks.items():
        off = blk_idx * BRFS_BLOCK_BYTES
        image[off:off + BRFS_BLOCK_BYTES] = blk_bytes
    return bytes(image)


def build_image(input_path, output_path, total_blocks=None, size_mb=None, ro_prefixes=("/usr", "/lib"), commit_seq=1, dereference_external=False):
    src = Path(input_path)
    if src.is_dir():
        entries = collect_from_directory(src, dereference_external=dereference_external)
    elif src.is_file():
        entries = collect_from_tar(src)
    else:
        raise ValueError(f"input path does not exist: {input_path}")
    img = pack_brfs_bytes(
        entries,
        total_blocks=total_blocks,
        size_mb=size_mb,
        ro_prefixes=ro_prefixes,
        commit_seq=commit_seq,
    )
    out = Path(output_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(img)
    return len(img) // BRFS_BLOCK_BYTES


def main(argv=None):
    parser = argparse.ArgumentParser(description="Create a deterministic 4 KiB-block BRFS image")
    parser.add_argument("--input", required=True, help="Source directory or .tar archive")
    parser.add_argument("--output", required=True, help="Output raw BRFS image file")
    parser.add_argument("--size-mb", type=int, default=None, help="Total image size in MiB")
    parser.add_argument("--blocks", type=int, default=None, help="Total 4 KiB blocks in image")
    parser.add_argument("--readonly-prefixes", default="/usr,/lib", help="Comma-separated read-only path prefixes")
    parser.add_argument("--commit-seq", type=int, default=1, help="Initial superblock commit sequence")
    parser.add_argument("--dereference-external", action="store_true", default=False, help="Materialize external or absolute symlinks as regular files")
    args = parser.parse_args(argv)

    ro_prefixes = normalize_ro_prefixes(args.readonly_prefixes)
    n_blocks = build_image(
        args.input,
        args.output,
        total_blocks=args.blocks,
        size_mb=args.size_mb,
        ro_prefixes=ro_prefixes,
        commit_seq=args.commit_seq,
        dereference_external=args.dereference_external,
    )
    print(f"mkfs_brfs: wrote {args.output} ({n_blocks} blocks, {n_blocks * BRFS_BLOCK_BYTES} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
