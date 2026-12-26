import hashlib
import io
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MANIFEST_PATH = ROOT / "stave-toolchain.toml"
COW_STV = ROOT / "fs" / "cow_flash" / "src" / "lib.stv"
VFS_STV = ROOT / "fs" / "cap_vfs" / "src" / "lib.stv"
MKFS_PY = ROOT / "tools" / "fs" / "mkfs_brfs.py"

sys.path.insert(0, str(ROOT / "tools" / "fs"))
import mkfs_brfs


def load_toolchain():
    with open(MANIFEST_PATH, "rb") as fh:
        data = tomllib.load(fh)
    return data["toolchain"], data["archives"]


def select_archive_key(host_os, lima_vm):
    if host_os == "Linux":
        machine = platform.machine().lower()
    elif host_os == "Darwin":
        res = subprocess.run(
            ["limactl", "shell", lima_vm, "--", "uname", "-m"],
            capture_output=True,
            text=True,
            check=True,
        )
        machine = res.stdout.strip().lower()
    else:
        raise RuntimeError(f"unsupported host OS: {host_os}")
    if machine in ("x86_64", "amd64"):
        return "x86_64_linux"
    if machine in ("aarch64", "arm64"):
        return "aarch64_linux"
    raise RuntimeError(f"unsupported architecture: {machine}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def locate_archive(host_os, lima_vm):
    toolchain, archives = load_toolchain()
    key = select_archive_key(host_os, lima_vm)
    archive = archives[key]
    cache_root = Path.home() / ".cache" / "brace-os" / "stave"
    archive_path = cache_root / toolchain["tag"] / archive["asset"]
    if not archive_path.is_file():
        raise RuntimeError(f"missing pinned Stave archive: {archive_path}")
    actual_sha = sha256_file(archive_path)
    expected_sha = archive["sha256"].lower()
    if actual_sha != expected_sha:
        raise RuntimeError(f"archive sha256 mismatch: {actual_sha} != {expected_sha}")
    return str(archive_path), archive["target"]


def check_hygiene():
    r = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "lint_stave.py"), "fs/cow_flash", "fs/cap_vfs"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"lint_stave failed:\n{r.stdout}\n{r.stderr}"
    r2 = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "ci" / "check_repo_hygiene.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert r2.returncode == 0, f"check_repo_hygiene failed:\n{r2.stdout}\n{r2.stderr}"


def render_oracle_toml():
    return "\n".join([
        'name = "brfs_oracle"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'cow_flash = { path = "../fs/cow_flash" }',
        'cap_vfs = { path = "../fs/cap_vfs" }',
        "",
    ])


def render_oracle_stv():
    return "\n".join([
        "import cow_flash;",
        "import cap_vfs;",
        "import std.io;",
        "import std.vec;",
        "",
        "fn eq_bytes(a: &[u8], b: &[u8]) -> bool {",
        "    if a.len() != b.len() {",
        "        return false;",
        "    }",
        "    let mut i: usize = 0usize;",
        "    while i < a.len() {",
        "        if a[i] != b[i] {",
        "            return false;",
        "        }",
        "        i = i +% 1usize;",
        "    }",
        "    return true;",
        "}",
        "",
        "fn write_le32(buf: &mut [u8], off: usize, val: u32) {",
        "    buf[off] = (val & 0xFFu32) as% u8;",
        "    buf[off +% 1usize] = ((val >>% 8u32) & 0xFFu32) as% u8;",
        "    buf[off +% 2usize] = ((val >>% 16u32) & 0xFFu32) as% u8;",
        "    buf[off +% 3usize] = ((val >>% 24u32) & 0xFFu32) as% u8;",
        "}",
        "",
        "fn check_roundtrip_and_caps(img: &mut [u8], vol: &mut cow_flash.BrfsVolume, remount_vol: &mut cow_flash.BrfsVolume) -> i32 {",
        "    if cow_flash.BRFS_MAX_INODES != 2048usize || cow_flash.BRFS_MAX_EXTENTS != 12usize || cow_flash.MAX_DIR_ENTRIES != 128usize || cow_flash.BRFS_INODE_TABLE_BLOCKS != 128u64 || cow_flash.BRFS_DATA_START_BLOCK != 258u64 {",
        "        return 9i32;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "    match cow_flash.brfs_mount_image(img, vol) {",
        "        Result.Ok(()) => {}",
        "        Result.Err(_) => { return 10i32; }",
        "    }",
        "    if vol.active_slot != 0u8 || vol.disk_sb.sb.commit_seq != 1u64 {",
        "        return 11i32;",
        "    }",
        "    let Option.Some(s_range) = cow_flash.extent_to_sector_range(cow_flash.Extent.{ start_block: 258u64, block_count: 2u64 }, vol.disk_sb.total_blocks) else {",
        "        return 12i32;",
        "    };",
        "    if s_range.start_sector != 2064u64 || s_range.sector_count != 16u64 {",
        "        return 13i32;",
        "    }",
        "    let bad_ext = cow_flash.Extent.{ start_block: vol.disk_sb.total_blocks - 1u64, block_count: 2u64 };",
        "    match cow_flash.extent_to_sector_range(bad_ext, vol.disk_sb.total_blocks) {",
        "        Option.Some(_) => { return 14i32; }",
        "        Option.None => {}",
        "    }",
        "    let ovf_total: u64 = 0x0010_0000_0000_0000u64;",
        "    match cow_flash.block_to_sector(4u64, ovf_total) {",
        "        Option.Some(_) => { return 15i32; }",
        "        Option.None => {}",
        "    }",
        "",
        "    let Result.Ok(root_ro_cap) = cap_vfs.vfs_root_cap(vol, cap_vfs.RIGHTS_RO_BUNDLE, 8usize) else {",
        "        return 16i32;",
        "    };",
        "    let Result.Ok(root_rw_cap) = cap_vfs.vfs_root_cap(vol, cap_vfs.RIGHTS_RW_DATA, 8usize) else {",
        "        return 17i32;",
        "    };",
        "    let Result.Ok(usr_cap) = cap_vfs.vfs_derive_subdir_cap(vol, img, root_ro_cap, b\"usr\", cap_vfs.RIGHTS_RO_BUNDLE, 4usize) else {",
        "        return 18i32;",
        "    };",
        "    let Result.Ok(data_cap) = cap_vfs.vfs_derive_subdir_cap(vol, img, root_rw_cap, b\"data\", cap_vfs.RIGHTS_RW_DATA, 4usize) else {",
        "        return 19i32;",
        "    };",
        "",
        "    let Result.Ok(hello_open) = cap_vfs.vfs_openat(vol, img, usr_cap, b\"bin/hello\", cap_vfs.O_RDONLY, 0u32) else {",
        "        return 20i32;",
        "    };",
        "    if hello_open.is_dir || hello_open.size_bytes != 5000u64 || (hello_open.file_cap.rights & cap_vfs.RIGHT_EXEC) == 0u32 {",
        "        return 21i32;",
        "    }",
        "    let Result.Ok(usr_data_open) = cap_vfs.vfs_openat(vol, img, usr_cap, b\"share/data.txt\", cap_vfs.O_RDONLY, 0u32) else {",
        "        return 21i32;",
        "    };",
        "    if (usr_data_open.file_cap.rights & cap_vfs.RIGHT_EXEC) != 0u32 {",
        "        return 21i32;",
        "    }",
        "    let Result.Ok(opath_open) = cap_vfs.vfs_openat(vol, img, usr_cap, b\"bin/hello\", cap_vfs.O_PATH, 0u32) else {",
        "        return 21i32;",
        "    };",
        "    if opath_open.file_cap.rights != 0u32 {",
        "        return 21i32;",
        "    }",
        "    let mut opath_buf: [u8; 8] = [0u8; 8];",
        "    match cap_vfs.vfs_pread_file(vol, img, opath_open.file_cap, 0u64, &mut opath_buf) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 21i32; }",
        "    }",
        "    let zero_dcap = cap_vfs.DirCap.{ dir_inode_id: usr_cap.dir_inode_id, rights: 0u32, max_depth: 4usize, dir_gen: usr_cap.dir_gen };",
        "    match cap_vfs.vfs_statat(vol, img, zero_dcap, b\"bin/hello\") {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 21i32; }",
        "    }",
        "    let Result.Ok(hello_ino) = cow_flash.brfs_get_inode(vol, hello_open.inode_id) else {",
        "        return 22i32;",
        "    };",
        "    let Option.Some(off_map) = cow_flash.file_offset_to_block_and_sector(&hello_ino, 4100u64, vol.disk_sb.total_blocks) else {",
        "        return 23i32;",
        "    };",
        "    if off_map.in_block_offset != 4u64 || off_map.phys_sector != off_map.phys_block * 8u64 {",
        "        return 24i32;",
        "    }",
        "    let mut read_buf: [u8; 5000] = [0u8; 5000];",
        "    let Result.Ok(nread) = cap_vfs.vfs_pread_file(vol, img, hello_open.file_cap, 0u64, &mut read_buf) else {",
        "        return 25i32;",
        "    };",
        "    if nread != 5000usize || read_buf[0] != 0x7Fu8 || read_buf[1] != 69u8 || read_buf[4096] != 0xAAu8 || read_buf[4999] != 0x55u8 {",
        "        return 26i32;",
        "    }",
        "",
        "    let Result.Ok(ro_data_cap) = cap_vfs.attenuate_dir_cap(data_cap, cap_vfs.RIGHT_READ, 4usize) else {",
        "        return 26i32;",
        "    };",
        "    match cap_vfs.vfs_openat(vol, img, ro_data_cap, b\"config.txt\", cap_vfs.O_WRONLY, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 26i32; }",
        "    }",
        "",
        "    match cap_vfs.vfs_openat(vol, img, usr_cap, b\"bin/evil\", cap_vfs.O_CREAT | cap_vfs.O_WRONLY, 420u32) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 27i32; }",
        "    }",
        "    match cap_vfs.vfs_mkdirat(vol, img, usr_cap, b\"newdir\", 493u32) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 28i32; }",
        "    }",
        "    match cap_vfs.vfs_unlinkat(vol, img, usr_cap, b\"bin/hello\", 0u32) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 29i32; }",
        "    }",
        "    match cap_vfs.vfs_renameat(vol, img, usr_cap, b\"bin/hello\", data_cap, b\"stolen\") {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 30i32; }",
        "    }",
        "    match cap_vfs.vfs_openat(vol, img, root_rw_cap, b\"usr/bin/hello\", cap_vfs.O_RDWR, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.ReadOnlyFilesystem) => {}",
        "        _ => { return 31i32; }",
        "    }",
        "    match cap_vfs.vfs_unlinkat(vol, img, root_rw_cap, b\"usr/bin/hello\", 0u32) {",
        "        Result.Err(cap_vfs.VfsError.ReadOnlyFilesystem) => {}",
        "        _ => { return 32i32; }",
        "    }",
        "    match cap_vfs.vfs_openat(vol, img, root_rw_cap, b\"usr/bin/forged\", cap_vfs.O_CREAT | cap_vfs.O_WRONLY, 420u32) {",
        "        Result.Err(cap_vfs.VfsError.ReadOnlyFilesystem) => {}",
        "        _ => { return 33i32; }",
        "    }",
        "    match cap_vfs.vfs_pwrite_file(vol, img, hello_open.file_cap, 0u64, b\"X\", false) {",
        "        Result.Err(cap_vfs.VfsError.ReadOnlyFilesystem) => {}",
        "        _ => { return 34i32; }",
        "    }",
        "    match cow_flash.brfs_image_pwrite(vol, img, hello_open.inode_id, 0u64, b\"X\") {",
        "        Result.Err(cow_flash.BrfsError.ReadOnlyInode) => {}",
        "        _ => { return 34i32; }",
        "    }",
        "    match cap_vfs.vfs_root_cap(vol, cap_vfs.RIGHT_WRITE | cap_vfs.RIGHT_EXEC, 8usize) {",
        "        Result.Err(cap_vfs.VfsError.WxViolation) => {}",
        "        _ => { return 35i32; }",
        "    }",
        "    match cap_vfs.attenuate_dir_cap(root_rw_cap, cap_vfs.RIGHT_WRITE | cap_vfs.RIGHT_EXEC, 4usize) {",
        "        Result.Err(cap_vfs.VfsError.WxViolation) => {}",
        "        _ => { return 35i32; }",
        "    }",
        "    match cap_vfs.attenuate_dir_cap(usr_cap, cap_vfs.RIGHT_READ | cap_vfs.RIGHT_WRITE, 4usize) {",
        "        Result.Err(cap_vfs.VfsError.RightsEscalation) => {}",
        "        _ => { return 36i32; }",
        "    }",
        "    match cap_vfs.vfs_statat(vol, img, usr_cap, b\"../../data/config.txt\") {",
        "        Result.Err(cap_vfs.VfsError.PathEscape) => {}",
        "        _ => { return 37i32; }",
        "    }",
        "    match cap_vfs.vfs_statat(vol, img, usr_cap, b\"/data/config.txt\") {",
        "        Result.Err(cap_vfs.VfsError.AbsolutePath) => {}",
        "        _ => { return 38i32; }",
        "    }",
        "    match cap_vfs.vfs_statat(vol, img, usr_cap, b\"bin\\\\hello\") {",
        "        Result.Err(cap_vfs.VfsError.InvalidChar) => {}",
        "        _ => { return 39i32; }",
        "    }",
        "    let nul_path: [u8; 4] = [97u8, 0u8, 98u8, 99u8];",
        "    match cap_vfs.vfs_statat(vol, img, usr_cap, &nul_path) {",
        "        Result.Err(cap_vfs.VfsError.NullByte) => {}",
        "        _ => { return 40i32; }",
        "    }",
        "",
        "    let mut dents: [cap_vfs.VfsDirent; 16] = [cap_vfs.empty_vfs_dirent(); 16];",
        "    let Result.Ok(dcnt) = cap_vfs.vfs_getdents(vol, img, data_cap, &mut dents) else {",
        "        return 41i32;",
        "    };",
        "    if dcnt != 2usize {",
        "        return 42i32;",
        "    }",
        "    let Result.Ok(st) = cap_vfs.vfs_statat(vol, img, data_cap, b\"config.txt\") else {",
        "        return 43i32;",
        "    };",
        "    let mut st_buf: [u8; 128] = [0u8; 128];",
        "    if !cap_vfs.vfs_fill_linux_stat_buf(st, &mut st_buf) {",
        "        return 44i32;",
        "    }",
        "",
        "    let Result.Ok(created) = cap_vfs.vfs_openat(vol, img, data_cap, b\"app.log\", cap_vfs.O_CREAT | cap_vfs.O_RDWR | cap_vfs.O_APPEND, 420u32) else {",
        "        return 45i32;",
        "    };",
        "    if vol.active_slot != 1u8 || vol.disk_sb.sb.commit_seq != 2u64 {",
        "        return 46i32;",
        "    }",
        "    let Result.Ok(nw1) = cap_vfs.vfs_pwrite_file(vol, img, created.file_cap, 0u64, b\"hello\", true) else {",
        "        return 47i32;",
        "    };",
        "    let Result.Ok(ino_after_w1) = cow_flash.brfs_get_inode(vol, created.inode_id) else {",
        "        return 47i32;",
        "    };",
        "    let w1_blk: u64 = ino_after_w1.extents[0].start_block;",
        "    let Result.Ok(nw2) = cap_vfs.vfs_pwrite_file(vol, img, created.file_cap, 0u64, b\"-brfs\", true) else {",
        "        return 48i32;",
        "    };",
        "    let Result.Ok(ino_after_w2) = cow_flash.brfs_get_inode(vol, created.inode_id) else {",
        "        return 48i32;",
        "    };",
        "    if ino_after_w2.extents[0].start_block == w1_blk {",
        "        return 48i32;",
        "    }",
        "    let w1_off: usize = (w1_blk * 4096u64) as% usize;",
        "    if !eq_bytes(&img[w1_off..w1_off +% 5usize], b\"hello\") || img[w1_off +% 5usize] != 0u8 {",
        "        return 48i32;",
        "    }",
        "    if nw1 != 5usize || nw2 != 5usize || vol.active_slot != 1u8 || vol.disk_sb.sb.commit_seq != 4u64 {",
        "        return 49i32;",
        "    }",
        "    let mut log_buf: [u8; 16] = [0u8; 16];",
        "    let Result.Ok(nr_log) = cap_vfs.vfs_pread_file(vol, img, created.file_cap, 0u64, &mut log_buf) else {",
        "        return 50i32;",
        "    };",
        "    if nr_log != 10usize || !eq_bytes(&log_buf[0usize..10usize], b\"hello-brfs\") {",
        "        return 51i32;",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_mkdirat(vol, img, data_cap, b\"work\", 493u32) else {",
        "        return 52i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_renameat(vol, img, data_cap, b\"app.log\", data_cap, b\"work/app2.log\") else {",
        "        return 53i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_mkdirat(vol, img, data_cap, b\"work/inner\", 493u32) else {",
        "        return 54i32;",
        "    };",
        "    match cap_vfs.vfs_renameat(vol, img, data_cap, b\"work\", data_cap, b\"work/inner/loop\") {",
        "        Result.Err(_) => {}",
        "        Result.Ok(()) => { return 55i32; }",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work/inner\", cap_vfs.AT_REMOVEDIR) else {",
        "        return 56i32;",
        "    };",
        "    match cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work\", cap_vfs.AT_REMOVEDIR) {",
        "        Result.Err(cap_vfs.VfsError.DirectoryNotEmpty) => {}",
        "        _ => { return 57i32; }",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work/app2.log\", 0u32) else {",
        "        return 58i32;",
        "    };",
        "    match cap_vfs.vfs_pread_file(vol, img, created.file_cap, 0u64, &mut log_buf) {",
        "        Result.Err(cap_vfs.VfsError.NotFound) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_openat(vol, img, data_cap, b\"work/reused.txt\", cap_vfs.O_CREAT | cap_vfs.O_RDWR, 420u32) else {",
        "        return 59i32;",
        "    };",
        "    match cap_vfs.vfs_pread_file(vol, img, created.file_cap, 0u64, &mut log_buf) {",
        "        Result.Err(cap_vfs.VfsError.StaleCapability) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work/reused.txt\", 0u32) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(dir_a) = cap_vfs.vfs_mkdirat(vol, img, data_cap, b\"work/dir_a\", 493u32) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(dir_a_open) = cap_vfs.vfs_openat(vol, img, data_cap, b\"work/dir_a\", cap_vfs.O_RDONLY | cap_vfs.O_DIRECTORY, 0u32) else {",
        "        return 59i32;",
        "    };",
        "    if dir_a_open.dir_cap.max_depth != 2usize {",
        "        return 59i32;",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work/dir_a\", cap_vfs.AT_REMOVEDIR) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(dir_b) = cap_vfs.vfs_mkdirat(vol, img, data_cap, b\"work/dir_b\", 493u32) else {",
        "        return 59i32;",
        "    };",
        "    if dir_a != dir_b {",
        "        return 59i32;",
        "    }",
        "    match cap_vfs.vfs_fstat(vol, dir_a_open.file_cap, dir_a_open.dir_cap, true) {",
        "        Result.Err(cap_vfs.VfsError.StaleCapability) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    match cap_vfs.vfs_getdents(vol, img, dir_a_open.dir_cap, &mut dents) {",
        "        Result.Err(cap_vfs.VfsError.StaleCapability) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work/dir_b\", cap_vfs.AT_REMOVEDIR) else {",
        "        return 59i32;",
        "    };",
        "    match cap_vfs.vfs_derive_subdir_cap(vol, img, data_cap, b\"work\", cap_vfs.RIGHTS_RW_DATA, 4usize) {",
        "        Result.Err(cap_vfs.VfsError.DepthLimitExceeded) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    let Result.Ok(ro_app_open) = cap_vfs.vfs_openat(vol, img, data_cap, b\"config.txt\", cap_vfs.O_RDONLY | cap_vfs.O_APPEND, 0u32) else {",
        "        return 59i32;",
        "    };",
        "    if (ro_app_open.file_cap.rights & cap_vfs.RIGHT_WRITE) != 0u32 {",
        "        return 59i32;",
        "    }",
        "    match cap_vfs.vfs_pwrite_file(vol, img, ro_app_open.file_cap, 0u64, b\"Z\", true) {",
        "        Result.Err(cap_vfs.VfsError.InsufficientRights) => {}",
        "        _ => { return 59i32; }",
        "    }",
        "    let Result.Ok(trunc_open) = cap_vfs.vfs_openat(vol, img, data_cap, b\"trunc_test.bin\", cap_vfs.O_CREAT | cap_vfs.O_RDWR, 420u32) else {",
        "        return 59i32;",
        "    };",
        "    let mut big_fill: [u8; 4200] = [0xAAu8; 4200];",
        "    let Result.Ok(_) = cap_vfs.vfs_pwrite_file(vol, img, trunc_open.file_cap, 0u64, &big_fill, false) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(()) = cow_flash.brfs_image_truncate(vol, img, trunc_open.inode_id, 10u64) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(_) = cow_flash.brfs_image_pwrite(vol, img, trunc_open.inode_id, 4100u64, b\"END\") else {",
        "        return 59i32;",
        "    };",
        "    let mut chk_trunc: [u8; 4104] = [0u8; 4104];",
        "    let Result.Ok(ntr) = cap_vfs.vfs_pread_file(vol, img, trunc_open.file_cap, 0u64, &mut chk_trunc) else {",
        "        return 59i32;",
        "    };",
        "    if ntr != 4103usize || chk_trunc[10] != 0u8 || chk_trunc[4096] != 0u8 || chk_trunc[4100] != 69u8 {",
        "        return 59i32;",
        "    }",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"trunc_test.bin\", 0u32) else {",
        "        return 59i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_unlinkat(vol, img, data_cap, b\"work\", cap_vfs.AT_REMOVEDIR) else {",
        "        return 60i32;",
        "    };",
        "    let Result.Ok(freed_slot_id) = cow_flash.brfs_image_create_file(vol, img, data_cap.dir_inode_id, b\"gen_persist.txt\", 420u32, 0u16) else {",
        "        return 60i32;",
        "    };",
        "    let Result.Ok(_) = cow_flash.brfs_image_unlink(vol, img, data_cap.dir_inode_id, b\"gen_persist.txt\", false) else {",
        "        return 60i32;",
        "    };",
        "    let expected_free_gen: u64 = vol.inodes[(freed_slot_id - 1u64) as% usize].dir_gen;",
        "    if expected_free_gen < 2u64 {",
        "        return 60i32;",
        "    }",
        "",
        "    cow_flash.brfs_volume_init_in_place(remount_vol);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(img, remount_vol) else {",
        "        return 61i32;",
        "    };",
        "    if remount_vol.disk_sb.sb.commit_seq != vol.disk_sb.sb.commit_seq || remount_vol.active_slot != vol.active_slot {",
        "        return 62i32;",
        "    }",
        "    if remount_vol.inodes[(freed_slot_id - 1u64) as% usize].dir_gen != expected_free_gen {",
        "        return 62i32;",
        "    }",
        "    let mut ro_dir_ino: u64 = 0u64;",
        "    let Result.Ok(ro_d_id) = cow_flash.brfs_image_mkdir(remount_vol, img, data_cap.dir_inode_id, b\"ro_sub\", 365u32, cow_flash.INODE_FLAG_READONLY) else {",
        "        return 63i32;",
        "    };",
        "    ro_dir_ino = ro_d_id;",
        "    match cow_flash.brfs_image_create_file(remount_vol, img, ro_dir_ino, b\"child\", 420u32, 0u16) {",
        "        Result.Err(cow_flash.BrfsError.ReadOnlyInode) => {}",
        "        _ => { return 63i32; }",
        "    }",
        "    let Result.Ok(ro_sub_cap) = cap_vfs.vfs_derive_subdir_cap(remount_vol, img, data_cap, b\"ro_sub\", cap_vfs.RIGHT_READ, 2usize) else {",
        "        return 63i32;",
        "    };",
        "    match cap_vfs.vfs_derive_subdir_cap(remount_vol, img, data_cap, b\"ro_sub\", cap_vfs.RIGHTS_RW_DATA, 2usize) {",
        "        Result.Err(cap_vfs.VfsError.ReadOnlyFilesystem) => {}",
        "        _ => { return 63i32; }",
        "    }",
        "    let _ = ro_sub_cap;",
        "    let saved_nfb: u64 = remount_vol.disk_sb.next_free_block;",
        "    remount_vol.disk_sb.next_free_block = remount_vol.disk_sb.total_blocks;",
        "    match cow_flash.brfs_image_mkdir(remount_vol, img, data_cap.dir_inode_id, b\"oom_dir\", 493u32, 0u16) {",
        "        Result.Err(cow_flash.BrfsError.NoSpace) => {}",
        "        _ => { return 64i32; }",
        "    }",
        "    if remount_vol.disk_sb.next_free_block != remount_vol.disk_sb.total_blocks {",
        "        return 64i32;",
        "    }",
        "    remount_vol.disk_sb.next_free_block = saved_nfb;",
        "    match cow_flash.brfs_image_rename(remount_vol, img, data_cap.dir_inode_id, b\"config.txt\", data_cap.dir_inode_id, b\"seed.bin\") {",
        "        Result.Ok(()) => {}",
        "        _ => { return 65i32; }",
        "    }",
        "    let saved_nfb2: u64 = remount_vol.disk_sb.next_free_block;",
        "    remount_vol.disk_sb.next_free_block = remount_vol.disk_sb.total_blocks;",
        "    match cow_flash.brfs_image_rename(remount_vol, img, data_cap.dir_inode_id, b\"seed.bin\", data_cap.dir_inode_id, b\"oom_ren\") {",
        "        Result.Err(cow_flash.BrfsError.NoSpace) => {}",
        "        _ => { return 66i32; }",
        "    }",
        "    let Result.Ok(_) = cow_flash.brfs_image_lookup(remount_vol, img, data_cap.dir_inode_id, b\"seed.bin\") else {",
        "        return 66i32;",
        "    };",
        "    remount_vol.disk_sb.next_free_block = saved_nfb2;",
        "    let mut sb_a_chk: [u8; 4096] = [0u8; 4096];",
        "    let mut sb_b_chk: [u8; 4096] = [0u8; 4096];",
        "    let mut bi: usize = 0usize;",
        "    while bi < 4096usize {",
        "        sb_a_chk[bi] = img[bi];",
        "        sb_b_chk[bi] = img[4096usize +% bi];",
        "        bi = bi +% 1usize;",
        "    }",
        "    let tbl_bytes: usize = 128usize * 4096usize;",
        "    let tbl_a_start: usize = 8192usize;",
        "    let tbl_b_start: usize = tbl_a_start + tbl_bytes;",
        "    let tbl_b_end: usize = tbl_b_start + tbl_bytes;",
        "    if img.len() < tbl_b_end {",
        "        return 67i32;",
        "    }",
        "    let mut tbl_a: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(tbl_bytes);",
        "    let mut tbl_b: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(tbl_bytes);",
        "    let mut ti_m64: usize = 0usize;",
        "    while ti_m64 < tbl_bytes {",
        "        tbl_a.push(img[tbl_a_start + ti_m64]);",
        "        tbl_b.push(img[tbl_b_start + ti_m64]);",
        "        ti_m64 = ti_m64 + 1usize;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_64blocks_slice(&sb_a_chk, &sb_b_chk, tbl_a.as_slice(), tbl_b.as_slice(), vol) else {",
        "        return 67i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_mkdirat(remount_vol, img, data_cap, b\"many\", 493u32) else {",
        "        return 68i32;",
        "    };",
        "    let Result.Ok(many_cap) = cap_vfs.vfs_derive_subdir_cap(remount_vol, img, data_cap, b\"many\", cap_vfs.RIGHTS_RW_DATA, 2usize) else {",
        "        return 68i32;",
        "    };",
        "    let mut fi: usize = 0usize;",
        "    while fi < 48usize {",
        "        let mut fname: [u8; 6] = [102u8, 95u8, 48u8 +% ((fi / 10usize) as% u8), 48u8 +% ((fi % 10usize) as% u8), 46u8, 116u8];",
        "        let Result.Ok(_) = cow_flash.brfs_image_create_file(remount_vol, img, many_cap.dir_inode_id, &fname, 420u32, 0u16) else {",
        "            return 68i32;",
        "        };",
        "        fi = fi +% 1usize;",
        "    }",
        "    let mut page: [cap_vfs.VfsDirent; 16] = [cap_vfs.empty_vfs_dirent(); 16];",
        "    let mut dent_cursor: usize = 0usize;",
        "    let mut total_dents: usize = 0usize;",
        "    while dent_cursor < cow_flash.MAX_DIR_ENTRIES {",
        "        let Result.Ok((got_n, next_c)) = cap_vfs.vfs_getdents_range(remount_vol, img, many_cap, dent_cursor, &mut page) else {",
        "            return 69i32;",
        "        };",
        "        total_dents = total_dents +% got_n;",
        "        if next_c <= dent_cursor || got_n == 0usize {",
        "            break;",
        "        }",
        "        dent_cursor = next_c;",
        "    }",
        "    if total_dents != 48usize {",
        "        return 69i32;",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn check_negative_corruption(base_img: &[u8], vol: &mut cow_flash.BrfsVolume, vol2: &mut cow_flash.BrfsVolume) -> i32 {",
        "    let n: usize = base_img.len();",
        "    let mut cor: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(n);",
        "    cor.extend_from_slice(base_img);",
        "    let sl: &mut [u8] = cor.as_mut_slice();",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "",
        "    sl[0] = sl[0] ^ 0xFFu8;",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.BadMagic) => {}",
        "        _ => { return 70i32; }",
        "    }",
        "    sl[0] = base_img[0];",
        "",
        "    sl[4092] = sl[4092] ^ 1u8;",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.BadChecksum) => {}",
        "        _ => { return 71i32; }",
        "    }",
        "    sl[4092] = base_img[4092];",
        "",
        "    sl[4088] = sl[4088] ^ 1u8;",
        "    let new_sb_crc: u32 = cow_flash.crc32c_checksum(&sl[0usize..4092usize]);",
        "    write_le32(sl, 4092usize, new_sb_crc);",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.BadCommitTrailer) => {}",
        "        _ => { return 82i32; }",
        "    }",
        "    sl[4088] = base_img[4088];",
        "    let rst_crc: u32 = cow_flash.crc32c_checksum(&sl[0usize..4092usize]);",
        "    write_le32(sl, 4092usize, rst_crc);",
        "",
        "    let mut ab_cor: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(n);",
        "    ab_cor.extend_from_slice(base_img);",
        "    let ab_sl: &mut [u8] = ab_cor.as_mut_slice();",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(ab_sl, vol2) else {",
        "        return 83i32;",
        "    };",
        "    let Result.Ok(ab_rcap) = cap_vfs.vfs_root_cap(vol2, cap_vfs.RIGHTS_RW_DATA, 8usize) else {",
        "        return 84i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_openat(vol2, ab_sl, ab_rcap, b\"data/ab_probe.txt\", cap_vfs.O_CREAT | cap_vfs.O_RDWR, 420u32) else {",
        "        return 85i32;",
        "    };",
        "    let mut sb0_save: [u8; 4096] = [0u8; 4096];",
        "    let mut k0: usize = 0usize;",
        "    while k0 < 4096usize {",
        "        sb0_save[k0] = ab_sl[k0];",
        "        k0 = k0 +% 1usize;",
        "    }",
        "    ab_sl[0] = ab_sl[0] ^ 0xFFu8;",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(ab_sl, vol2) else {",
        "        return 86i32;",
        "    };",
        "    if vol2.active_slot != 1u8 || vol2.disk_sb.sb.commit_seq != 2u64 {",
        "        return 87i32;",
        "    }",
        "    let mut k1: usize = 0usize;",
        "    while k1 < 4096usize {",
        "        ab_sl[k1] = sb0_save[k1];",
        "        k1 = k1 +% 1usize;",
        "    }",
        "    let mut sb1_save: [u8; 4096] = [0u8; 4096];",
        "    let mut k1_sv: usize = 0usize;",
        "    while k1_sv < 4096usize {",
        "        sb1_save[k1_sv] = ab_sl[4096usize +% k1_sv];",
        "        k1_sv = k1_sv +% 1usize;",
        "    }",
        "    ab_sl[4096] = ab_sl[4096] ^ 0xFFu8;",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(ab_sl, vol2) else {",
        "        return 88i32;",
        "    };",
        "    if vol2.active_slot != 0u8 || vol2.disk_sb.sb.commit_seq != 1u64 {",
        "        return 89i32;",
        "    }",
        "    let mut k1_rs: usize = 0usize;",
        "    while k1_rs < 4096usize {",
        "        ab_sl[4096usize +% k1_rs] = sb1_save[k1_rs];",
        "        k1_rs = k1_rs +% 1usize;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(ab_sl, vol2) else {",
        "        return 125i32;",
        "    };",
        "    let Result.Ok(ab_rcap2) = cap_vfs.vfs_root_cap(vol2, cap_vfs.RIGHTS_RW_DATA, 8usize) else {",
        "        return 126i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_openat(vol2, ab_sl, ab_rcap2, b\"data/ab_probe2.txt\", cap_vfs.O_CREAT | cap_vfs.O_RDWR, 420u32) else {",
        "        return 127i32;",
        "    };",
        "    if vol2.active_slot != 0u8 || vol2.disk_sb.sb.commit_seq != 3u64 {",
        "        return 128i32;",
        "    }",
        "    let slot_a_64th_off: usize = 65usize *% 4096usize;",
        "    ab_sl[slot_a_64th_off] = ab_sl[slot_a_64th_off] ^ 0x55u8;",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(ab_sl, vol2) else {",
        "        return 129i32;",
        "    };",
        "    if vol2.active_slot != 1u8 || vol2.disk_sb.sb.commit_seq != 2u64 {",
        "        return 130i32;",
        "    }",
        "    let Result.Ok(fb_rcap) = cap_vfs.vfs_root_cap(vol2, cap_vfs.RIGHT_READ, 8usize) else {",
        "        return 131i32;",
        "    };",
        "    let Result.Ok(_) = cap_vfs.vfs_statat(vol2, ab_sl, fb_rcap, b\"data/ab_probe.txt\") else {",
        "        return 132i32;",
        "    };",
        "    match cap_vfs.vfs_statat(vol2, ab_sl, fb_rcap, b\"data/ab_probe2.txt\") {",
        "        Result.Err(cap_vfs.VfsError.NotFound) => {}",
        "        _ => { return 133i32; }",
        "    }",
        "",
        "    sl[28] = 0u8;",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.UncommittedBarrier) => {}",
        "        _ => { return 72i32; }",
        "    }",
        "    sl[28] = base_img[28];",
        "",
        "    let mut sb_a_buf: [u8; 4096] = [0u8; 4096];",
        "    let mut sb_b_buf: [u8; 4096] = [0u8; 4096];",
        "    let Option.Some(dsb_a) = cow_flash.build_disk_superblock_slot(7u64, 1u64, 512u64, cow_flash.BRFS_INODE_A_BLK0, 270u64, 0u32, 0u32) else {",
        "        return 73i32;",
        "    };",
        "    let Option.Some(dsb_b) = cow_flash.build_disk_superblock_slot(7u64, 2u64, 512u64, cow_flash.BRFS_INODE_B_BLK0, 270u64, 0u32, 0u32) else {",
        "        return 74i32;",
        "    };",
        "    let _ = cow_flash.serialize_superblock_block(&dsb_a, &mut sb_a_buf);",
        "    let _ = cow_flash.serialize_superblock_block(&dsb_b, &mut sb_b_buf);",
        "    match cow_flash.select_superblock_blocks(&sb_a_buf, &sb_b_buf) {",
        "        Result.Err(cow_flash.BrfsError.SplitBrain) => {}",
        "        _ => { return 75i32; }",
        "    }",
        "    match cow_flash.recover_superblock_checked(dsb_a.sb, dsb_b.sb) {",
        "        cow_flash.RecoveryResult.SplitBrainConflict => {}",
        "        _ => { return 75i32; }",
        "    }",
        "    let Option.Some(dsb_hi) = cow_flash.build_disk_superblock_slot(0x8000_0000_0000_0010u64, 1u64, 512u64, cow_flash.BRFS_INODE_B_BLK0, 270u64, 0u32, 0u32) else {",
        "        return 75i32;",
        "    };",
        "    let _ = cow_flash.serialize_superblock_block(&dsb_hi, &mut sb_b_buf);",
        "    match cow_flash.select_superblock_blocks(&sb_a_buf, &sb_b_buf) {",
        "        Result.Ok(p) => { if p.slot != 1u8 { return 75i32; } }",
        "        _ => { return 75i32; }",
        "    }",
        "",
        "    sl[8192] = sl[8192] ^ 1u8;",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.BadChecksum) => {}",
        "        _ => { return 76i32; }",
        "    }",
        "    sl[8192] = base_img[8192];",
        "",
        "    let last_slot_a_off: usize = 129usize *% 4096usize;",
        "    sl[last_slot_a_off] = sl[last_slot_a_off] ^ 1u8;",
        "    match cow_flash.brfs_mount_image(sl, vol) {",
        "        Result.Err(cow_flash.BrfsError.BadChecksum) => {}",
        "        _ => { return 76i32; }",
        "    }",
        "    sl[last_slot_a_off] = base_img[last_slot_a_off];",
        "",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(sl, vol) else {",
        "        return 77i32;",
        "    };",
        "    let Option.Some(root_ino) = cow_flash.brfs_get_inode(vol, 1u64).ok() else {",
        "        return 78i32;",
        "    };",
        "    let dir_off: usize = (root_ino.extents[0].start_block * 4096u64) as% usize;",
        "    sl[dir_off +% 64usize] = sl[dir_off +% 64usize] ^ 1u8;",
        "    let mut dtbl = cow_flash.dir_table_new();",
        "    cow_flash.dir_table_init_in_place(&mut dtbl);",
        "    match cow_flash.brfs_image_read_dir(vol, sl, 1u64, &mut dtbl) {",
        "        Result.Err(cow_flash.BrfsError.BadChecksum) => {}",
        "        _ => { return 79i32; }",
        "    }",
        "    sl[dir_off +% 64usize] = base_img[dir_off +% 64usize];",
        "",
        "    let mut fake_ino_tbl: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(128usize *% 4096usize);",
        "    let mut ti: usize = 0usize;",
        "    while ti < 128usize *% 4096usize {",
        "        fake_ino_tbl.push(0u8);",
        "        ti = ti +% 1usize;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    vol2.inodes[0] = root_ino;",
        "    let mut exts_1: [cow_flash.Extent; 12] = [cow_flash.empty_extent(); 12];",
        "    exts_1[0] = cow_flash.Extent.{ start_block: 500u64, block_count: 20u64 };",
        "    vol2.inodes[1] = cow_flash.BrfsInode.{",
        "        valid: true,",
        "        kind: cow_flash.INODE_KIND_FILE,",
        "        flags: 0u16,",
        "        extent_count: 1u8,",
        "        inode_id: 2u64,",
        "        size_bytes: 4096u64,",
        "        dir_gen: 1u64,",
        "        parent_inode: 1u64,",
        "        mode: 420u32,",
        "        extents: exts_1,",
        "    };",
        "    let Result.Ok(bad_crc) = cow_flash.serialize_inode_table_blocks(&vol2.inodes, fake_ino_tbl.as_mut_slice()) else {",
        "        return 80i32;",
        "    };",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "    match cow_flash.deserialize_inode_table_blocks(fake_ino_tbl.as_slice(), bad_crc, 512u64, 258u64, 512u64, &mut vol.inodes) {",
        "        Result.Err(cow_flash.BrfsError.CorruptInodeTable) => {}",
        "        _ => { return 81i32; }",
        "    }",
        "    vol2.inodes[1].extents[0] = cow_flash.Extent.{ start_block: 270u64, block_count: 2u64 };",
        "    let mut exts_2: [cow_flash.Extent; 12] = [cow_flash.empty_extent(); 12];",
        "    exts_2[0] = cow_flash.Extent.{ start_block: 271u64, block_count: 2u64 };",
        "    vol2.inodes[2] = cow_flash.BrfsInode.{",
        "        valid: true,",
        "        kind: cow_flash.INODE_KIND_FILE,",
        "        flags: 0u16,",
        "        extent_count: 1u8,",
        "        inode_id: 3u64,",
        "        size_bytes: 4096u64,",
        "        dir_gen: 1u64,",
        "        parent_inode: 1u64,",
        "        mode: 420u32,",
        "        extents: exts_2,",
        "    };",
        "    let Result.Ok(ovl_crc) = cow_flash.serialize_inode_table_blocks(&vol2.inodes, fake_ino_tbl.as_mut_slice()) else {",
        "        return 90i32;",
        "    };",
        "    match cow_flash.deserialize_inode_table_blocks(fake_ino_tbl.as_slice(), ovl_crc, 512u64, 258u64, 512u64, &mut vol.inodes) {",
        "        Result.Err(cow_flash.BrfsError.CorruptInodeTable) => {}",
        "        _ => { return 91i32; }",
        "    }",
        "    vol2.inodes[2] = cow_flash.empty_brfs_inode();",
        "    let mut exts_12: [cow_flash.Extent; 12] = [cow_flash.empty_extent(); 12];",
        "    let mut ei12: usize = 0usize;",
        "    while ei12 < 12usize {",
        "        exts_12[ei12] = cow_flash.Extent.{ start_block: 280u64 + (ei12 as u64), block_count: 1u64 };",
        "        ei12 = ei12 +% 1usize;",
        "    }",
        "    vol2.inodes[2047] = cow_flash.BrfsInode.{",
        "        valid: true,",
        "        kind: cow_flash.INODE_KIND_FILE,",
        "        flags: 0u16,",
        "        extent_count: 12u8,",
        "        inode_id: 2048u64,",
        "        size_bytes: 12u64 * 4096u64,",
        "        dir_gen: 1u64,",
        "        parent_inode: 1u64,",
        "        mode: 420u32,",
        "        extents: exts_12,",
        "    };",
        "    let Result.Ok(ok12_crc) = cow_flash.serialize_inode_table_blocks(&vol2.inodes, fake_ino_tbl.as_mut_slice()) else {",
        "        return 96i32;",
        "    };",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "    let Result.Ok(()) = cow_flash.deserialize_inode_table_blocks(fake_ino_tbl.as_slice(), ok12_crc, 512u64, 258u64, 512u64, &mut vol.inodes) else {",
        "        return 97i32;",
        "    };",
        "    let Option.Some(m12) = cow_flash.file_offset_to_block_and_sector(&vol.inodes[2047], 11u64 * 4096u64 + 128u64, 512u64) else {",
        "        return 98i32;",
        "    };",
        "    if m12.phys_block != 291u64 || m12.in_block_offset != 128u64 {",
        "        return 99i32;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol2);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(sl, vol2) else {",
        "        return 92i32;",
        "    };",
        "    let mut wi: usize = 0usize;",
        "    while wi < cow_flash.BRFS_MAX_INODES {",
        "        if !vol2.inodes[wi].valid {",
        "            vol2.inodes[wi].dir_gen = 0xFFFF_FFFF_FFFF_FFFFu64;",
        "        }",
        "        wi = wi +% 1usize;",
        "    }",
        "    let mut w_img: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(n);",
        "    w_img.extend_from_slice(base_img);",
        "    match cow_flash.brfs_image_create_file(vol2, w_img.as_mut_slice(), 1u64, b\"no_wrap\", 420u32, 0u16) {",
        "        Result.Err(cow_flash.BrfsError.NoSpace) => {}",
        "        _ => { return 93i32; }",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(vol);",
        "    let Result.Ok(()) = cow_flash.brfs_mount_image(sl, vol) else {",
        "        return 94i32;",
        "    };",
        "    let Result.Ok(f_wrap) = cow_flash.brfs_image_create_file(vol, sl, 1u64, b\"wrap_u\", 420u32, 0u16) else {",
        "        return 94i32;",
        "    };",
        "    vol.inodes[(f_wrap - 1u64) as% usize].dir_gen = 0xFFFF_FFFF_FFFF_FFFFu64;",
        "    match cow_flash.brfs_image_unlink(vol, sl, 1u64, b\"wrap_u\", false) {",
        "        Result.Err(cow_flash.BrfsError.Overflow) => {}",
        "        _ => { return 95i32; }",
        "    }",
        "    let Result.Ok(root_rw) = cap_vfs.vfs_root_cap(vol, cap_vfs.RIGHTS_RW_DATA, 8usize) else {",
        "        return 130i32;",
        "    };",
        "    let Result.Ok(sym_dir_id) = cow_flash.brfs_image_mkdir(vol, sl, 1u64, b\"symdir\", 493u32, 0u16) else {",
        "        return 131i32;",
        "    };",
        "    let Result.Ok(sym_tgt_id) = cow_flash.brfs_image_create_file(vol, sl, sym_dir_id, b\"target.txt\", 420u32, 0u16) else {",
        "        return 132i32;",
        "    };",
        "    let Result.Ok(_sym_w) = cow_flash.brfs_image_pwrite(vol, sl, sym_tgt_id, 0u64, b\"SYMLINK_OK\") else {",
        "        return 133i32;",
        "    };",
        "    let Result.Ok(_sym_id) = cow_flash.brfs_image_create_symlink(vol, sl, sym_dir_id, b\"link_ok\", b\"target.txt\", 0u16) else {",
        "        return 134i32;",
        "    };",
        "    let mut rl_buf: [u8; 64] = [0u8; 64];",
        "    let Result.Ok(rl_len) = cap_vfs.vfs_readlinkat(vol, sl, root_rw, b\"symdir/link_ok\", &mut rl_buf) else {",
        "        return 135i32;",
        "    };",
        "    if rl_len != 10usize || rl_buf[0] != 116u8 || rl_buf[9] != 116u8 {",
        "        return 136i32;",
        "    }",
        "    let Result.Ok(sym_open) = cap_vfs.vfs_openat(vol, sl, root_rw, b\"symdir/link_ok\", cap_vfs.O_RDONLY, 0u32) else {",
        "        return 137i32;",
        "    };",
        "    let mut sym_data: [u8; 16] = [0u8; 16];",
        "    let Result.Ok(snread) = cap_vfs.vfs_pread_file(vol, sl, sym_open.file_cap, 0u64, &mut sym_data) else {",
        "        return 138i32;",
        "    };",
        "    if snread != 10usize || sym_data[0] != 83u8 || sym_data[9] != 75u8 {",
        "        return 139i32;",
        "    }",
        "    match cap_vfs.vfs_openat(vol, sl, root_rw, b\"symdir/link_ok\", cap_vfs.O_RDONLY | cap_vfs.O_NOFOLLOW, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.SymlinkLoop) => {}",
        "        _ => { return 140i32; }",
        "    }",
        "    let Result.Ok(_sym_esc) = cow_flash.brfs_image_create_symlink(vol, sl, sym_dir_id, b\"link_esc\", b\"../../etc/passwd\", 0u16) else {",
        "        return 141i32;",
        "    };",
        "    match cap_vfs.vfs_openat(vol, sl, root_rw, b\"symdir/link_esc\", cap_vfs.O_RDONLY, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.PathEscape) => {}",
        "        _ => { return 142i32; }",
        "    }",
        "    let Result.Ok(_sym_abs) = cow_flash.brfs_image_create_symlink(vol, sl, sym_dir_id, b\"link_abs\", b\"/etc/passwd\", 0u16) else {",
        "        return 143i32;",
        "    };",
        "    match cap_vfs.vfs_openat(vol, sl, root_rw, b\"symdir/link_abs\", cap_vfs.O_RDONLY, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.PathEscape) => {}",
        "        _ => { return 144i32; }",
        "    }",
        "    let Result.Ok(_sym_loop_a) = cow_flash.brfs_image_create_symlink(vol, sl, sym_dir_id, b\"loop_a\", b\"loop_b\", 0u16) else {",
        "        return 145i32;",
        "    };",
        "    let Result.Ok(_sym_loop_b) = cow_flash.brfs_image_create_symlink(vol, sl, sym_dir_id, b\"loop_b\", b\"loop_a\", 0u16) else {",
        "        return 146i32;",
        "    };",
        "    match cap_vfs.vfs_openat(vol, sl, root_rw, b\"symdir/loop_a\", cap_vfs.O_RDONLY, 0u32) {",
        "        Result.Err(cap_vfs.VfsError.SymlinkLoop) => {}",
        "        _ => { return 147i32; }",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn check_4gib_block_io(seed_vol: &mut cow_flash.BrfsVolume, m4g: &mut cow_flash.BrfsVolume) -> i32 {",
        "    let total_4g_blocks: u64 = 1_050_000u64;",
        "    let data_4g_start: u64 = 1_049_000u64;",
        "    let Option.Some(off_4g) = cow_flash.block_to_byte_offset(data_4g_start, total_4g_blocks) else {",
        "        return 100i32;",
        "    };",
        "    if off_4g != 0x1_001A_8000u64 {",
        "        return 101i32;",
        "    }",
        "    match cow_flash.block_to_byte_offset(total_4g_blocks, total_4g_blocks) {",
        "        Option.Some(_) => { return 102i32; }",
        "        Option.None => {}",
        "    }",
        "    let mut bio = cow_flash.BrfsBlockIo.{",
        "        total_blocks: 0u64,",
        "        total_sectors: 0u64,",
        "        is_sparse: false,",
        "        slot_count: 0usize,",
        "        slot_blocks: [0u64; 512],",
        "        slot_used: [false; 512],",
        "    };",
        "    let Result.Ok(()) = cow_flash.brfs_block_io_init_sparse(&mut bio, total_4g_blocks) else {",
        "        return 103i32;",
        "    };",
        "    let backing_len: usize = 512usize *% 4096usize;",
        "    let mut backing: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(backing_len);",
        "    let mut bi: usize = 0usize;",
        "    while bi < backing_len {",
        "        backing.push(0u8);",
        "        bi = bi +% 1usize;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(seed_vol);",
        "    let mut root_exts: [cow_flash.Extent; 12] = [cow_flash.empty_extent(); 12];",
        "    root_exts[0] = cow_flash.Extent.{ start_block: data_4g_start, block_count: cow_flash.BRFS_DIR_BLOCKS };",
        "    seed_vol.inodes[0] = cow_flash.BrfsInode.{",
        "        valid: true,",
        "        kind: cow_flash.INODE_KIND_DIR,",
        "        flags: 0u16,",
        "        extent_count: 1u8,",
        "        inode_id: 1u64,",
        "        size_bytes: 0u64,",
        "        dir_gen: 1u64,",
        "        parent_inode: 1u64,",
        "        mode: 493u32,",
        "        extents: root_exts,",
        "    };",
        "    let empty_dt = cow_flash.dir_table_new();",
        "    let mut dir_bytes: [u8; 16384] = [0u8; 16384];",
        "    if !cow_flash.serialize_dir_block(1u64, &empty_dt, &mut dir_bytes) {",
        "        return 104i32;",
        "    }",
        "    let mut dp: usize = 0usize;",
        "    while dp < 4usize {",
        "        let off_d: usize = dp *% 4096usize;",
        "        let Result.Ok(()) = cow_flash.brfs_io_write_block(&mut bio, backing.as_mut_slice(), data_4g_start + (dp as u64), &dir_bytes[off_d..off_d +% 4096usize]) else {",
        "            return 105i32;",
        "        };",
        "        dp = dp +% 1usize;",
        "    }",
        "    let mut ino_crc: u32 = 0xFFFF_FFFFu32;",
        "    let mut blk_tmp: [u8; 4096] = [0u8; 4096];",
        "    let mut tb: usize = 0usize;",
        "    while tb < 128usize {",
        "        let Result.Ok(()) = cow_flash.serialize_inode_table_block_slice(&seed_vol.inodes, tb, &mut blk_tmp) else {",
        "            return 106i32;",
        "        };",
        "        ino_crc = cow_flash.crc32c_checksum(&blk_tmp);",
        "        let _ = ino_crc;",
        "        let Result.Ok(()) = cow_flash.brfs_io_write_block(&mut bio, backing.as_mut_slice(), cow_flash.BRFS_INODE_A_BLK0 + (tb as u64), &blk_tmp) else {",
        "            return 107i32;",
        "        };",
        "        tb = tb +% 1usize;",
        "    }",
        "    let mut tbl_raw: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(128usize *% 4096usize);",
        "    let mut ti2: usize = 0usize;",
        "    while ti2 < 128usize *% 4096usize {",
        "        tbl_raw.push(0u8);",
        "        ti2 = ti2 +% 1usize;",
        "    }",
        "    let Result.Ok(exact_ino_crc) = cow_flash.serialize_inode_table_blocks(&seed_vol.inodes, tbl_raw.as_mut_slice()) else {",
        "        return 108i32;",
        "    };",
        "    let Option.Some(dsb4g) = cow_flash.build_disk_superblock_slot(1u64, 1u64, total_4g_blocks, cow_flash.BRFS_INODE_A_BLK0, data_4g_start + 4u64, exact_ino_crc, 0u32) else {",
        "        return 109i32;",
        "    };",
        "    if !cow_flash.serialize_superblock_block(&dsb4g, &mut blk_tmp) {",
        "        return 110i32;",
        "    }",
        "    let Result.Ok(()) = cow_flash.brfs_io_write_block(&mut bio, backing.as_mut_slice(), 0u64, &blk_tmp) else {",
        "        return 111i32;",
        "    };",
        "    let Result.Ok(()) = cow_flash.brfs_io_mount(&bio, backing.as_slice(), m4g) else {",
        "        return 112i32;",
        "    };",
        "    let Result.Ok(fid) = cow_flash.brfs_io_create_file(m4g, &mut bio, backing.as_mut_slice(), 1u64, b\"big4g.bin\", 420u32, 0u16) else {",
        "        return 113i32;",
        "    };",
        "    let Result.Ok(nw) = cow_flash.brfs_io_pwrite(m4g, &mut bio, backing.as_mut_slice(), fid, 0u64, b\"4GIB_OFFSET_OK\") else {",
        "        return 114i32;",
        "    };",
        "    if nw != 14usize {",
        "        return 115i32;",
        "    }",
        "    let Result.Ok(f_ino) = cow_flash.brfs_get_inode(m4g, fid) else {",
        "        return 116i32;",
        "    };",
        "    if f_ino.extents[0].start_block < data_4g_start + 4u64 {",
        "        return 117i32;",
        "    }",
        "    cow_flash.brfs_volume_init_in_place(seed_vol);",
        "    let Result.Ok(()) = cow_flash.brfs_io_mount(&bio, backing.as_slice(), seed_vol) else {",
        "        return 118i32;",
        "    };",
        "    let mut rbuf: [u8; 32] = [0u8; 32];",
        "    let Result.Ok(nr4g) = cow_flash.brfs_io_pread(seed_vol, &bio, backing.as_slice(), fid, 0u64, &mut rbuf) else {",
        "        return 119i32;",
        "    };",
        "    if nr4g != 14usize || !eq_bytes(&rbuf[0usize..14usize], b\"4GIB_OFFSET_OK\") {",
        "        return 120i32;",
        "    }",
        "    let mut dt4g = cow_flash.dir_table_new();",
        "    let Result.Ok(()) = cow_flash.brfs_io_read_dir(seed_vol, &bio, backing.as_slice(), 1u64, &mut dt4g) else {",
        "        return 121i32;",
        "    };",
        "    let Option.Some(found_fid) = cow_flash.dir_lookup(&dt4g, b\"big4g.bin\") else {",
        "        return 122i32;",
        "    };",
        "    if found_fid != fid {",
        "        return 123i32;",
        "    }",
        "    match cow_flash.brfs_io_read_block(&bio, backing.as_slice(), total_4g_blocks, &mut blk_tmp) {",
        "        Result.Err(cow_flash.BrfsError.OutOfBounds) => {}",
        "        _ => { return 124i32; }",
        "    }",
        "    return 0i32;",
        "}",
        "",
        "fn main() {",
        "    let Result.Ok(raw_vec) = io.read_file(\"brfs_test.img\") else {",
        "        io.eprint(\"ERR: failed to read brfs_test.img\\n\");",
        "        return;",
        "    };",
        "    let mut work: vec.Vec<u8> = vec.Vec::<u8>.with_capacity(raw_vec.len());",
        "    work.extend_from_slice(raw_vec.as_slice());",
        "    let mut vol1 = cow_flash.brfs_volume_empty();",
        "    let mut vol2 = cow_flash.brfs_volume_empty();",
        "    let rc1: i32 = check_roundtrip_and_caps(work.as_mut_slice(), &mut vol1, &mut vol2);",
        "    if rc1 != 0i32 {",
        "        io.eprint(f\"ERR: check_roundtrip_and_caps failed rc1={rc1}\\n\");",
        "        let z: u32 = 0u32;",
        "        let _ = 1u32 / z;",
        "    }",
        "    let rc2: i32 = check_negative_corruption(raw_vec.as_slice(), &mut vol1, &mut vol2);",
        "    if rc2 != 0i32 {",
        "        io.eprint(f\"ERR: check_negative_corruption failed rc2={rc2}\\n\");",
        "        let z2: u32 = 0u32;",
        "        let _ = 1u32 / z2;",
        "    }",
        "    let rc3: i32 = check_4gib_block_io(&mut vol1, &mut vol2);",
        "    if rc3 != 0i32 {",
        "        io.eprint(f\"ERR: check_4gib_block_io failed rc3={rc3}\\n\");",
        "        let z3: u32 = 0u32;",
        "        let _ = 1u32 / z3;",
        "    }",
        "    io.print(\"BRFS_ORACLE_OK\\n\");",
        "}",
        "",
    ])


MUTANTS = [
    (
        "M1_cow_bypass_sb_magic",
        "cow_flash",
        "    let magic: u32 = read_le32(block, 0usize);\n    if magic != BRFS_MAGIC {\n        return Result.Err(BrfsError.BadMagic);\n    }",
        "    let magic: u32 = read_le32(block, 0usize);\n    if false {\n        return Result.Err(BrfsError.BadMagic);\n    }",
    ),
    (
        "M2_cow_bypass_sb_block_crc",
        "cow_flash",
        "    let stored_blk_crc: u32 = read_le32(block, SB_BLOCK_CRC_OFF);\n    if stored_blk_crc != crc32c_checksum(&block[0usize..SB_BLOCK_CRC_OFF]) {\n        return Result.Err(BrfsError.BadChecksum);\n    }",
        "    let stored_blk_crc: u32 = read_le32(block, SB_BLOCK_CRC_OFF);\n    if false {\n        return Result.Err(BrfsError.BadChecksum);\n    }",
    ),
    (
        "M3_cow_bypass_sb_barrier",
        "cow_flash",
        "    let barrier_word: u32 = read_le32(block, 28usize);\n    if barrier_word != 1u32 {\n        return Result.Err(BrfsError.UncommittedBarrier);\n    }",
        "    let barrier_word: u32 = read_le32(block, 28usize);\n    if false {\n        return Result.Err(BrfsError.UncommittedBarrier);\n    }",
    ),
    (
        "M4_cow_bypass_split_brain_tie",
        "cow_flash",
        "        if sb_a.commit_seq == sb_b.commit_seq {\n            if sb_a.root_inode != sb_b.root_inode {\n                return RecoveryResult.SplitBrainConflict;\n            }\n            return RecoveryResult.Recovered(sb_a);\n        }",
        "        if sb_a.commit_seq == sb_b.commit_seq {\n            return RecoveryResult.Recovered(sb_a);\n        }",
    ),
    (
        "M5_cow_bypass_extent_bounds",
        "cow_flash",
        "    if ext.start_block >= total_blocks {\n        return false;\n    }\n    return ext.block_count <= total_blocks - ext.start_block;",
        "    return true;",
    ),
    (
        "M6_cow_bypass_sector_overflow",
        "cow_flash",
        "    let max_blocks: u64 = MAX_U64 / BRFS_BLOCK_BYTES;\n    if total_blocks > max_blocks || block_idx >= total_blocks {\n        return Option.None;\n    }",
        "    if false {\n        return Option.None;\n    }",
    ),
    (
        "M7_cow_bypass_ro_inode_guard",
        "cow_flash",
        "    if (ino.flags & INODE_FLAG_READONLY) != 0u16 {\n        return Result.Err(BrfsError.ReadOnlyInode);\n    }",
        "    if false {\n        return Result.Err(BrfsError.ReadOnlyInode);\n    }",
    ),
    (
        "M8_vfs_bypass_dircap_write_guard",
        "cap_vfs",
        "    if need_write && (cap.rights & RIGHT_WRITE) == 0u32 {\n        return Result.Err(VfsError.InsufficientRights);\n    }",
        "    if false {\n        return Result.Err(VfsError.InsufficientRights);\n    }",
    ),
    (
        "M9_vfs_bypass_dotdot_escape",
        "cap_vfs",
        "                if depth == 0usize {\n                    return Result.Err(VfsError.PathEscape);\n                }",
        "                if depth == 0usize {\n                    seg_start = if at_end then i else i +% 1usize;\n                }",
    ),
    (
        "M10_vfs_bypass_wx_guard",
        "cap_vfs",
        "    let has_w: bool = (rights & RIGHT_WRITE) != 0u32;\n    let has_x: bool = (rights & RIGHT_EXEC) != 0u32;\n    return !(has_w && has_x);",
        "    return true;",
    ),
    (
        "M11_vfs_bypass_ro_inode_guard",
        "cap_vfs",
        "    if (need_write || need_creat) && (any_ro_dir || ((ino.flags & cow_flash.INODE_FLAG_READONLY) != 0u16)) {\n        return Result.Err(VfsError.ReadOnlyFilesystem);\n    }",
        "    if false {\n        return Result.Err(VfsError.ReadOnlyFilesystem);\n    }",
    ),
    (
        "M12_cow_bypass_overlapping_extents",
        "cow_flash",
        "    if !check_no_overlapping_extents(out_inodes) {\n        return Result.Err(BrfsError.CorruptInodeTable);\n    }",
        "    if false {\n        return Result.Err(BrfsError.CorruptInodeTable);\n    }",
    ),
    (
        "M13_cow_bypass_dir_gen_wrap",
        "cow_flash",
        "    if cur == MAX_U64 {\n        return Result.Err(BrfsError.Overflow);\n    }\n    return Result.Ok(cur + 1u64);",
        "    return Result.Ok(cur +% 1u64);",
    ),
    (
        "M14_vfs_bypass_dircap_gen_check",
        "cap_vfs",
        "    if ino.dir_gen != cap.dir_gen {\n        return Result.Err(VfsError.StaleCapability);\n    }",
        "    if false {\n        return Result.Err(VfsError.StaleCapability);\n    }",
    ),
    (
        "M15_vfs_bypass_max_depth_subtract",
        "cap_vfs",
        "        let rem_depth: usize = if cap.max_depth >= walked_depth then (cap.max_depth - walked_depth) else 0usize;",
        "        let rem_depth: usize = cap.max_depth;",
    ),
    (
        "M16_vfs_bypass_nonexec_usr_exec_gate",
        "cap_vfs",
        "            if is_exec_file {\n                frights = frights | (cap.rights & RIGHT_EXEC);\n            }",
        "            frights = frights | (cap.rights & RIGHT_EXEC);",
    ),
]


def check_mkfs_negative_cases(work_dir):
    assert mkfs_brfs.normalize_ro_prefixes("") == ()
    assert mkfs_brfs.normalize_ro_prefixes("/") == ("/",)

    sym_tar = work_dir / "bad_sym.tar"
    with tarfile.open(sym_tar, "w") as tf:
        ti = tarfile.TarInfo(".")
        ti.type = tarfile.SYMTYPE
        ti.linkname = "/etc/passwd"
        tf.addfile(ti)
    try:
        mkfs_brfs.collect_from_tar(sym_tar)
        raise AssertionError("symlink '.' in tar must be rejected")
    except ValueError:
        pass

    sym_root = work_dir / "sym_root"
    sym_root.mkdir()
    (sym_root / "sub").mkdir()
    (sym_root / "sub" / "real.txt").write_bytes(b"HELLO")
    os.symlink("real.txt", sym_root / "sub" / "good_link")
    entries_sym = mkfs_brfs.collect_from_directory(sym_root)
    assert entries_sym[("sub", "good_link")] == (mkfs_brfs.INODE_KIND_SYMLINK, 0o777, b"real.txt")
    packed_sym = mkfs_brfs.pack_brfs_bytes(entries_sym)
    assert len(packed_sym) >= 512 * 4096

    ext_file = work_dir / "external.txt"
    ext_file.write_bytes(b"EXTERNAL_DATA")
    ext_root = work_dir / "ext_root"
    ext_root.mkdir()
    os.symlink(str(ext_file), ext_root / "ext_link")
    try:
        mkfs_brfs.collect_from_directory(ext_root, dereference_external=False)
        raise AssertionError("external symlink without --dereference-external must be rejected")
    except ValueError:
        pass
    entries_ext = mkfs_brfs.collect_from_directory(ext_root, dereference_external=True)
    assert entries_ext[("ext_link",)][0] == mkfs_brfs.INODE_KIND_FILE
    assert entries_ext[("ext_link",)][2] == b"EXTERNAL_DATA"

    dup_tar = work_dir / "bad_dup.tar"
    with tarfile.open(dup_tar, "w") as tf:
        t1 = tarfile.TarInfo("data/dup.txt")
        t1.size = 1
        tf.addfile(t1, io.BytesIO(b"A"))
        t2 = tarfile.TarInfo("./data/dup.txt")
        t2.size = 1
        tf.addfile(t2, io.BytesIO(b"B"))
    try:
        mkfs_brfs.collect_from_tar(dup_tar)
        raise AssertionError("duplicate normalized path in tar must be rejected")
    except ValueError:
        pass


def prepare_test_inputs(work_dir):
    check_mkfs_negative_cases(work_dir)
    tree = work_dir / "rootfs"
    (tree / "usr" / "bin").mkdir(parents=True)
    (tree / "usr" / "share").mkdir(parents=True)
    (tree / "lib").mkdir(parents=True)
    (tree / "data").mkdir(parents=True)

    hello_payload = bytearray(5000)
    hello_payload[0:4] = b"\x7fELF"
    hello_payload[4096] = 0xAA
    hello_payload[4999] = 0x55
    hello_path = tree / "usr" / "bin" / "hello"
    hello_path.write_bytes(bytes(hello_payload))
    os.chmod(hello_path, 0o755)

    data_txt = tree / "usr" / "share" / "data.txt"
    data_txt.write_bytes(b"NONEXEC_RO_ASSET")
    os.chmod(data_txt, 0o644)

    (tree / "lib" / "libc.so").write_bytes(b"\x7fELF_LIBC_STUB")
    (tree / "data" / "config.txt").write_bytes(b"mode=jitless\n")
    (tree / "data" / "seed.bin").write_bytes(b"SEED")

    img_dir = work_dir / "from_dir.img"
    img_dir_2 = work_dir / "from_dir_2.img"
    mkfs_brfs.build_image(tree, img_dir, total_blocks=1024, ro_prefixes=("/usr", "/lib"))
    mkfs_brfs.build_image(tree, img_dir_2, total_blocks=1024, ro_prefixes=("/usr", "/lib"))
    b1 = img_dir.read_bytes()
    b2 = img_dir_2.read_bytes()
    assert b1 == b2, "mkfs_brfs output is not deterministic across repeated runs"

    tar_path = work_dir / "rootfs.tar.gz"
    with tarfile.open(tar_path, "w:gz") as tf:
        for p in sorted(tree.rglob("*")):
            tf.add(p, arcname=p.relative_to(tree).as_posix(), recursive=False)
    img_tar = work_dir / "from_tar.img"
    mkfs_brfs.build_image(tar_path, img_tar, total_blocks=1024, ro_prefixes=("/usr", "/lib"))
    b_tar = img_tar.read_bytes()
    assert len(b_tar) == 1024 * 4096
    assert b_tar == b1, "tar-packed BRFS image differs from directory-packed BRFS image"

    entries_128 = {("d128", f"f_{i:03d}"): (mkfs_brfs.INODE_KIND_FILE, 0o644, b"x") for i in range(128)}
    packed_128 = mkfs_brfs.pack_brfs_bytes(entries_128)
    assert len(packed_128) >= 256 * 4096
    entries_129 = {("d128", f"f_{i:03d}"): (mkfs_brfs.INODE_KIND_FILE, 0o644, b"x") for i in range(129)}
    try:
        mkfs_brfs.pack_brfs_bytes(entries_129)
        raise AssertionError("129 directory entries must be rejected")
    except ValueError:
        pass

    return img_dir


def run_oracle_and_mutants_in_vm(archive_path, target, lima_vm, img_path):
    cow_orig = COW_STV.read_text(encoding="utf-8")
    vfs_orig = VFS_STV.read_text(encoding="utf-8")

    hal_stub_toml = 'name = "hal"\nkind = "lib"\n'
    hal_stub_lib = 'pub const HAL_ABI_VERSION: u32 = 1u32;\n'
    hal_stub_barriers = 'pub fn compiler_fence() {}\npub fn dsb_sy() {}\n'

    cache_tmp_root = Path.home() / ".cache" / "brace-os" / "tmp"
    cache_tmp_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="brfs-vm-in-", dir=cache_tmp_root) as in_td:
        in_dir = Path(in_td)
        (in_dir / "oracle" / "src").mkdir(parents=True)
        (in_dir / "oracle" / "stave.toml").write_text(render_oracle_toml(), encoding="utf-8")
        (in_dir / "oracle" / "src" / "main.stv").write_text(render_oracle_stv(), encoding="utf-8")
        (in_dir / "brfs_test.img").write_bytes(img_path.read_bytes())
        (in_dir / "hal_stub" / "src").mkdir(parents=True)
        (in_dir / "hal_stub" / "stave.toml").write_text(hal_stub_toml, encoding="utf-8")
        (in_dir / "hal_stub" / "src" / "lib.stv").write_text(hal_stub_lib, encoding="utf-8")
        (in_dir / "hal_stub" / "src" / "barriers.stv").write_text(hal_stub_barriers, encoding="utf-8")
        (in_dir / "mutants").mkdir(parents=True)

        mutant_meta = []
        for idx, (mname, mtarget, orig, mut) in enumerate(MUTANTS):
            if mtarget == "cow_flash":
                assert orig in cow_orig, f"missing mutant anchor in cow_flash: {mname}"
                m_src = cow_orig.replace(orig, mut, 1)
            elif mtarget == "cap_vfs":
                assert orig in vfs_orig, f"missing mutant anchor in cap_vfs: {mname}"
                m_src = vfs_orig.replace(orig, mut, 1)
            else:
                raise RuntimeError(f"unknown mutant target: {mtarget}")
            (in_dir / "mutants" / f"mut_{idx}.stv").write_text(m_src, encoding="utf-8")
            mutant_meta.append((mname, mtarget, f"mutants/mut_{idx}.stv"))

        q_arch = shlex.quote(archive_path)
        q_root = shlex.quote(str(ROOT))
        q_in = shlex.quote(str(in_dir))
        q_target = shlex.quote(target)

        mut_cases = []
        for idx, (mname, mtarget, mrel) in enumerate(mutant_meta):
            dst_sub = "fs/cow_flash/src/lib.stv" if mtarget == "cow_flash" else "fs/cap_vfs/src/lib.stv"
            mut_cases.append(
                f'cp {q_in}/{mrel} "$TMP/ws/{dst_sub}"\n'
                f'if "$STAVE" build oracle --target {q_target} -o "$TMP/ws/oracle_mut_{idx}" >/dev/null 2>&1; then\n'
                f'  if "$TMP/ws/oracle_mut_{idx}" >/dev/null 2>&1; then\n'
                f'    echo "MUTANT_SURVIVED:{mname}"\n'
                f'    exit 99\n'
                f'  fi\n'
                f'fi\n'
                f'echo "MUTANT_KILLED:{mname}"\n'
                f'cp {q_root}/{dst_sub} "$TMP/ws/{dst_sub}"\n'
            )

        script = (
            "set -e\n"
            "TMP=$(mktemp -d /tmp/brfs-vm-XXXXXX)\n"
            "trap 'rm -rf \"$TMP\"' EXIT\n"
            "mkdir -p \"$TMP/stave\" \"$TMP/ws/kernel\" \"$TMP/ws/fs\"\n"
            f"tar -xJf {q_arch} -C \"$TMP/stave\"\n"
            "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
            f"cp -a {q_root}/fs/cow_flash \"$TMP/ws/fs/cow_flash\"\n"
            f"cp -a {q_root}/fs/cap_vfs \"$TMP/ws/fs/cap_vfs\"\n"
            f"cp -a {q_in}/hal_stub \"$TMP/ws/kernel/hal\"\n"
            f"cp -a {q_in}/oracle \"$TMP/ws/oracle\"\n"
            f"cp {q_in}/brfs_test.img \"$TMP/ws/brfs_test.img\"\n"
            "cd \"$TMP/ws\"\n"
            f"\"$STAVE\" check fs/cow_flash --target {q_target} --suggest\n"
            f"\"$STAVE\" check fs/cap_vfs --target {q_target} --suggest\n"
            f"\"$STAVE\" fmt fs/cow_flash --check\n"
            f"\"$STAVE\" fmt fs/cap_vfs --check\n"
            f"\"$STAVE\" dup fs/cow_flash --target {q_target}\n"
            f"\"$STAVE\" dup fs/cap_vfs --target {q_target}\n"
            f"\"$STAVE\" build oracle --target {q_target} -o \"$TMP/ws/oracle_bin\"\n"
            "\"$TMP/ws/oracle_bin\"\n"
            + "\n".join(mut_cases)
        )

        if platform.system() == "Linux":
            res = subprocess.run(["sh", "-c", script], capture_output=True)
        else:
            res = subprocess.run(["limactl", "shell", lima_vm, "--", "sh", "-c", script], capture_output=True)

        out = (res.stdout.decode("utf-8", errors="replace") + "\n" + res.stderr.decode("utf-8", errors="replace")).strip()
        assert res.returncode == 0, f"BRFS oracle/mutant run failed (rc={res.returncode}):\n{out}"
        assert "BRFS_ORACLE_OK" in out, f"missing BRFS_ORACLE_OK in output:\n{out}"
        killed = [line for line in out.splitlines() if line.startswith("MUTANT_KILLED:")]
        assert len(killed) == len(MUTANTS), f"expected {len(MUTANTS)} killed mutants, got {len(killed)}:\n{out}"
        return len(killed)


def main():
    check_hygiene()
    lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
    archive_path, target = locate_archive(platform.system(), lima_vm)
    with tempfile.TemporaryDirectory(prefix="brfs-pack-") as td:
        img_path = prepare_test_inputs(Path(td))
        killed = run_oracle_and_mutants_in_vm(archive_path, target, lima_vm, img_path)
    print(f"verify_brfs_mutants: roundtrip=PASS deterministic_tar_dir=PASS mutants_killed={killed}/{len(MUTANTS)} PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
