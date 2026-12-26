import argparse
from dataclasses import dataclass
import io
import json
import os
from pathlib import Path
import re
import shlex
import stat
import struct

MAX_ARCHIVE_ENTRIES = 4096
MAX_MEMBER_BYTES = 16 * 1024 * 1024
MAX_TOTAL_ARCHIVE_BYTES = 64 * 1024 * 1024
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]

ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
EM_AARCH64 = 183
ET_EXEC = 2
ET_DYN = 3

PT_NULL = 0
PT_LOAD = 1
PT_DYNAMIC = 2
PT_INTERP = 3
PT_TLS = 7
PT_GNU_STACK = 0x6474E551
PT_GNU_RELRO = 0x6474E552

PF_X = 1
PF_W = 2
PF_R = 4

SHT_RELA = 4
SHT_STRTAB = 3
SHT_DYNSYM = 11
SHT_RELR = 19

DT_NULL = 0
DT_NEEDED = 1
DT_PLTRELSZ = 2
DT_STRTAB = 5
DT_SYMTAB = 6
DT_RELA = 7
DT_RELASZ = 8
DT_RELAENT = 9
DT_PLTREL = 20
DT_JMPREL = 23
DT_RELRSZ = 35
DT_RELR = 36
DT_RELRENT = 37

R_AARCH64_NAMES = {
    0: "R_AARCH64_NONE",
    257: "R_AARCH64_ABS64",
    258: "R_AARCH64_ABS32",
    1024: "R_AARCH64_COPY",
    1025: "R_AARCH64_GLOB_DAT",
    1026: "R_AARCH64_JUMP_SLOT",
    1027: "R_AARCH64_RELATIVE",
    1028: "R_AARCH64_TLS_DTPMOD64",
    1029: "R_AARCH64_TLS_DTPREL64",
    1030: "R_AARCH64_TLS_TPREL64",
    1031: "R_AARCH64_TLSDESC",
    1032: "R_AARCH64_IRELATIVE",
}

SYMBOL_TO_SYSCALL = {
    "getcwd": "NR_GETCWD",
    "eventfd": "NR_EVENTFD2",
    "eventfd2": "NR_EVENTFD2",
    "epoll_create": "NR_EPOLL_CREATE1",
    "epoll_create1": "NR_EPOLL_CREATE1",
    "epoll_ctl": "NR_EPOLL_CTL",
    "epoll_wait": "NR_EPOLL_PWAIT",
    "epoll_pwait": "NR_EPOLL_PWAIT",
    "epoll_pwait2": "NR_EPOLL_PWAIT2",
    "dup": "NR_DUP",
    "dup2": "NR_DUP3",
    "dup3": "NR_DUP3",
    "fcntl": "NR_FCNTL",
    "fcntl64": "NR_FCNTL",
    "ioctl": "NR_IOCTL",
    "flock": "NR_FLOCK",
    "mkdirat": "NR_MKDIRAT",
    "mkdir": "NR_MKDIRAT",
    "unlinkat": "NR_UNLINKAT",
    "unlink": "NR_UNLINKAT",
    "rmdir": "NR_UNLINKAT",
    "ftruncate": "NR_FTRUNCATE",
    "ftruncate64": "NR_FTRUNCATE",
    "faccessat": "NR_FACCESSAT",
    "faccessat2": "NR_FACCESSAT2",
    "access": "NR_FACCESSAT",
    "chdir": "NR_CHDIR",
    "fchmod": "NR_FCHMOD",
    "fchmodat": "NR_FCHMODAT",
    "fchownat": "NR_FCHOWNAT",
    "fchown": "NR_FCHOWN",
    "openat": "NR_OPENAT",
    "openat64": "NR_OPENAT",
    "open": "NR_OPENAT",
    "open64": "NR_OPENAT",
    "close": "NR_CLOSE",
    "pipe2": "NR_PIPE2",
    "pipe": "NR_PIPE2",
    "getdents64": "NR_GETDENTS64",
    "lseek": "NR_LSEEK",
    "lseek64": "NR_LSEEK",
    "read": "NR_READ",
    "write": "NR_WRITE",
    "readv": "NR_READV",
    "writev": "NR_WRITEV",
    "pread64": "NR_PREAD64",
    "pread": "NR_PREAD64",
    "pwrite64": "NR_PWRITE64",
    "pwrite": "NR_PWRITE64",
    "preadv": "NR_PREADV",
    "preadv64": "NR_PREADV",
    "pwritev": "NR_PWRITEV",
    "pwritev64": "NR_PWRITEV",
    "sendfile": "NR_SENDFILE",
    "pselect6": "NR_PSELECT6",
    "ppoll": "NR_PPOLL",
    "poll": "NR_PPOLL",
    "signalfd": "NR_SIGNALFD4",
    "signalfd4": "NR_SIGNALFD4",
    "vmsplice": "NR_VMSPLICE",
    "splice": "NR_SPLICE",
    "tee": "NR_TEE",
    "readlinkat": "NR_READLINKAT",
    "readlink": "NR_READLINKAT",
    "newfstatat": "NR_NEWFSTATAT",
    "fstatat64": "NR_NEWFSTATAT",
    "fstat": "NR_FSTAT",
    "fstat64": "NR_FSTAT",
    "fsync": "NR_FSYNC",
    "fdatasync": "NR_FDATASYNC",
    "timerfd_create": "NR_TIMERFD_CREATE",
    "timerfd_settime": "NR_TIMERFD_SETTIME",
    "timerfd_gettime": "NR_TIMERFD_GETTIME",
    "utimensat": "NR_UTIMENSAT",
    "exit": "NR_EXIT",
    "_exit": "NR_EXIT_GROUP",
    "exit_group": "NR_EXIT_GROUP",
    "set_tid_address": "NR_SET_TID_ADDRESS",
    "futex": "NR_FUTEX",
    "set_robust_list": "NR_SET_ROBUST_LIST",
    "get_robust_list": "NR_GET_ROBUST_LIST",
    "nanosleep": "NR_NANOSLEEP",
    "clock_gettime": "NR_CLOCK_GETTIME",
    "clock_getres": "NR_CLOCK_GETRES",
    "clock_nanosleep": "NR_CLOCK_NANOSLEEP",
    "sched_getaffinity": "NR_SCHED_GETAFFINITY",
    "sched_yield": "NR_SCHED_YIELD",
    "kill": "NR_KILL",
    "tgkill": "NR_TGKILL",
    "sigaltstack": "NR_SIGALTSTACK",
    "sigaction": "NR_RT_SIGACTION",
    "rt_sigaction": "NR_RT_SIGACTION",
    "sigprocmask": "NR_RT_SIGPROCMASK",
    "pthread_sigmask": "NR_RT_SIGPROCMASK",
    "rt_sigprocmask": "NR_RT_SIGPROCMASK",
    "rt_sigtimedwait": "NR_RT_SIGTIMEDWAIT",
    "rt_sigreturn": "NR_RT_SIGRETURN",
    "uname": "NR_UNAME",
    "getrlimit": "NR_GETRLIMIT",
    "setrlimit": "NR_SETRLIMIT",
    "getrusage": "NR_GETRUSAGE",
    "umask": "NR_UMASK",
    "prctl": "NR_PRCTL",
    "gettimeofday": "NR_GETTIMEOFDAY",
    "getpid": "NR_GETPID",
    "getppid": "NR_GETPPID",
    "getuid": "NR_GETUID",
    "geteuid": "NR_GETEUID",
    "getgid": "NR_GETGID",
    "getegid": "NR_GETEGID",
    "gettid": "NR_GETTID",
    "sysinfo": "NR_SYSINFO",
    "socket": "NR_SOCKET",
    "socketpair": "NR_SOCKETPAIR",
    "bind": "NR_BIND",
    "listen": "NR_LISTEN",
    "accept": "NR_ACCEPT",
    "connect": "NR_CONNECT",
    "getsockname": "NR_GETSOCKNAME",
    "getpeername": "NR_GETPEERNAME",
    "sendto": "NR_SENDTO",
    "send": "NR_SENDTO",
    "recvfrom": "NR_RECVFROM",
    "recv": "NR_RECVFROM",
    "setsockopt": "NR_SETSOCKOPT",
    "getsockopt": "NR_GETSOCKOPT",
    "shutdown": "NR_SHUTDOWN",
    "sendmsg": "NR_SENDMSG",
    "recvmsg": "NR_RECVMSG",
    "brk": "NR_BRK",
    "sbrk": "NR_BRK",
    "munmap": "NR_MUNMAP",
    "mremap": "NR_MREMAP",
    "clone": "NR_CLONE",
    "pthread_create": "NR_CLONE",
    "execve": "NR_EXECVE",
    "mmap": "NR_MMAP",
    "mmap64": "NR_MMAP",
    "mprotect": "NR_MPROTECT",
    "msync": "NR_MSYNC",
    "mincore": "NR_MINCORE",
    "madvise": "NR_MADVISE",
    "accept4": "NR_ACCEPT4",
    "wait4": "NR_WAIT4",
    "waitpid": "NR_WAIT4",
    "prlimit64": "NR_PRLIMIT64",
    "renameat2": "NR_RENAMEAT2",
    "renameat": "NR_RENAMEAT2",
    "getrandom": "NR_GETRANDOM",
    "memfd_create": "NR_MEMFD_CREATE",
    "statx": "NR_STATX",
    "rseq": "NR_RSEQ",
    "clone3": "NR_CLONE3",
    "io_uring_setup": "NR_IO_URING_SETUP",
    "io_uring_enter": "NR_IO_URING_ENTER",
    "io_uring_register": "NR_IO_URING_REGISTER",
    "seccomp": "NR_SECCOMP",
    "bpf": "NR_BPF",
    "userfaultfd": "NR_USERFAULTFD",
    "pidfd_open": "NR_PIDFD_OPEN",
    "pidfd_send_signal": "NR_PIDFD_SEND_SIGNAL",
    "inotify_init1": "NR_INOTIFY_INIT1",
    "inotify_add_watch": "NR_INOTIFY_ADD_WATCH",
    "shmget": "NR_SHMGET",
    "shmat": "NR_SHMAT",
    "shmdt": "NR_SHMDT",
    "shmctl": "NR_SHMCTL",
    "membarrier": "NR_MEMBARRIER",
    "copy_file_range": "NR_COPY_FILE_RANGE",
    "close_range": "NR_CLOSE_RANGE",
    "landlock_create_ruleset": "NR_LANDLOCK_CREATE_RULESET",
    "landlock_restrict_self": "NR_LANDLOCK_RESTRICT_SELF",
    "process_vm_readv": "NR_PROCESS_VM_READV",
    "process_vm_writev": "NR_PROCESS_VM_WRITEV",
    "sched_setaffinity": "NR_SCHED_SETAFFINITY",
    "sched_setscheduler": "NR_SCHED_SETSCHEDULER",
    "sched_getscheduler": "NR_SCHED_GETSCHEDULER",
    "set_mempolicy": "NR_SET_MEMPOLICY",
    "get_mempolicy": "NR_GET_MEMPOLICY",
    "mlock": "NR_MLOCK",
    "munlock": "NR_MUNLOCK",
    "ptrace": "NR_PTRACE",
    "setns": "NR_SETNS",
    "unshare": "NR_UNSHARE",
    "capget": "NR_CAPGET",
    "capset": "NR_CAPSET",
    "chroot": "NR_CHROOT",
    "pivot_root": "NR_PIVOT_ROOT",
    "mount": "NR_MOUNT",
    "umount2": "NR_UMOUNT2",
    "personality": "NR_PERSONALITY",
    "preadv2": "NR_PREADV2",
    "pwritev2": "NR_PWRITEV2",
    "fstatfs": "NR_FSTATFS",
    "statfs": "NR_STATFS",
    "sysfs": "NR_SYSFS",
    "getpriority": "NR_GETPRIORITY",
    "setpriority": "NR_SETPRIORITY",
    "times": "NR_TIMES",
    "getitimer": "NR_GETITIMER",
    "setitimer": "NR_SETITIMER",
    "symlinkat": "NR_SYMLINKAT",
    "linkat": "NR_LINKAT",
    "truncate": "NR_TRUNCATE",
    "fallocate": "NR_FALLOCATE",
    "fadvise64": "NR_FADVISE64",
    "mknodat": "NR_MKNODAT",
}

KNOWN_WAYLAND_GLOBALS = (
    "wl_compositor",
    "wl_shm",
    "xdg_wm_base",
    "wl_seat",
    "wl_output",
    "wl_subcompositor",
    "wl_data_device_manager",
    "zwp_linux_dmabuf_v1",
    "zwp_text_input_manager_v3",
    "zwp_text_input_manager_v1",
    "zwp_pointer_constraints_v1",
    "zwp_relative_pointer_manager_v1",
    "zwp_keyboard_shortcuts_inhibit_manager_v1",
    "zwp_idle_inhibit_manager_v1",
    "zxdg_decoration_manager_v1",
    "zxdg_exporter_v2",
    "zxdg_importer_v2",
    "wp_viewporter",
    "wp_fractional_scale_manager_v1",
    "wp_presentation",
    "wp_linux_drm_syncobj_manager_v1",
    "xdg_activation_v1",
    "gtk_primary_selection_device_manager",
    "zwp_primary_selection_device_manager_v1",
)

WAYLAND_OPCODE_PREFIXES = (
    "wl_display.",
    "wl_registry.",
    "wl_compositor.",
    "wl_shm.",
    "wl_shm_pool.",
    "wl_buffer.",
    "wl_surface.",
    "wl_seat.",
    "wl_pointer.",
    "wl_keyboard.",
    "wl_touch.",
    "xdg_wm_base.",
    "xdg_surface.",
    "xdg_toplevel.",
    "xdg_popup.",
    "zwp_linux_dmabuf_v1.",
    "zwp_linux_buffer_params_v1.",
    "wl_subcompositor.",
    "wl_data_device_manager.",
    "wp_viewporter.",
)

DAEMON_SYSCALL_BACKING = {
    "NR_OPENAT": "daemon.dispatch_vfs_openat",
    "NR_PREAD64": "daemon.dispatch_vfs_pread64",
    "NR_READ": "daemon.dispatch_vfs_read",
    "NR_WRITE": "daemon.dispatch_vfs_write",
    "NR_FSTAT": "daemon.dispatch_vfs_fstat",
    "NR_NEWFSTATAT": "daemon.dispatch_vfs_newfstatat",
    "NR_GETDENTS64": "daemon.dispatch_vfs_getdents64",
    "NR_MKDIRAT": "daemon.dispatch_vfs_mkdirat",
    "NR_UNLINKAT": "daemon.dispatch_vfs_unlinkat",
    "NR_RENAMEAT2": "daemon.dispatch_vfs_renameat2",
    "NR_MMAP": "daemon.dispatch_vfs_mmap_private",
    "NR_MUNMAP": "daemon.vma_munmap_backed",
    "NR_MPROTECT": "daemon.vma_mprotect_backed",
    "NR_CLONE": "daemon.dispatch_clone_thread",
    "NR_FUTEX": "daemon.dispatch_futex_op",
    "NR_SOCKETPAIR": "daemon.dispatch_socketpair_unix_rt",
    "NR_SOCKET": "daemon.dispatch_socket_create",
    "NR_BIND": "daemon.dispatch_socket_bind",
    "NR_LISTEN": "daemon.dispatch_socket_listen",
    "NR_SETSOCKOPT": "daemon.dispatch_socket_setsockopt",
    "NR_CONNECT": "daemon.dispatch_socket_connect",
    "NR_ACCEPT": "daemon.dispatch_socket_accept",
    "NR_ACCEPT4": "daemon.dispatch_socket_accept",
    "NR_SENDTO": "daemon.dispatch_socket_sendto",
    "NR_RECVFROM": "daemon.dispatch_socket_recvfrom",
    "NR_MEMFD_CREATE": "daemon.dispatch_memfd_create_with_arena",
    "NR_SENDMSG": "daemon.dispatch_scm_rights_sendmsg",
    "NR_RECVMSG": "daemon.dispatch_wl_shm_recvmsg_and_composite",
    "NR_CLOSE": "daemon.dispatch_close_fd",
}


def _parse_int_const(text, name):
    m = re.search(rf"pub\s+const\s+{re.escape(name)}\s*:\s*(?:usize|u64|u32)\s*=\s*([0-9_xXa-fA-F]+)(?:usize|u64|u32)?;", text)
    if not m:
        raise RuntimeError(f"missing constant {name}")
    raw = m.group(1).replace("_", "")
    return int(raw, 0)


def load_brace_os_spec():
    nr_text = (ROOT / "linuxd" / "src" / "nr.stv").read_text(encoding="utf-8")
    dispatch_text = (ROOT / "linuxd" / "src" / "dispatch.stv").read_text(encoding="utf-8")
    daemon_text = (ROOT / "linuxd" / "src" / "daemon.stv").read_text(encoding="utf-8")
    vma_text = (ROOT / "linuxd" / "src" / "vma_fork.stv").read_text(encoding="utf-8")
    procfs_text = (ROOT / "linuxd" / "src" / "procfs.stv").read_text(encoding="utf-8")
    elf_loader_text = (ROOT / "linuxd" / "src" / "elf_loader.stv").read_text(encoding="utf-8")
    dyn_reloc_text = (ROOT / "linuxd" / "src" / "dyn_reloc.stv").read_text(encoding="utf-8")
    slab_text = (ROOT / "kernel" / "core" / "src" / "slab.stv").read_text(encoding="utf-8")
    ir_elf_text = (ROOT / "dex" / "ir2a64" / "src" / "elf64.stv").read_text(encoding="utf-8")
    cow_text = (ROOT / "fs" / "cow_flash" / "src" / "lib.stv").read_text(encoding="utf-8")
    wl_shm_text = (ROOT / "shell" / "brace_shell" / "src" / "wl_shm.stv").read_text(encoding="utf-8")
    wire_text = (ROOT / "ui" / "brace_ui" / "src" / "wayland_wire.stv").read_text(encoding="utf-8")

    declared_nr = {}
    for m in re.finditer(r"pub\s+const\s+(NR_[A-Z0-9_]+)\s*:\s*usize\s*=\s*(\d+)\s*;", nr_text):
        declared_nr[m.group(1)] = int(m.group(2))

    dispatched_nr = set()
    fn_start = dispatch_text.find("pub fn dispatch_syscall(")
    fn_end = dispatch_text.find("pub fn dispatch_with_restart(")
    dispatch_body = dispatch_text[fn_start:fn_end] if fn_start >= 0 and fn_end > fn_start else dispatch_text
    branch_chunks = re.split(r"(?:^|\n)    (?:\}\s*else\s+)?if\s+", dispatch_body)
    for chunk in branch_chunks[1:]:
        brace_idx = chunk.find("{")
        if brace_idx < 0:
            continue
        cond = chunk[:brace_idx]
        arm_body = chunk[brace_idx:]
        next_else = arm_body.find("\n    } else")
        if next_else >= 0:
            arm_body = arm_body[:next_else + 1]
        if re.search(r"return\s+-nr\.ENOSYS\s*;\s*\}?\s*$", arm_body.strip()):
            continue
        for m in re.finditer(r"\bnr\.(NR_[A-Z0-9_]+)\b", cond):
            if m.group(1) in declared_nr:
                dispatched_nr.add(m.group(1))

    daemon_wired_nr = set(DAEMON_SYSCALL_BACKING.keys()) & set(declared_nr.keys())

    supported_relocs = set()
    reloc_consts = {}
    for m in re.finditer(r"pub\s+const\s+(R_AARCH64_[A-Z0-9_]+)\s*:\s*u32\s*=\s*(\d+)u32\s*;", dyn_reloc_text):
        reloc_consts[m.group(1)] = int(m.group(2))
    apply_fn_m = re.search(r"pub\s+fn\s+apply_aarch64_rela_with_tls\b.*?\n\}", dyn_reloc_text, re.S)
    apply_body = apply_fn_m.group(0) if apply_fn_m else dyn_reloc_text
    for cname, cval in reloc_consts.items():
        if cname in apply_body:
            supported_relocs.add(cval)

    supported_dt_tags = set()
    dt_consts = {}
    for m in re.finditer(r"pub\s+const\s+(DT_[A-Z0-9_]+)\s*:\s*u64\s*=\s*(\d+)u64\s*;", dyn_reloc_text):
        dt_consts[m.group(1)] = int(m.group(2))
    parse_dyn_m = re.search(r"pub\s+fn\s+parse_dynamic_rela_info\b.*?\n\}", dyn_reloc_text, re.S)
    parse_dyn_body = parse_dyn_m.group(0) if parse_dyn_m else ""
    for dname, dval in dt_consts.items():
        if dname in parse_dyn_body:
            supported_dt_tags.add(dname)

    supported_wl_globals = set()
    if "GLOBAL_NAME_WL_COMPOSITOR" in wl_shm_text:
        supported_wl_globals.add("wl_compositor")
    if "GLOBAL_NAME_WL_SHM" in wl_shm_text:
        supported_wl_globals.add("wl_shm")
    if "GLOBAL_NAME_XDG_WM_BASE" in wl_shm_text:
        supported_wl_globals.add("xdg_wm_base")
    if "GLOBAL_NAME_WL_SEAT" in wl_shm_text:
        supported_wl_globals.add("wl_seat")

    supported_wl_opcodes = set()
    opcode_map = {
        "WL_DISPLAY_SYNC": "wl_display.sync",
        "WL_DISPLAY_GET_REGISTRY": "wl_display.get_registry",
        "WL_REGISTRY_BIND": "wl_registry.bind",
        "WL_COMPOSITOR_CREATE_SURFACE": "wl_compositor.create_surface",
        "WL_SHM_CREATE_POOL": "wl_shm.create_pool",
        "WL_SHM_POOL_CREATE_BUFFER": "wl_shm_pool.create_buffer",
        "WL_SHM_POOL_DESTROY": "wl_shm_pool.destroy",
        "WL_SHM_POOL_RESIZE": "wl_shm_pool.resize",
        "WL_BUFFER_DESTROY": "wl_buffer.destroy",
        "WL_SURFACE_DESTROY": "wl_surface.destroy",
        "WL_SURFACE_ATTACH": "wl_surface.attach",
        "WL_SURFACE_DAMAGE": "wl_surface.damage",
        "WL_SURFACE_COMMIT": "wl_surface.commit",
        "WL_SURFACE_DAMAGE_BUFFER": "wl_surface.damage_buffer",
        "WL_SEAT_GET_POINTER": "wl_seat.get_pointer",
        "WL_SEAT_GET_KEYBOARD": "wl_seat.get_keyboard",
        "WL_SEAT_GET_TOUCH": "wl_seat.get_touch",
        "XDG_WM_BASE_GET_XDG_SURFACE": "xdg_wm_base.get_xdg_surface",
        "XDG_WM_BASE_PONG": "xdg_wm_base.pong",
        "XDG_SURFACE_DESTROY": "xdg_surface.destroy",
        "XDG_SURFACE_GET_TOPLEVEL": "xdg_surface.get_toplevel",
        "XDG_SURFACE_ACK_CONFIGURE": "xdg_surface.ack_configure",
        "XDG_TOPLEVEL_DESTROY": "xdg_toplevel.destroy",
    }
    combined_wl = wl_shm_text + "\n" + wire_text
    for cname, op_name in opcode_map.items():
        if cname in wl_shm_text and cname in combined_wl:
            supported_wl_opcodes.add(op_name)

    max_phys_pages = _parse_int_const(slab_text, "MAX_PHYS_PAGES")
    page_bytes = _parse_int_const(slab_text, "PAGE_BYTES")
    max_mapped_pages = _parse_int_const(daemon_text, "MAX_MAPPED_PAGES")
    max_vma_regions = _parse_int_const(vma_text, "MAX_VMAS")
    max_fds = _parse_int_const(procfs_text, "MAX_FDS")
    max_procs = _parse_int_const(daemon_text, "MAX_PROCS")
    ir2a64_max_elf_bytes = _parse_int_const(ir_elf_text, "MAX_ELF_BYTES")
    el0_user_limit = _parse_int_const(elf_loader_text, "EL0_USER_LIMIT")
    max_load_segs = _parse_int_const(elf_loader_text, "MAX_LOAD_SEGS")

    brfs_block_bytes = _parse_int_const(cow_text, "BRFS_BLOCK_BYTES")
    brfs_max_inodes = _parse_int_const(cow_text, "BRFS_MAX_INODES")
    brfs_max_dir_entries = _parse_int_const(cow_text, "MAX_DIR_ENTRIES")
    brfs_max_extents = _parse_int_const(cow_text, "BRFS_MAX_EXTENTS")
    brfs_max_name_len = _parse_int_const(cow_text, "MAX_NAME_LEN")
    brfs_data_start_block = _parse_int_const(cow_text, "BRFS_DATA_START_BLOCK")

    linuxd_max_elf_bytes = max_mapped_pages * page_bytes
    slab_phys_bytes = max_phys_pages * page_bytes

    return {
        "declared_nr": declared_nr,
        "dispatched_nr": dispatched_nr,
        "daemon_wired_nr": daemon_wired_nr,
        "supported_relocs": supported_relocs,
        "supported_dt_tags": supported_dt_tags,
        "supported_wl_globals": supported_wl_globals,
        "supported_wl_opcodes": supported_wl_opcodes,
        "limits": {
            "MAX_ELF_BYTES": linuxd_max_elf_bytes,
            "IR2A64_MAX_ELF_BYTES": ir2a64_max_elf_bytes,
            "SLAB_PHYS_BYTES": slab_phys_bytes,
            "MAX_PHYS_PAGES": max_phys_pages,
            "MAX_MAPPED_PAGES": max_mapped_pages,
            "MAX_VMA_REGIONS": max_vma_regions,
            "MAX_FDS": max_fds,
            "MAX_PROCS": max_procs,
            "MAX_LOAD_SEGS": max_load_segs,
            "EL0_USER_LIMIT": el0_user_limit,
            "BRFS_BLOCK_BYTES": brfs_block_bytes,
            "BRFS_MAX_INODES": brfs_max_inodes,
            "BRFS_MAX_USER_INODES": brfs_max_inodes - 1,
            "BRFS_MAX_DIR_ENTRIES": brfs_max_dir_entries,
            "BRFS_MAX_EXTENTS": brfs_max_extents,
            "BRFS_MAX_NAME_LEN": brfs_max_name_len,
            "BRFS_DATA_START_BLOCK": brfs_data_start_block,
        },
        "elf_loader_checks_pt_gnu_stack": ("PT_GNU_STACK" in elf_loader_text),
        "elf_loader_handles_pt_interp": ("PT_INTERP" in elf_loader_text),
        "elf_loader_handles_pt_tls": ("PT_TLS" in elf_loader_text),
        "elf_loader_handles_pt_gnu_relro": ("PT_GNU_RELRO" in elf_loader_text),
        "wl_shm_formats": ["ARGB8888", "XRGB8888"],
    }


def audit_git_clean():
    res = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=ROOT,
        capture_output=True,
        check=True,
    )
    entries = [e.decode("utf-8", errors="replace") for e in res.stdout.split(b"\0") if e]
    violations = []
    forbidden_exts = (".deb", ".rpm", ".appimage", ".so")
    image_exts = (".png", ".jpg", ".jpeg", ".ico", ".webp")
    for rel in entries:
        low = rel.lower()
        if "brave" in low:
            violations.append(f"forbidden brave path in git tree: {rel}")
            continue
        if any(low.endswith(ext) for ext in forbidden_exts):
            violations.append(f"forbidden package/shared-lib binary in git tree: {rel}")
            continue
        if any(low.endswith(ext) for ext in image_exts):
            violations.append(f"forbidden PNG/raster logo asset in git tree: {rel}")
            continue
        full = ROOT / rel
        if full.is_file() and not full.is_symlink():
            try:
                sz = full.stat().st_size
                with open(full, "rb") as fh:
                    head = fh.read(4)
                if head == ELF_MAGIC:
                    violations.append(f"forbidden ELF binary in git tree: {rel}")
                elif low.endswith(".svg") and rel != "assets/logo.svg":
                    violations.append(f"unexpected svg logo asset in git tree: {rel}")
                elif sz > 524288 and not rel.endswith((".stv", ".lean", ".py", ".md", ".txt", ".json", ".toml")):
                    violations.append(f"forbidden large binary asset ({sz} bytes) in git tree: {rel}")
            except OSError:
                pass
    return {
        "clean": len(violations) == 0,
        "files_checked": len(entries),
        "violations": violations,
    }


def _vaddr_to_offset(loads, va):
    for p_offset, p_vaddr, p_filesz, _is_x in loads:
        if p_filesz > 0 and p_vaddr <= va < p_vaddr + p_filesz:
            return p_offset + (va - p_vaddr)
    return None


def _read_cstr(data, off):
    if off is None or off < 0 or off >= len(data):
        return ""
    end = data.find(b"\x00", off, min(len(data), off + 512))
    if end < 0:
        return ""
    return data[off:end].decode("utf-8", errors="replace")


def _align_up_4k(v):
    return (v + 4095) & ~4095


def inspect_elf_bytes(rel_path, data, spec):
    if len(data) < 64 or data[:4] != ELF_MAGIC:
        return None
    ei_class = data[4]
    ei_data = data[5]
    if ei_class != ELFCLASS64 or ei_data != ELFDATA2LSB:
        return {
            "path": rel_path,
            "file_bytes": len(data),
            "valid_elf64_le": False,
            "error": f"unsupported ELF class={ei_class} data={ei_data}",
        }
    e_type, e_machine, _e_ver, e_entry, e_phoff, e_shoff, _e_flags, _e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    if e_machine != EM_AARCH64:
        return {
            "path": rel_path,
            "file_bytes": len(data),
            "valid_elf64_le": True,
            "is_aarch64": False,
            "e_type": e_type,
            "e_machine": e_machine,
            "error": f"non-aarch64 ELF machine={e_machine}",
        }

    loads = []
    pt_load_segments = []
    page_ranges = []
    pt_interp = ""
    pt_interp_count = 0
    has_pt_tls = False
    pt_tls_count = 0
    pt_tls_info = None
    has_pt_gnu_stack = False
    pt_gnu_stack_exec = False
    has_pt_gnu_relro = False
    pt_gnu_relro_count = 0
    pt_gnu_relro_range = None
    dyn_phdr = None
    wx_violations = []
    elf_violations = []
    mapped_pages = 0

    lim = spec["limits"]
    max_load_segs = lim["MAX_LOAD_SEGS"]
    el0_user_limit = lim["EL0_USER_LIMIT"]

    if e_phoff + e_phnum * e_phentsize > len(data):
        elf_violations.append(f"{rel_path}: truncated program header table")

    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        if off + 56 > len(data):
            break
        p_type, p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from("<IIQQQQQQ", data, off)
        if p_type == PT_LOAD:
            is_r = (p_flags & PF_R) != 0
            is_w = (p_flags & PF_W) != 0
            is_x = (p_flags & PF_X) != 0
            is_wx = is_w and is_x
            if is_wx:
                wx_violations.append(f"{rel_path}: PT_LOAD[{i}] has PF_W|PF_X at vaddr=0x{p_vaddr:x}")
            if p_filesz > p_memsz:
                elf_violations.append(f"{rel_path}: PT_LOAD[{i}] p_filesz > p_memsz")
            if p_filesz > 0 and p_offset + p_filesz > len(data):
                elf_violations.append(f"{rel_path}: PT_LOAD[{i}] file extent out of bounds")
            if p_vaddr >= el0_user_limit or p_memsz > el0_user_limit or p_vaddr + p_memsz > el0_user_limit:
                elf_violations.append(f"{rel_path}: PT_LOAD[{i}] exceeds EL0_USER_LIMIT")
            lo = p_vaddr & ~4095
            hi = _align_up_4k(p_vaddr + p_memsz)
            pages = max(0, (hi - lo) // 4096) if p_memsz > 0 else 0
            mapped_pages += pages
            if p_memsz > 0:
                page_ranges.append((lo, hi, is_w, is_x, i))
            loads.append((p_offset, p_vaddr, p_filesz, is_x))
            pt_load_segments.append({
                "index": i,
                "flags": ("R" if is_r else "-") + ("W" if is_w else "-") + ("X" if is_x else "-"),
                "vaddr": p_vaddr,
                "offset": p_offset,
                "filesz": p_filesz,
                "memsz": p_memsz,
                "align": p_align,
                "pages": pages,
                "wx_violation": is_wx,
            })
        elif p_type == PT_INTERP:
            pt_interp_count += 1
            if pt_interp_count > 1:
                elf_violations.append(f"{rel_path}: duplicate PT_INTERP header")
            if p_filesz == 0 or p_offset + p_filesz > len(data):
                elf_violations.append(f"{rel_path}: PT_INTERP out of bounds")
            else:
                pt_interp = data[p_offset:p_offset + p_filesz].split(b"\x00", 1)[0].decode("utf-8", errors="replace")
        elif p_type == PT_TLS:
            pt_tls_count += 1
            if pt_tls_count > 1:
                elf_violations.append(f"{rel_path}: duplicate PT_TLS header")
            if p_filesz > p_memsz or (p_filesz > 0 and p_offset + p_filesz > len(data)):
                elf_violations.append(f"{rel_path}: PT_TLS bounds invalid")
            has_pt_tls = True
            pt_tls_info = {"filesz": p_filesz, "memsz": p_memsz, "align": p_align}
        elif p_type == PT_GNU_STACK:
            has_pt_gnu_stack = True
            if (p_flags & PF_X) != 0:
                pt_gnu_stack_exec = True
                wx_violations.append(f"{rel_path}: PT_GNU_STACK has PF_X (executable stack violates --jitless W^X)")
        elif p_type == PT_GNU_RELRO:
            pt_gnu_relro_count += 1
            if pt_gnu_relro_count > 1:
                elf_violations.append(f"{rel_path}: duplicate PT_GNU_RELRO header")
            has_pt_gnu_relro = True
            pt_gnu_relro_range = {"vaddr": p_vaddr, "memsz": p_memsz}
        elif p_type == PT_DYNAMIC:
            dyn_phdr = (p_offset, p_filesz)

    if len(pt_load_segments) > max_load_segs:
        elf_violations.append(f"{rel_path}: PT_LOAD count {len(pt_load_segments)} exceeds MAX_LOAD_SEGS ({max_load_segs})")

    for ai in range(len(page_ranges)):
        lo_a, hi_a, w_a, x_a, idx_a = page_ranges[ai]
        for bi in range(ai + 1, len(page_ranges)):
            lo_b, hi_b, w_b, x_b, idx_b = page_ranges[bi]
            if lo_a < hi_b and lo_b < hi_a:
                if (w_a and x_b) or (x_a and w_b):
                    wx_violations.append(
                        f"{rel_path}: PT_LOAD[{idx_a}] and PT_LOAD[{idx_b}] share 4KiB page with cross-segment W|X"
                    )
                else:
                    elf_violations.append(
                        f"{rel_path}: PT_LOAD[{idx_a}] and PT_LOAD[{idx_b}] overlap on 4KiB page range"
                    )

    if has_pt_gnu_relro and pt_gnu_relro_range is not None:
        r_start = pt_gnu_relro_range["vaddr"]
        r_sz = pt_gnu_relro_range["memsz"]
        r_end = r_start + r_sz
        relro_contained = False
        for seg in pt_load_segments:
            if "W" in seg["flags"] and seg["memsz"] > 0:
                s_start = seg["vaddr"]
                s_end = s_start + seg["memsz"]
                if r_sz > 0 and r_start >= s_start and r_end <= s_end:
                    relro_contained = True
                    break
        if not relro_contained:
            elf_violations.append(f"{rel_path}: PT_GNU_RELRO range [0x{r_start:x}, 0x{r_end:x}) not contained in a writable PT_LOAD")

    dt_needed = []
    reloc_types = set()
    unsupported_relocs = set()
    has_dt_relr = False
    needed_str_offs = []
    dyn_strtab_va = None
    dyn_rela_va = None
    dyn_rela_sz = 0
    dyn_rela_ent = 24
    dyn_jmprel_va = None
    dyn_pltrel_sz = 0
    dyn_pltrel_is_rela = False

    if dyn_phdr is not None:
        d_off, d_sz = dyn_phdr
        pos = d_off
        end = min(len(data), d_off + d_sz)
        while pos + 16 <= end:
            d_tag, d_val = struct.unpack_from("<qQ", data, pos)
            pos += 16
            if d_tag == DT_NULL:
                break
            elif d_tag == DT_NEEDED:
                needed_str_offs.append(d_val)
            elif d_tag == DT_STRTAB:
                dyn_strtab_va = d_val
            elif d_tag == DT_RELA:
                dyn_rela_va = d_val
            elif d_tag == DT_RELASZ:
                dyn_rela_sz = d_val
            elif d_tag == DT_RELAENT:
                dyn_rela_ent = d_val if d_val >= 24 else 24
            elif d_tag == DT_JMPREL:
                dyn_jmprel_va = d_val
            elif d_tag == DT_PLTRELSZ:
                dyn_pltrel_sz = d_val
            elif d_tag == DT_PLTREL:
                dyn_pltrel_is_rela = (d_val == DT_RELA)
            elif d_tag == DT_RELR or d_tag == DT_RELRSZ:
                if d_val != 0:
                    has_dt_relr = True

    sections = []
    shstr_data = b""
    if e_shoff != 0 and e_shnum > 0 and e_shentsize >= 64 and e_shoff + e_shnum * e_shentsize <= len(data):
        for i in range(e_shnum):
            soff = e_shoff + i * e_shentsize
            sh_name, sh_type, _sh_flags, _sh_addr, sh_offset, sh_size, sh_link, _sh_info, _sh_addralign, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", data, soff)
            sections.append((sh_name, sh_type, sh_offset, sh_size, sh_link, sh_entsize))
        if e_shstrndx < len(sections):
            _, _, so, ss, _, _ = sections[e_shstrndx]
            if so + ss <= len(data):
                shstr_data = data[so:so + ss]

    if dyn_strtab_va is not None:
        str_off = _vaddr_to_offset(loads, dyn_strtab_va)
        if str_off is not None:
            for noff in needed_str_offs:
                s = _read_cstr(data, str_off + noff)
                if s:
                    dt_needed.append(s)

    def _scan_rela_region(file_off, total_sz, ent_sz):
        if file_off is None or ent_sz < 24 or file_off < 0 or file_off + total_sz > len(data):
            return
        cur = file_off
        limit = file_off + total_sz
        while cur + 24 <= limit:
            _r_off, r_info, _r_add = struct.unpack_from("<QQq", data, cur)
            rtype = r_info & 0xFFFFFFFF
            reloc_types.add(rtype)
            if rtype not in spec["supported_relocs"]:
                unsupported_relocs.add(rtype)
            cur += ent_sz

    if dyn_rela_va is not None and dyn_rela_sz > 0:
        _scan_rela_region(_vaddr_to_offset(loads, dyn_rela_va), dyn_rela_sz, dyn_rela_ent)
    if dyn_jmprel_va is not None and dyn_pltrel_sz > 0 and dyn_pltrel_is_rela:
        _scan_rela_region(_vaddr_to_offset(loads, dyn_jmprel_va), dyn_pltrel_sz, 24)

    imported_symbols = set()
    str_candidates = set()

    for sh_name, sh_type, sh_offset, sh_size, sh_link, sh_entsize in sections:
        if sh_type == SHT_RELA and sh_offset + sh_size <= len(data):
            _scan_rela_region(sh_offset, sh_size, sh_entsize if sh_entsize >= 24 else 24)
        elif sh_type == SHT_RELR and sh_size > 0:
            has_dt_relr = True
        elif sh_type == SHT_DYNSYM and sh_offset + sh_size <= len(data) and sh_link < len(sections):
            _, _, l_off, l_sz, _, _ = sections[sh_link]
            if l_off + l_sz <= len(data):
                str_slice = data[l_off:l_off + l_sz]
                if not dt_needed and needed_str_offs:
                    for noff in needed_str_offs:
                        s = _read_cstr(str_slice, noff)
                        if s:
                            dt_needed.append(s)
                ent = sh_entsize if sh_entsize >= 24 else 24
                pos = sh_offset
                end = sh_offset + sh_size
                while pos + 24 <= end:
                    st_name, _st_info, _st_other, st_shndx, _st_val, _st_sz = struct.unpack_from("<IBBHQQ", data, pos)
                    if st_shndx == 0 and st_name > 0:
                        sym = _read_cstr(str_slice, st_name)
                        if sym:
                            sym_clean = sym.split("@", 1)[0]
                            imported_symbols.add(sym_clean)
                    pos += ent
        elif sh_type == SHT_STRTAB and sh_offset + sh_size <= len(data):
            if len(shstr_data) == 0 or sh_offset != sections[e_shstrndx][2]:
                for raw_s in data[sh_offset:sh_offset + min(sh_size, 2 * 1024 * 1024)].split(b"\x00"):
                    if 3 <= len(raw_s) <= 96:
                        try:
                            dec = raw_s.decode("ascii")
                            str_candidates.add(dec)
                        except UnicodeDecodeError:
                            pass

    for token in re.findall(rb"[A-Za-z_][A-Za-z0-9_.]{2,64}", data[:min(len(data), 8 * 1024 * 1024)]):
        dec = token.decode("ascii", errors="ignore")
        if dec.startswith(("wl_", "xdg_", "zwp_", "zwlr_", "wp_", "gtk_primary")):
            str_candidates.add(dec)

    has_sht_dynsym = any(sh_type == SHT_DYNSYM for _, sh_type, _, _, _, _ in sections)
    svc_insn_count = 0
    for p_offset, _p_vaddr, p_filesz, is_x in loads:
        if is_x and p_filesz >= 4 and p_offset + p_filesz <= len(data):
            seg_bytes = data[p_offset:p_offset + p_filesz]
            for j in range(0, len(seg_bytes) - 3, 4):
                if seg_bytes[j:j + 4] == b"\x01\x00\x00\xd4":
                    svc_insn_count += 1
    stripped_direct_syscalls = svc_insn_count > 0 and (not has_sht_dynsym or len(imported_symbols) == 0)
    if stripped_direct_syscalls:
        elf_violations.append(
            f"{rel_path}: raw svc #0 instructions ({svc_insn_count}) without SHT_DYNSYM imports prevent static syscall coverage attestation"
        )

    referenced_syscalls = sorted(
        {
            SYMBOL_TO_SYSCALL[sym]
            for sym in imported_symbols
            if sym in SYMBOL_TO_SYSCALL
        }
    )

    referenced_wl_globals = sorted(
        g for g in KNOWN_WAYLAND_GLOBALS
        if g in str_candidates or g in imported_symbols
    )
    referenced_wl_opcodes = sorted(
        s for s in str_candidates
        if any(s.startswith(pref) for pref in WAYLAND_OPCODE_PREFIXES)
    )

    return {
        "path": rel_path,
        "file_bytes": len(data),
        "valid_elf64_le": True,
        "is_aarch64": True,
        "e_type": "ET_DYN" if e_type == ET_DYN else ("ET_EXEC" if e_type == ET_EXEC else f"OTHER({e_type})"),
        "e_entry": e_entry,
        "pt_interp": pt_interp,
        "pt_load_count": len(pt_load_segments),
        "pt_load_segments": pt_load_segments,
        "mapped_pages": mapped_pages,
        "mapped_bytes": mapped_pages * 4096,
        "has_pt_gnu_stack": has_pt_gnu_stack,
        "pt_gnu_stack_exec": pt_gnu_stack_exec,
        "has_pt_gnu_relro": has_pt_gnu_relro,
        "pt_gnu_relro_range": pt_gnu_relro_range,
        "has_pt_tls": has_pt_tls,
        "pt_tls_info": pt_tls_info,
        "dt_needed": sorted(set(dt_needed)),
        "reloc_types": sorted(reloc_types),
        "reloc_type_names": [R_AARCH64_NAMES.get(r, f"R_AARCH64_{r}") for r in sorted(reloc_types)],
        "unsupported_relocs": [
            {"id": r, "name": R_AARCH64_NAMES.get(r, f"R_AARCH64_{r}")}
            for r in sorted(unsupported_relocs)
        ],
        "uses_dt_relr": has_dt_relr,
        "imported_symbol_count": len(imported_symbols),
        "has_sht_dynsym": has_sht_dynsym,
        "svc_insn_count": svc_insn_count,
        "stripped_direct_syscalls": stripped_direct_syscalls,
        "referenced_syscalls": referenced_syscalls,
        "referenced_wl_globals": referenced_wl_globals,
        "referenced_wl_opcodes": referenced_wl_opcodes,
        "wx_violations": wx_violations,
        "elf_violations": elf_violations,
    }


def _validate_archive_relpath(raw_name, allow_dot_root=False):
    if "\x00" in raw_name or "\\" in raw_name:
        raise ValueError(f"unsafe characters in archive member path: {raw_name!r}")
    if raw_name.startswith("/"):
        raise ValueError(f"absolute archive member path disallowed: {raw_name!r}")
    if len(raw_name) >= 2 and raw_name[1] == ":" and raw_name[0].isalpha():
        raise ValueError(f"drive-prefixed archive member path disallowed: {raw_name!r}")
    cleaned = raw_name
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    cleaned = cleaned.rstrip("/")
    if not cleaned or cleaned == ".":
        if allow_dot_root:
            return ""
        raise ValueError(f"empty archive member path: {raw_name!r}")
    parts = cleaned.split("/")
    for seg in parts:
        if not seg or seg in (".", ".."):
            raise ValueError(f"path traversal component in archive member: {raw_name!r}")
    return "/".join(parts)


def _iter_archive_entries(archive_path):
    p = Path(archive_path)
    if not p.exists():
        raise FileNotFoundError(f"archive path does not exist: {archive_path}")
    entry_count = 0
    total_bytes_read = 0
    if p.is_dir():
        for cur, dirs, files in os.walk(p, followlinks=False):
            dirs.sort()
            files.sort()
            cur_p = Path(cur)
            for dname in list(dirs):
                dp = cur_p / dname
                if dp.is_symlink():
                    raise ValueError(f"symlink directory disallowed in bundle: {dp}")
            rel_dir = cur_p.relative_to(p).as_posix()
            norm_dir = "" if rel_dir == "." else _validate_archive_relpath(rel_dir)
            entry_count += 1
            if entry_count > MAX_ARCHIVE_ENTRIES:
                raise ValueError(f"archive entry count exceeds limit {MAX_ARCHIVE_ENTRIES}")
            yield ("dir", norm_dir, len(dirs) + len(files), b"")
            for fname in files:
                fp = cur_p / fname
                st = os.lstat(fp)
                if stat.S_ISLNK(st.st_mode):
                    raise ValueError(f"symlink file disallowed in bundle: {fp}")
                if not stat.S_ISREG(st.st_mode):
                    raise ValueError(f"special non-regular file disallowed in bundle: {fp}")
                entry_count += 1
                if entry_count > MAX_ARCHIVE_ENTRIES:
                    raise ValueError(f"archive entry count exceeds limit {MAX_ARCHIVE_ENTRIES}")
                if st.st_size > MAX_MEMBER_BYTES:
                    raise ValueError(f"archive member exceeds size limit ({st.st_size} > {MAX_MEMBER_BYTES}): {fp}")
                if total_bytes_read + st.st_size > MAX_TOTAL_ARCHIVE_BYTES:
                    raise ValueError(f"total archive bytes exceed limit {MAX_TOTAL_ARCHIVE_BYTES}")
                data = fp.read_bytes()
                total_bytes_read += len(data)
                rel = _validate_archive_relpath(fp.relative_to(p).as_posix())
                yield ("file", rel, len(data), data)
        return

    low = p.name.lower()
    if low.endswith(".zip"):
        dir_children = {}
        with zipfile.ZipFile(p, "r") as zf:
            infos = sorted(zf.infolist(), key=lambda x: x.filename)
            if len(infos) > MAX_ARCHIVE_ENTRIES:
                raise ValueError(f"zip entry count exceeds limit {MAX_ARCHIVE_ENTRIES}")
            for info in infos:
                unix_mode = (info.external_attr >> 16) & 0o170000
                if unix_mode == stat.S_IFLNK:
                    raise ValueError(f"symlink disallowed in zip archive: {info.filename!r}")
                if unix_mode != 0 and unix_mode not in (stat.S_IFREG, stat.S_IFDIR):
                    raise ValueError(f"special file mode disallowed in zip archive: {info.filename!r}")
                clean = _validate_archive_relpath(info.filename, allow_dot_root=True)
                if not clean:
                    continue
                parent = clean.rsplit("/", 1)[0] if "/" in clean else ""
                dir_children[parent] = dir_children.get(parent, 0) + 1
                if info.is_dir():
                    yield ("dir", clean, 0, b"")
                else:
                    if info.file_size > MAX_MEMBER_BYTES:
                        raise ValueError(f"zip member exceeds size limit: {clean}")
                    with zf.open(info, "r") as zfh:
                        data = zfh.read(MAX_MEMBER_BYTES + 1)
                    if len(data) > MAX_MEMBER_BYTES:
                        raise ValueError(f"zip member decompressed beyond limit: {clean}")
                    total_bytes_read += len(data)
                    if total_bytes_read > MAX_TOTAL_ARCHIVE_BYTES:
                        raise ValueError(f"total zip decompressed bytes exceed limit {MAX_TOTAL_ARCHIVE_BYTES}")
                    yield ("file", clean, len(data), data)
        for d, cnt in sorted(dir_children.items()):
            yield ("dir_count", d, cnt, b"")
        return

    if low.endswith((".tar.xz", ".txz", ".tar.gz", ".tgz", ".tar.bz2", ".tbz2", ".tar")):
        dir_children = {}
        with tarfile.open(p, "r:*") as tf:
            members = sorted(tf.getmembers(), key=lambda m: m.name)
            if len(members) > MAX_ARCHIVE_ENTRIES:
                raise ValueError(f"tar entry count exceeds limit {MAX_ARCHIVE_ENTRIES}")
            for m in members:
                if m.issym() or m.islnk() or m.ischr() or m.isblk() or m.isfifo() or m.isdev():
                    raise ValueError(f"symlink/hardlink/special device disallowed in tar archive: {m.name!r}")
                clean = _validate_archive_relpath(m.name, allow_dot_root=True)
                if not clean:
                    continue
                parent = clean.rsplit("/", 1)[0] if "/" in clean else ""
                dir_children[parent] = dir_children.get(parent, 0) + 1
                if m.isdir():
                    yield ("dir", clean, 0, b"")
                elif m.isfile():
                    if m.size > MAX_MEMBER_BYTES:
                        raise ValueError(f"tar member exceeds size limit: {clean}")
                    fh = tf.extractfile(m)
                    data = fh.read(MAX_MEMBER_BYTES + 1) if fh is not None else b""
                    if len(data) > MAX_MEMBER_BYTES:
                        raise ValueError(f"tar member exceeds bounded read limit: {clean}")
                    total_bytes_read += len(data)
                    if total_bytes_read > MAX_TOTAL_ARCHIVE_BYTES:
                        raise ValueError(f"total tar bytes exceed limit {MAX_TOTAL_ARCHIVE_BYTES}")
                    yield ("file", clean, len(data), data)
        for d, cnt in sorted(dir_children.items()):
            yield ("dir_count", d, cnt, b"")
        return

    raise ValueError(f"unsupported archive format: {archive_path}")


def probe_archive(archive_path, launch_flags="--js-flags=--jitless --ozone-platform=wayland"):
    spec = load_brace_os_spec()
    git_audit = audit_git_clean()

    file_count = 0
    dir_count = 0
    total_bytes = 0
    max_file_bytes = 0
    max_name_len = 0
    max_dir_entries = 0
    max_vma_regions_in_elf = 0
    max_elf_file_bytes = 0
    max_elf_mapped_pages = 0
    max_elf_mapped_bytes = 0

    present_basenames = set()
    elf_reports = []
    wx_violations = []
    elf_violations = []
    non_aarch64_elfs = []
    all_dt_needed = set()
    all_interps = set()
    all_reloc_gaps = {}
    uses_dt_relr = False
    all_ref_syscalls = set()
    all_ref_wl_globals = set()
    all_ref_wl_opcodes = set()
    dir_counts_map = {}

    for kind, rel, size_or_cnt, data in _iter_archive_entries(archive_path):
        if kind == "dir":
            dir_count += 1
            if "/" in rel:
                parent = rel.rsplit("/", 1)[0]
                dir_counts_map[parent] = dir_counts_map.get(parent, 0) + 1
            else:
                dir_counts_map[""] = dir_counts_map.get("", 0) + 1
            if size_or_cnt > max_dir_entries:
                max_dir_entries = size_or_cnt
            for seg in rel.split("/"):
                max_name_len = max(max_name_len, len(seg.encode("utf-8", errors="replace")))
            continue
        if kind == "dir_count":
            if size_or_cnt > max_dir_entries:
                max_dir_entries = size_or_cnt
            continue

        file_count += 1
        total_bytes += len(data)
        max_file_bytes = max(max_file_bytes, len(data))
        if "/" in rel:
            parent = rel.rsplit("/", 1)[0]
            dir_counts_map[parent] = dir_counts_map.get(parent, 0) + 1
        else:
            dir_counts_map[""] = dir_counts_map.get("", 0) + 1
        for seg in rel.split("/"):
            max_name_len = max(max_name_len, len(seg.encode("utf-8", errors="replace")))

        base = rel.rsplit("/", 1)[-1]
        present_basenames.add(base)

        if data[:4] == ELF_MAGIC:
            rep = inspect_elf_bytes(rel, data, spec)
            if rep is not None:
                elf_reports.append(rep)
                if not rep.get("valid_elf64_le", False) or not rep.get("is_aarch64", False):
                    non_aarch64_elfs.append(rep)
                    continue
                max_elf_file_bytes = max(max_elf_file_bytes, rep["file_bytes"])
                max_elf_mapped_pages = max(max_elf_mapped_pages, rep["mapped_pages"])
                max_elf_mapped_bytes = max(max_elf_mapped_bytes, rep["mapped_bytes"])
                max_vma_regions_in_elf = max(max_vma_regions_in_elf, rep["pt_load_count"])
                wx_violations.extend(rep["wx_violations"])
                elf_violations.extend(rep["elf_violations"])
                if rep["pt_interp"]:
                    all_interps.add(rep["pt_interp"])
                all_dt_needed.update(rep["dt_needed"])
                for urel in rep["unsupported_relocs"]:
                    all_reloc_gaps[urel["id"]] = urel["name"]
                if rep["uses_dt_relr"]:
                    uses_dt_relr = True
                all_ref_syscalls.update(rep["referenced_syscalls"])
                all_ref_wl_globals.update(rep["referenced_wl_globals"])
                all_ref_wl_opcodes.update(rep["referenced_wl_opcodes"])

    if dir_counts_map:
        max_dir_entries = max(max_dir_entries, max(dir_counts_map.values()))

    flag_tokens = shlex.split(launch_flags)
    jitless_enabled = False
    wayland_enabled = False
    for idx_tok, tok in enumerate(flag_tokens):
        if tok == "--jitless":
            jitless_enabled = True
        elif tok.startswith("--js-flags="):
            js_val = tok.split("=", 1)[1]
            sub_tokens = [s for part in shlex.split(js_val) for s in part.split(",") if s]
            if "--jitless" in sub_tokens:
                jitless_enabled = True
        if tok == "--ozone-platform=wayland":
            wayland_enabled = True
        elif tok == "--ozone-platform" and idx_tok + 1 < len(flag_tokens) and flag_tokens[idx_tok + 1] == "wayland":
            wayland_enabled = True
    if not jitless_enabled:
        wx_violations.append("launch flags omit --js-flags=--jitless (JIT RWX pages disallowed by linuxd W^X)")
    launch_policy_violations = []
    if not wayland_enabled:
        launch_policy_violations.append("launch flags omit --ozone-platform=wayland")

    missing_not_in_nr = []
    declared_only_not_dispatched = []
    for nr_name in sorted(all_ref_syscalls):
        if nr_name not in spec["declared_nr"]:
            missing_not_in_nr.append(nr_name)
        elif nr_name not in spec["dispatched_nr"]:
            declared_only_not_dispatched.append({
                "syscall": nr_name,
                "nr": spec["declared_nr"][nr_name],
                "daemon_handler": DAEMON_SYSCALL_BACKING.get(nr_name, "none"),
            })

    missing_wl_globals = sorted(g for g in all_ref_wl_globals if g not in spec["supported_wl_globals"])
    missing_wl_opcodes = sorted(o for o in all_ref_wl_opcodes if o not in spec["supported_wl_opcodes"])

    missing_shared_libs = []
    for lib in sorted(all_dt_needed):
        if lib not in present_basenames:
            missing_shared_libs.append(lib)
    for interp in sorted(all_interps):
        interp_base = interp.rsplit("/", 1)[-1]
        if interp_base not in present_basenames:
            missing_shared_libs.append(f"{interp} (PT_INTERP)")
    missing_shared_libs = sorted(set(missing_shared_libs))

    lim = spec["limits"]
    estimated_fds = max(16, len(all_dt_needed) + 12)
    estimated_procs = 2 if jitless_enabled else 4

    def _limit_delta(name, observed, limit):
        return {
            "limit_name": name,
            "observed": observed,
            "limit": limit,
            "delta": observed - limit,
            "fits": observed <= limit,
        }

    limit_deltas = [
        _limit_delta("MAX_ELF_BYTES (linuxd 256-page map ceiling)", max_elf_file_bytes, lim["MAX_ELF_BYTES"]),
        _limit_delta("MAX_ELF_BYTES (ir2a64 128 KiB buffer)", max_elf_file_bytes, lim["IR2A64_MAX_ELF_BYTES"]),
        _limit_delta("MAX_PHYS_PAGES * 4096 (slab phys pool)", max_elf_mapped_bytes, lim["SLAB_PHYS_BYTES"]),
        _limit_delta("MAX_VMA_REGIONS (PT_LOAD + stack/heap)", max_vma_regions_in_elf + 4, lim["MAX_VMA_REGIONS"]),
        _limit_delta("MAX_FDS", estimated_fds, lim["MAX_FDS"]),
        _limit_delta("MAX_PROCS", estimated_procs, lim["MAX_PROCS"]),
        _limit_delta("BRFS_MAX_USER_INODES (files + dirs)", file_count + dir_count, lim["BRFS_MAX_USER_INODES"]),
        _limit_delta("BRFS_MAX_DIR_ENTRIES", max_dir_entries, lim["BRFS_MAX_DIR_ENTRIES"]),
        _limit_delta("BRFS_MAX_NAME_LEN", max_name_len, lim["BRFS_MAX_NAME_LEN"]),
    ]

    unsupported_reloc_list = [
        {"id": rid, "name": rname}
        for rid, rname in sorted(all_reloc_gaps.items())
    ]
    if uses_dt_relr:
        unsupported_reloc_list.append({"id": "DT_RELR", "name": "DT_RELR packed relative relocations (not parsed in dyn_reloc.parse_dynamic_rela_info)"})

    has_gaps = bool(
        wx_violations
        or elf_violations
        or launch_policy_violations
        or non_aarch64_elfs
        or missing_not_in_nr
        or declared_only_not_dispatched
        or missing_wl_globals
        or missing_wl_opcodes
        or missing_shared_libs
        or unsupported_reloc_list
        or any(not d["fits"] for d in limit_deltas)
        or not git_audit["clean"]
    )

    return {
        "archive": str(archive_path),
        "launch_policy": {
            "launch_flags": launch_flags,
            "jitless_requested": jitless_enabled,
            "wayland_ozone_requested": wayland_enabled,
            "wx_clean": len(wx_violations) == 0,
            "wx_violations": wx_violations,
            "launch_policy_violations": launch_policy_violations,
        },
        "git_repo_audit": git_audit,
        "archive_summary": {
            "file_count": file_count,
            "dir_count": dir_count,
            "total_bytes": total_bytes,
            "max_file_bytes": max_file_bytes,
            "elf_count": len(elf_reports),
            "pt_interps": sorted(all_interps),
            "dt_needed": sorted(all_dt_needed),
        },
        "brace_os_limits": lim,
        "elf_reports": elf_reports,
        "gaps": {
            "non_aarch64_elfs": non_aarch64_elfs,
            "elf_violations": elf_violations,
            "missing_linuxd_syscalls_not_in_nr": missing_not_in_nr,
            "syscalls_declared_in_nr_but_not_in_dispatch_switch": declared_only_not_dispatched,
            "missing_wayland_globals": missing_wl_globals,
            "missing_wayland_opcodes": missing_wl_opcodes,
            "missing_shared_libs": missing_shared_libs,
            "unsupported_relocs": unsupported_reloc_list,
            "limit_deltas": limit_deltas,
        },
        "ready_for_linuxd_brfs": not has_gaps,
    }


def format_text_report(rep):
    lines = []
    lines.append(f"probe_user_browser: archive={rep['archive']}")
    lp = rep["launch_policy"]
    lines.append(
        f"  launch_policy: flags='{lp['launch_flags']}' jitless={lp['jitless_requested']} "
        f"wayland={lp['wayland_ozone_requested']} wx_clean={lp['wx_clean']}"
    )
    for v in lp["wx_violations"]:
        lines.append(f"  WX_VIOLATION: {v}")
    for v in lp.get("launch_policy_violations", []):
        lines.append(f"  LAUNCH_VIOLATION: {v}")
    for v in rep["gaps"].get("elf_violations", []):
        lines.append(f"  ELF_VIOLATION: {v}")
    ga = rep["git_repo_audit"]
    lines.append(f"  git_repo_audit: clean={ga['clean']} files_checked={ga['files_checked']} violations={len(ga['violations'])}")
    for v in ga["violations"]:
        lines.append(f"  GIT_VIOLATION: {v}")
    asum = rep["archive_summary"]
    lines.append(
        f"  archive_summary: files={asum['file_count']} dirs={asum['dir_count']} "
        f"total_bytes={asum['total_bytes']} elfs={asum['elf_count']}"
    )
    gaps = rep["gaps"]
    lines.append(f"  missing_linuxd_syscalls_not_in_nr ({len(gaps['missing_linuxd_syscalls_not_in_nr'])}): {gaps['missing_linuxd_syscalls_not_in_nr']}")
    lines.append(f"  syscalls_not_in_dispatch_switch ({len(gaps['syscalls_declared_in_nr_but_not_in_dispatch_switch'])}): {[x['syscall'] for x in gaps['syscalls_declared_in_nr_but_not_in_dispatch_switch']]}")
    lines.append(f"  missing_wayland_globals ({len(gaps['missing_wayland_globals'])}): {gaps['missing_wayland_globals']}")
    lines.append(f"  missing_wayland_opcodes ({len(gaps['missing_wayland_opcodes'])}): {gaps['missing_wayland_opcodes']}")
    lines.append(f"  missing_shared_libs ({len(gaps['missing_shared_libs'])}): {gaps['missing_shared_libs']}")
    lines.append(f"  unsupported_relocs ({len(gaps['unsupported_relocs'])}): {gaps['unsupported_relocs']}")
    lines.append("  limit_deltas:")
    for d in gaps["limit_deltas"]:
        lines.append(
            f"    {d['limit_name']}: observed={d['observed']} limit={d['limit']} "
            f"delta={d['delta']:+d} fits={d['fits']}"
        )
    lines.append(f"  ready_for_linuxd_brfs={rep['ready_for_linuxd_brfs']}")
    return "\n".join(lines)


def _build_synthetic_aarch64_elf(
    *,
    e_type=ET_DYN,
    wx_segment=False,
    exec_stack=False,
    include_interp=True,
    include_tls=True,
    include_relro=True,
    needed_libs=("libc.so.6", "libwayland-client.so.0"),
    reloc_types=(1027, 1025, 1024),
    include_dt_relr=False,
    imported_syms=("openat", "read", "write", "mmap", "mprotect", "clone", "futex", "epoll_create1", "memfd_create", "socket", "connect", "io_uring_setup"),
    ro_strings=(b"wl_compositor", b"wl_shm", b"xdg_wm_base", b"wl_seat", b"wl_output", b"wl_shm.create_pool", b"wl_surface.attach", b"wl_surface.commit"),
    extra_bss_bytes=0,
):
    dynstr_buf = bytearray(b"\x00")
    def _add_dynstr(s):
        off = len(dynstr_buf)
        dynstr_buf.extend(s.encode("ascii") + b"\x00")
        return off

    needed_offs = [_add_dynstr(lib) for lib in needed_libs]
    dynsym_buf = bytearray(24)
    for sym in imported_syms:
        soff = _add_dynstr(sym)
        dynsym_buf.extend(struct.pack("<IBBHQQ", soff, 0x12, 0, 0, 0, 0))

    rela_buf = bytearray()
    for idx, rt in enumerate(reloc_types):
        rela_buf.extend(struct.pack("<QQq", 0x2000 + idx * 8, (0 << 32) | rt, 0))

    interp_bytes = b"/lib/ld-linux-aarch64.so.1\x00"
    rodata_payload = bytearray(b"\x00".join(ro_strings) + b"\x00")

    shstr_buf = bytearray(b"\x00")
    def _add_shstr(s):
        off = len(shstr_buf)
        shstr_buf.extend(s.encode("ascii") + b"\x00")
        return off

    shn_dynstr = _add_shstr(".dynstr")
    shn_dynsym = _add_shstr(".dynsym")
    shn_rela = _add_shstr(".rela.dyn")
    shn_rodata = _add_shstr(".rodata")
    shn_shstr = _add_shstr(".shstrtab")

    ph_count = 5 + (1 if include_interp else 0) + (1 if include_tls else 0) + (1 if include_relro else 0)
    ro_off = 0
    hdr_end = 64 + ph_count * 56
    interp_off = hdr_end
    dynstr_off = interp_off + len(interp_bytes)
    dynsym_off = (dynstr_off + len(dynstr_buf) + 7) & ~7
    rela_off = (dynsym_off + len(dynsym_buf) + 7) & ~7
    rodata_off = (rela_off + len(rela_buf) + 7) & ~7
    ro_end = rodata_off + len(rodata_payload)

    text_off = 0x1000
    text_vaddr = 0x1000
    text_bytes = struct.pack("<IIII", 0xD503245F, 0xD503233F, 0xD50323BF, 0xD65F03C0)

    data_off = 0x2000
    data_vaddr = 0x2000
    dyn_entries = []
    for noff in needed_offs:
        dyn_entries.append((DT_NEEDED, noff))
    dyn_entries.append((DT_STRTAB, dynstr_off))
    dyn_entries.append((DT_SYMTAB, dynsym_off))
    dyn_entries.append((DT_RELA, rela_off))
    dyn_entries.append((DT_RELASZ, len(rela_buf)))
    dyn_entries.append((DT_RELAENT, 24))
    if include_dt_relr:
        dyn_entries.append((DT_RELR, data_vaddr))
        dyn_entries.append((DT_RELRSZ, 8))
        dyn_entries.append((DT_RELRENT, 8))
    dyn_entries.append((DT_NULL, 0))
    dyn_bytes = b"".join(struct.pack("<qQ", k, v) for k, v in dyn_entries)

    data_payload = bytearray(256)
    dyn_off = data_off + len(data_payload)
    shstr_off = dyn_off + len(dyn_bytes)
    shoff = (shstr_off + len(shstr_buf) + 7) & ~7

    sh_entries = [
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (shn_dynstr, SHT_STRTAB, 2, dynstr_off, dynstr_off, len(dynstr_buf), 0, 0, 1, 0),
        (shn_dynsym, SHT_DYNSYM, 2, dynsym_off, dynsym_off, len(dynsym_buf), 1, 1, 8, 24),
        (shn_rela, SHT_RELA, 2, rela_off, rela_off, len(rela_buf), 2, 0, 8, 24),
        (shn_rodata, 1, 2, rodata_off, rodata_off, len(rodata_payload), 0, 0, 8, 0),
        (shn_shstr, SHT_STRTAB, 0, 0, shstr_off, len(shstr_buf), 0, 0, 1, 0),
    ]

    total_sz = shoff + len(sh_entries) * 64
    out = bytearray(total_sz)

    out[0:4] = ELF_MAGIC
    out[4] = ELFCLASS64
    out[5] = ELFDATA2LSB
    out[6] = 1
    struct.pack_into("<HHIQQQIHHHHHH", out, 16, e_type, EM_AARCH64, 1, text_vaddr, 64, shoff, 0, 64, 56, ph_count, 64, len(sh_entries), 5)

    phdrs = [
        (PT_LOAD, PF_R, ro_off, ro_off, ro_off, ro_end, ro_end, 4096),
        (PT_LOAD, PF_R | PF_X | (PF_W if wx_segment else 0), text_off, text_vaddr, text_vaddr, len(text_bytes), len(text_bytes), 4096),
        (PT_LOAD, PF_R | PF_W, data_off, data_vaddr, data_vaddr, len(data_payload) + len(dyn_bytes), len(data_payload) + len(dyn_bytes) + extra_bss_bytes, 4096),
        (PT_DYNAMIC, PF_R | PF_W, dyn_off, dyn_off, dyn_off, len(dyn_bytes), len(dyn_bytes), 8),
        (PT_GNU_STACK, PF_R | PF_W | (PF_X if exec_stack else 0), 0, 0, 0, 0, 0, 16),
    ]
    if include_interp:
        phdrs.append((PT_INTERP, PF_R, interp_off, interp_off, interp_off, len(interp_bytes), len(interp_bytes), 1))
    if include_tls:
        phdrs.append((PT_TLS, PF_R, rodata_off, rodata_off, rodata_off, 16, 32, 16))
    if include_relro:
        relro_sz = len(data_payload) + len(dyn_bytes)
        phdrs.append((PT_GNU_RELRO, PF_R, data_off, data_vaddr, data_vaddr, relro_sz, relro_sz, 1))

    assert len(phdrs) == ph_count
    for idx, ph in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", out, 64 + idx * 56, *ph)

    out[interp_off:interp_off + len(interp_bytes)] = interp_bytes
    out[dynstr_off:dynstr_off + len(dynstr_buf)] = dynstr_buf
    out[dynsym_off:dynsym_off + len(dynsym_buf)] = dynsym_buf
    out[rela_off:rela_off + len(rela_buf)] = rela_buf
    out[rodata_off:rodata_off + len(rodata_payload)] = rodata_payload
    out[text_off:text_off + len(text_bytes)] = text_bytes
    out[data_off:data_off + len(data_payload)] = data_payload
    out[dyn_off:dyn_off + len(dyn_bytes)] = dyn_bytes
    out[shstr_off:shstr_off + len(shstr_buf)] = shstr_buf

    for idx, sh in enumerate(sh_entries):
        struct.pack_into("<IIQQQQIIQQ", out, shoff + idx * 64, *sh)

    return bytes(out)


def run_self_check():
    spec = load_brace_os_spec()
    assert spec["limits"]["MAX_PROCS"] == 16
    assert spec["limits"]["MAX_VMA_REGIONS"] == 256
    assert spec["limits"]["MAX_FDS"] == 256
    assert spec["limits"]["BRFS_MAX_INODES"] == 64
    assert spec["limits"]["IR2A64_MAX_ELF_BYTES"] == 131072
    assert len(spec["declared_nr"]) >= 120
    assert len(spec["dispatched_nr"]) >= 70
    assert {"wl_compositor", "wl_shm", "xdg_wm_base", "wl_seat"}.issubset(spec["supported_wl_globals"])

    git_audit = audit_git_clean()
    assert git_audit["clean"], f"git repo audit failed: {git_audit['violations']}"

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        browser_elf = _build_synthetic_aarch64_elf(
            needed_libs=("libc.so.6", "libwayland-client.so.0"),
            reloc_types=(1027, 1025, 1026, 1024),
            include_dt_relr=False,
        )
        wayland_so = _build_synthetic_aarch64_elf(
            needed_libs=(),
            reloc_types=(1027,),
            include_interp=False,
            include_tls=False,
            include_relro=False,
            imported_syms=("sendmsg", "recvmsg", "mmap"),
            ro_strings=(b"wl_compositor", b"wl_shm"),
        )
        txz_path = tmp / "synthetic-jitless-browser-aarch64.tar.xz"
        with tarfile.open(txz_path, "w:xz") as tf:
            for name, payload in (
                ("opt/browser/browser-bin", browser_elf),
                ("opt/browser/lib/libwayland-client.so.0", wayland_so),
            ):
                ti = tarfile.TarInfo(name=name)
                ti.size = len(payload)
                ti.mode = 0o755
                tf.addfile(ti, io.BytesIO(payload))

        rep_ok = probe_archive(str(txz_path), "--js-flags=--jitless --ozone-platform=wayland")
        assert rep_ok["launch_policy"]["wx_clean"] is True
        assert rep_ok["launch_policy"]["jitless_requested"] is True
        assert rep_ok["launch_policy"]["wayland_ozone_requested"] is True
        assert rep_ok["archive_summary"]["elf_count"] == 2
        assert "NR_IO_URING_SETUP" in rep_ok["gaps"]["missing_linuxd_syscalls_not_in_nr"]
        assert any(x["syscall"] == "NR_CONNECT" for x in rep_ok["gaps"]["syscalls_declared_in_nr_but_not_in_dispatch_switch"])
        assert "wl_output" in rep_ok["gaps"]["missing_wayland_globals"]
        assert "libc.so.6" in rep_ok["gaps"]["missing_shared_libs"]
        assert "libwayland-client.so.0" not in rep_ok["gaps"]["missing_shared_libs"]
        assert any(r["id"] == 1024 for r in rep_ok["gaps"]["unsupported_relocs"])
        assert rep_ok["git_repo_audit"]["clean"] is True

        assert "NR_CLONE3" not in spec["dispatched_nr"]
        assert "NR_RSEQ" not in spec["dispatched_nr"]

        rep_no_jitless = probe_archive(str(txz_path), "--js-flags=--no-jitless --ozone-platform=wayland")
        assert rep_no_jitless["launch_policy"]["jitless_requested"] is False
        assert rep_no_jitless["ready_for_linuxd_brfs"] is False

        rep_no_wl = probe_archive(str(txz_path), "--js-flags=--jitless")
        assert rep_no_wl["launch_policy"]["wayland_ozone_requested"] is False
        assert rep_no_wl["ready_for_linuxd_brfs"] is False

        zip_slip = tmp / "slip.zip"
        with zipfile.ZipFile(zip_slip, "w") as zf:
            zf.writestr("../escape", b"evil")
        slip_rejected = False
        try:
            probe_archive(str(zip_slip), "--js-flags=--jitless --ozone-platform=wayland")
        except ValueError:
            slip_rejected = True
        assert slip_rejected

        sym_tar = tmp / "sym.tar"
        with tarfile.open(sym_tar, "w") as tf:
            ti = tarfile.TarInfo("opt/sym")
            ti.type = tarfile.SYMTYPE
            ti.linkname = "/etc/passwd"
            tf.addfile(ti)
        sym_rejected = False
        try:
            probe_archive(str(sym_tar), "--js-flags=--jitless --ozone-platform=wayland")
        except ValueError:
            sym_rejected = True
        assert sym_rejected

        raw_svc_elf = bytearray(64 + 56 + 16)
        raw_svc_elf[0:4] = ELF_MAGIC
        raw_svc_elf[4] = ELFCLASS64
        raw_svc_elf[5] = ELFDATA2LSB
        raw_svc_elf[6] = 1
        struct.pack_into("<HHIQQQIHHHHHH", raw_svc_elf, 16, ET_DYN, EM_AARCH64, 1, 0x1000, 64, 0, 0, 64, 56, 1, 64, 0, 0)
        struct.pack_into("<IIQQQQQQ", raw_svc_elf, 64, PT_LOAD, PF_R | PF_X, 64 + 56, 0x1000, 0x1000, 16, 16, 4096)
        raw_svc_elf[64 + 56:64 + 56 + 4] = b"\x01\x00\x00\xd4"
        svc_rep = inspect_elf_bytes("opt/raw_svc", bytes(raw_svc_elf), spec)
        assert svc_rep["stripped_direct_syscalls"] is True
        assert len(svc_rep["elf_violations"]) >= 1

        overlap_elf = bytearray(64 + 2 * 56 + 64)
        overlap_elf[0:4] = ELF_MAGIC
        overlap_elf[4] = ELFCLASS64
        overlap_elf[5] = ELFDATA2LSB
        overlap_elf[6] = 1
        struct.pack_into("<HHIQQQIHHHHHH", overlap_elf, 16, ET_DYN, EM_AARCH64, 1, 0x1000, 64, 0, 0, 64, 56, 2, 64, 0, 0)
        struct.pack_into("<IIQQQQQQ", overlap_elf, 64, PT_LOAD, PF_R | PF_X, 0, 0x1000, 0x1000, 64, 64, 4096)
        struct.pack_into("<IIQQQQQQ", overlap_elf, 64 + 56, PT_LOAD, PF_R | PF_W, 0, 0x1800, 0x1800, 64, 64, 4096)
        ov_rep = inspect_elf_bytes("opt/overlap", bytes(overlap_elf), spec)
        assert any("cross-segment W|X" in v for v in ov_rep["wx_violations"])

        rwx_elf = _build_synthetic_aarch64_elf(
            wx_segment=True,
            exec_stack=True,
            include_dt_relr=True,
            extra_bss_bytes=2 * 1024 * 1024,
        )
        zip_path = tmp / "synthetic-bad-rwx-browser.zip"
        with zipfile.ZipFile(zip_path, "w") as zf:
            zf.writestr("browser-rwx", rwx_elf)

        rep_bad = probe_archive(str(zip_path), "--ozone-platform=wayland")
        assert rep_bad["launch_policy"]["wx_clean"] is False
        assert len(rep_bad["launch_policy"]["wx_violations"]) >= 3
        assert any(r["id"] == "DT_RELR" for r in rep_bad["gaps"]["unsupported_relocs"])
        assert any(
            d["limit_name"] == "MAX_PHYS_PAGES * 4096 (slab phys pool)" and not d["fits"]
            for d in rep_bad["gaps"]["limit_deltas"]
        )
        assert rep_bad["ready_for_linuxd_brfs"] is False

    print(
        f"probe_user_browser --self-check: git_clean={git_audit['clean']} "
        f"files_checked={git_audit['files_checked']} "
        f"declared_syscalls={len(spec['declared_nr'])} "
        f"dispatched_syscalls={len(spec['dispatched_nr'])} "
        f"wx_gate=PASS reloc_gate=PASS limit_gate=PASS"
    )
    return 0


def main():
    parser = argparse.ArgumentParser(description="Probe an aarch64-linux browser archive against Brace OS linuxd, brace_shell wl_shm, and BRFS limits")
    parser.add_argument("--archive", help="Path to user-supplied .tar.xz/.tar.gz/.tar.bz2/.zip archive or extracted directory")
    parser.add_argument("--launch-flags", default="--js-flags=--jitless --ozone-platform=wayland", help="Browser launch flags to audit")
    parser.add_argument("--format", choices=("text", "json"), default="text", help="Report output format")
    parser.add_argument("--json", action="store_true", help="Print structured JSON report")
    parser.add_argument("--strict", action="store_true", help="Exit non-zero if any gaps or W^X violations are detected")
    parser.add_argument("--self-check", action="store_true", help="Run automated offline self-test with synthetic aarch64-linux archives and git asset audit")
    args = parser.parse_args()

    if args.self_check:
        return run_self_check()

    if not args.archive:
        parser.error("either --archive <path> or --self-check is required")

    rep = probe_archive(args.archive, launch_flags=args.launch_flags)
    if args.json or args.format == "json":
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        print(format_text_report(rep))
    if args.strict and not rep["ready_for_linuxd_brfs"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
