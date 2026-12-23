"""PaperPlane's image builders: the code every device family shares.

The boot modules (image/boot/), the root (root.py), the games root's parts and the build sequence (pipeline.py) take
their shared names from here: FAMILIES, the test words (TEST_WORDS), the card layout (Layout), build_ext4 and the
two-part pins (load_pins_parts). tools/build_image.py --device NAME runs them.

Not a script. Host only; imports tools/elf_deps.py, tools/fetch.py (the download cache) and tools/pkg.py (the build
cache).
"""

from __future__ import annotations

import dataclasses
import hashlib
import io
import json
import os
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import zipfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
sys.dont_write_bytecode = True
import elf_deps  # noqa: E402  (tools/elf_deps.py, reads ELF headers as data)
import fetch  # noqa: E402  (tools/fetch.py, the download cache)
import locks  # noqa: E402  (tools/locks.py, the expected output hashes, locks/)
import pkg  # noqa: E402  (tools/pkg.py, the build cache)
if os.path.dirname(os.path.dirname(os.path.abspath(__file__))) not in sys.path:  # a module loaded by its path
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from image import devicedata  # noqa: E402  (the device data: chip defaults and device.json)

SECTOR = 512


@dataclasses.dataclass(frozen=True)
class Layout:
    """The card's partition layout, in 512-byte sectors: BOOT (p1, FAT32), SYSTEM-A (p2, the root's ext4 at its start,
    p2_fs_sectors long), SYSTEM-B (MBR entry 4, p4: an entry only, no bytes in the image; an install writes it and
    the boot control record names it), and where the first boot puts GAMES (p3, gamessetup.sh). The image file ends
    where SYSTEM-A's file system ends. Data, passed by each family (its LAYOUT) into pipeline.build and the writers
    here (build_mbr, build_ext4, games_layout_text, stage_games_setup); nothing changes it at run time."""
    p1_start: int
    p1_sectors: int
    p2_start: int
    p2_sectors: int
    p2_fs_sectors: int
    p4_start: int
    p4_sectors: int
    p3_start: int
    p1_type: int = 0x0B  # same as ArkOS4Clone
    p2_type: int = 0x83
    p4_type: int = 0x83

    def check(self, loader_end: int) -> None:
        """p1 starts where the loader range ends, the partitions follow each other (p1, p2, p4, p3), SYSTEM-A's file
        system fits its partition, SYSTEM-B is SYSTEM-A's size, and GAMES starts at a 4 MiB boundary after SYSTEM-B
        (gamessetup.sh and ppgrow take the layout from /etc/paperplane-games)."""
        if self.p1_start != loader_end:
            raise BuildError(f"p1 starts at {self.p1_start}, not where the loader range ends ({loader_end})")
        if self.p2_start < self.p1_start + self.p1_sectors:
            raise BuildError("p2 starts inside p1")
        if not 0 < self.p2_fs_sectors <= self.p2_sectors:
            raise BuildError(f"SYSTEM-A's file system ({self.p2_fs_sectors} sectors) does not fit p2 "
                             f"({self.p2_sectors})")
        if self.p4_start < self.p2_start + self.p2_sectors or self.p4_sectors != self.p2_sectors:
            raise BuildError("SYSTEM-B (entry 4) must follow SYSTEM-A, with its size")
        if self.p3_start % (4 << 20 >> 9) or self.p3_start < self.p4_start + self.p4_sectors:
            raise BuildError(f"P3_START {self.p3_start} is not a 4 MiB boundary after SYSTEM-B")

    @property
    def image_sectors(self) -> int:
        """The image file's length: up to the end of SYSTEM-A's file system."""
        return self.p2_start + self.p2_fs_sectors

    def fields(self) -> dict:
        """The layout under the names /etc/paperplane-games and the manifests use (P1_START, ...)."""
        return {"P1_START": self.p1_start, "P1_SECTORS": self.p1_sectors, "P2_START": self.p2_start,
                "P2_SECTORS": self.p2_sectors, "P2_FS_SECTORS": self.p2_fs_sectors, "P4_START": self.p4_start,
                "P4_SECTORS": self.p4_sectors, "P3_START": self.p3_start, "P1_TYPE": self.p1_type,
                "P2_TYPE": self.p2_type, "P4_TYPE": self.p4_type}


# PaperPlane's layout on every device. SYSTEM-A and SYSTEM-B: 1 GiB each, the two system partitions an update
# alternates between; SYSTEM-A's root file system is 512 MiB at its start (the image stays that size: a later release
# can ship a larger one, up to the partition, by an update). GAMES at the first 4 MiB boundary after SYSTEM-B, to the
# end of the card (gamessetup.sh, with ppgrow from the build cache, packages/ppgrow).
LAYOUT = Layout(p1_start=32768, p1_sectors=524288, p2_start=557056, p2_sectors=2097152, p2_fs_sectors=1048576,
                p4_start=2654208, p4_sectors=2097152, p3_start=4751360)
# The root file system's label: the system partition it is built for.
ROOT_LABEL = "SYSTEM-A"
FAT_SECTORS_PER_CLUSTER = 4  # 8 would leave under 65525 clusters, too few for FAT32
FAT_LABEL = "BOOT"
# What the first boot copies to GAMES, and the layout it checks the card against.
GAMES_SKEL_DIR = "usr/share/paperplane/games"
GAMES_LAYOUT_FILE = "etc/paperplane-games"
GAMES_TOOL = "usr/sbin/ppgrow"
# The folder of GAMES where ppupdate looks for update files: in every skeleton, empty.
GAMES_UPDATE_DIR = "Update"
# The start-up FAT repair (system/lib/paperplane/fatrepair.sh): boot.sh runs it on a GAMES the kernel would find dirty,
# logger.sh on such a BOOT, before either is mounted. Pinned in the manifest's fat_repair.
FAT_REPAIR_TOOL = "usr/sbin/fsck.fat"
GAME_DIR_PART = re.compile(r"[^/\\:*?\"<>|\x00-\x1f]{1,255}")
EXT4_BLOCK_SIZE = 4096
# Off unless the frontend's frontend.json or --logo says on (choose_logo).
LOGO_CHOICES = ("on", "off")
UIMAGE_NAME = "Image-lz4.uimg"
# boot.sh's list of kernel modules loaded before the frontend starts (common.sh MODULES_LIST): one
# root path per line. Every device's builder writes it with write_modules_list, from its data (the
# V4: the manifest's modules.load; the RG SP: none), never from an overlay.
MODULES_LIST_CONF = "etc/paperplane-modules"
# The LZ4 frame U-Boot's ulz4fn takes (lib/lz4_wrapper.c): magic, version 1, independent
# blocks. The builder asks for exactly the tested one: FLG 0x64 (version 1, independent
# blocks, content checksum, no block checksums, no content size), BD 0x70 (4 MiB blocks).
# ulz4fn reads neither checksum.
LZ4_FRAME_MAGIC = 0x184D2204
LZ4_FLG = 0x64
LZ4_BD = 0x70
LZ4_BLOCK_MAX = 4 * 1024 * 1024
# What an image with no frontend directory boots into. boot.sh treats it as the text menu.
BASE_FRONTEND_WORD = "diag"
BASE_NAME = "base"
BASE_BUILD_PREFIX = "p1"

# Fixed values so that two builds of the same inputs give the same image.
FIXED_EPOCH = 1794009600  # 2026-11-07T00:00:00Z
FS_UUID = "a10d1a60-0001-4d1a-8000-a10d1a600001"
FAT_SERIAL = "A10D1A60"

# Every external command the scripts in system/ use, and the usual commands a frontend's
# scripts call. tests/integration/test_diag_image.py scans the scripts and fails if one of them uses
# a command missing from this list.
REQUIRED_APPLETS = (
    "sh", "cat", "cp", "date", "dd", "dmesg", "head", "mkdir", "mkfifo", "mount",
    "mv", "od", "poweroff", "reboot", "rm", "rmdir", "sleep", "stty", "sync",
    "tail", "tr", "umount", "uname",
    # PaperPlane, for the frontend slot.
    "insmod", "kill", "ls", "setsid",
    # For frontends' scripts and system() calls.
    "basename", "dirname", "hwclock", "killall", "pidof", "touch", "chmod",
    # Wi-Fi (ppwifi and its udhcpc and wpa_cli scripts).
    "rmmod", "ip", "udhcpc", "renice", "ionice", "ping", "grep",
    # The clock (pptime).
    "timeout",
    # GAMES on the first boot (gamessetup.sh).
    "find", "mknod",
)
# Not symlinked: /sbin/poweroff is PaperPlane's script, and `reboot` is only ever run as
# "/bin/busybox reboot -f". Both are still required to exist in the binary.
APPLETS_WITHOUT_SYMLINK = ("poweroff", "reboot")
ROOT_DIRS = ("bin", "sbin", "etc", "lib", "lib/paperplane", "proc", "sys", "dev", "run", "tmp",
             "mnt/games", "usr/bin", "usr/lib/aarch64-linux-gnu")

# Kernel: EXT4_FEATURE_{COMPAT,INCOMPAT,RO_COMPAT}_SUPP in linux/fs/ext4/ext4.h
# limit what may be set. Everything else is off, including the journal.
EXT4_FEATURES = "none,filetype,extent,sparse_super,large_file"

# BusyBox's GNU ABI note may ask for no newer kernel than the oldest one PaperPlane runs (Linux 7.2).
MAX_MINIMUM_KERNEL = (7, 2, 0)

# glibc 2.30 looks up host, user and group names through NSS modules that it loads by name
# with dlopen (nss/nsswitch.c), so no DT_NEEDED shows them. Without them every name lookup
# failed (getaddrinfo: EAI_SYSTEM, even for localhost) and getpwuid found nobody (Source
# verified on a built root in an arm64 container).
# A dynamic ELF on the root that imports one of these functions brings the modules in.
NSS_HOST_FUNCTIONS = ("getaddrinfo", "gethostbyname", "gethostbyname_r", "gethostbyname2",
                      "gethostbyname2_r", "gethostbyaddr", "gethostbyaddr_r", "getnameinfo",
                      "gethostent", "gethostent_r")
NSS_USER_FUNCTIONS = ("getpwnam", "getpwnam_r", "getpwuid", "getpwuid_r", "getpwent", "getpwent_r",
                      "getgrnam", "getgrnam_r", "getgrgid", "getgrgid_r", "getgrent", "getgrent_r",
                      "getgrouplist", "initgroups")
# libnss_dns needs libresolv.so.2 (DT_NEEDED), so the closure brings that too. All three must
# come from the same glibc build as libc.so.6: they call its GLIBC_PRIVATE functions.
NSS_HOST_MODULES = ("libnss_files.so.2", "libnss_dns.so.2", "libresolv.so.2")
NSS_USER_MODULES = ("libnss_files.so.2",)
NSSWITCH_CONF = "etc/nsswitch.conf"
HOSTS_FILE = "etc/hosts"
# The TLS roots: RetroArch's built-in BearSSL reads this path at its first TLS connection
# (libretro-common/net/net_socket_ssl_bear.c). It keeps at most 500 roots in a fixed array and
# does not check the bound, and a BEGIN marker with no END marker makes it read through NULL,
# so the bundle is checked for both before it goes on a root.
CA_BUNDLE = "etc/ssl/certs/ca-certificates.crt"
CA_BUNDLE_COUNT = (80, 400)
PEM_BEGIN, PEM_END = b"-----BEGIN CERTIFICATE-----", b"-----END CERTIFICATE-----"
# Where the root's glibc and its NSS modules are looked up: Debian's multiarch folder (the games root's libraries).
LIBRARY_DIRS = ("usr/lib/aarch64-linux-gnu",)

# Where to look for host tools, when they are not on PATH (Homebrew's e2fsprogs is keg-only).
EXTRA_TOOL_DIRS = ("/opt/homebrew/bin", "/opt/homebrew/opt/e2fsprogs/sbin", "/usr/local/bin",
                   "/usr/local/opt/e2fsprogs/sbin", "/usr/sbin", "/sbin")

# The repository: two folders above image/. Each boot module keeps its own REPO_ROOT (tests point
# rockchip's at a copy); of the code here only build_lz4_host_decoder reads this one, when its caller
# names no root.
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class BuildError(Exception):
    pass


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------- output safety ---

def check_output_file(path: str) -> str:
    """Refuses anything except a regular file, or a new path, outside /dev and /Volumes."""
    real = os.path.realpath(path)
    for forbidden in ("/dev", "/Volumes", "/private/var/run/disk"):
        if real == forbidden or real.startswith(forbidden + "/"):
            raise BuildError(f"refusing to write under {forbidden}: {path}")
    try:
        info = os.lstat(path)
    except FileNotFoundError:
        return real
    if not stat.S_ISREG(info.st_mode):
        raise BuildError(f"refusing to write: not a regular file: {path}")
    return real


def find_tool(name: str) -> str:
    if name == "mke2fs":
        return find_mke2fs()
    found = shutil.which(name) or shutil.which(name, path=os.pathsep.join(EXTRA_TOOL_DIRS))
    if not found:
        hint = {"lz4": "brew install lz4 (needed for --kernel lz4)",
                "cc": "xcode-select --install (a C compiler checks the LZ4 kernel with U-Boot's decoder)"}
        raise BuildError(f"{name} not found. On a Mac: {hint.get(name, 'brew install mtools')}")
    return found


# The root's bytes depend on mke2fs's version (1.47.3 changed what -d writes in directories), so the build takes one.
MKE2FS_VERSION = "1.47.4"
MKE2FS_DIRS = ("/opt/homebrew/opt/e2fsprogs/sbin", "/usr/local/opt/e2fsprogs/sbin")


def mke2fs_version(path: str) -> str:
    """"mke2fs 1.47.4, library 1.47.4" from `mke2fs -V`, or what it printed instead."""
    try:
        r = subprocess.run([path, "-V"], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.SubprocessError) as exc:
        return f"not runnable: {exc}"
    text = r.stdout + r.stderr
    prog = re.search(r"^mke2fs (\S+)", text, re.M)
    lib = re.search(r"EXT2FS Library version (\S+)", text)
    if not (prog and lib):
        return " ".join(text.split())[:80] or f"exit {r.returncode}"
    return f"mke2fs {prog.group(1)}, library {lib.group(1)}"


def find_mke2fs() -> str:
    """The first mke2fs of e2fsprogs MKE2FS_VERSION: Homebrew's first, then PATH's, then EXTRA_TOOL_DIRS'."""
    want = f"mke2fs {MKE2FS_VERSION}, library {MKE2FS_VERSION}"
    dirs = list(MKE2FS_DIRS) + os.environ.get("PATH", "").split(os.pathsep) + list(EXTRA_TOOL_DIRS)
    found = []
    for d in dict.fromkeys(d for d in dirs if d):
        path = os.path.join(d, "mke2fs")
        if not (os.path.isfile(path) and os.access(path, os.X_OK)):
            continue
        version = mke2fs_version(path)
        if version == want:
            return path
        found.append(f"{path}: {version}")
    raise BuildError(f"needs the mke2fs of e2fsprogs {MKE2FS_VERSION} (on a Mac: brew install e2fsprogs); found "
                     + ("; ".join(found) if found else "none"))


def download_verified(url: str, path: str, sha256: str) -> None:
    """path gets the pinned file from the download cache (tools/fetch.py: PP_DL; the network only for an entry
    the cache lacks, never with PP_OFFLINE=1)."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    try:
        fetch.get(path, [url], sha256)
    except fetch.FetchError as exc:
        raise BuildError(f"{url}: {exc}")


# ---------------------------------------------------------- pinned inputs ---

def pin_label(pin: dict) -> str:
    """How a pin names its file, for messages and records: "<package> <output>" (the build cache), "<package>
    <file>" (a package's files), the URL (the download cache) or the repository path."""
    if isinstance(pin.get("package"), str):
        return f"{pin['package']} {pin.get('output') or pin.get('file')}"
    return pin.get("path") or pin.get("url") or "?"


def pinned_file(repo_root: str, pin: dict) -> str:
    """The file a pin names: a package's output in the build cache ("package" and "output", with "chip" for a package
    built per chip; tools/pkg.py builds it when the cache lacks it), a file of a package without a build ("package" and
    "file": its download cache entry), a download ("url" and "sha256" or "deb_sha256": the download cache) or a file in
    the repository ("path"). The caller checks the bytes against the pin's hash."""
    try:
        if isinstance(pin.get("package"), str) and isinstance(pin.get("output"), str):
            target = pin["package"] + (f":{pin['chip']}" if isinstance(pin.get("chip"), str) else "")
            return pkg.path(target, pin["output"], repo_root)
        if isinstance(pin.get("package"), str) and isinstance(pin.get("file"), str):
            return pkg.source_file(pin["package"], pin["file"], repo_root)
        if isinstance(pin.get("url"), str) and not pin.get("path"):
            return fetch.ensure([pin["url"]], pin.get("sha256") or pin.get("deb_sha256"), pin.get("bytes"))
    except (pkg.PkgError, pkg.sdk.SdkError, fetch.FetchError) as exc:
        raise BuildError(f"{pin_label(pin)}: {exc}") from None
    if not inside(pin.get("path")):
        raise BuildError(f"{pin_label(pin)}: a pin names a package output, a package file, a download or a path "
                         f"inside the repository")
    return os.path.join(repo_root, pin["path"])


def read_pinned(repo_root: str, pin: dict, what: str) -> bytes:
    """The bytes of the file a pin names (pinned_file), checked against its sha256 (and bytes, when it has one)."""
    path = pinned_file(repo_root, pin)
    try:
        with open(path, "rb") as fh:
            data = fh.read()
    except OSError as exc:
        raise BuildError(f"{what}: cannot read {pin_label(pin)}: {exc}")
    if sha256_bytes(data) != pin["sha256"] or ("bytes" in pin and len(data) != pin["bytes"]):
        raise BuildError(f"{what}: {pin_label(pin)} is {sha256_bytes(data)[:12]} ({len(data)} bytes), pinned "
                         f"{pin['sha256'][:12]} ({pin.get('bytes')} bytes)")
    return data


# --------------------------------------------------------------- BusyBox ---

def busybox_deb(repo_root: str, spec: dict) -> str:
    """Debian's busybox-static package (the pin's url and deb_sha256): the download cache's entry, read only."""
    path = pinned_file(repo_root, {"url": spec["url"], "sha256": spec["deb_sha256"]})
    found = sha256_file(path)
    if found != spec["deb_sha256"]:
        raise BuildError(f"BusyBox .deb hash mismatch: {found}")
    return path


def extract_deb_member(deb_path: str, member: str) -> bytes:
    """Reads one file out of a .deb as data. Nothing is unpacked to disk or run."""
    with open(deb_path, "rb") as fh:
        deb = fh.read()
    if deb[:8] != b"!<arch>\n":
        raise BuildError("not an ar archive")
    offset = 8
    while offset < len(deb):
        header = deb[offset:offset + 60]
        name = header[:16].strip().decode("ascii")
        size = int(header[48:58])
        if name.startswith("data.tar"):
            data = deb[offset + 60:offset + 60 + size]
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tar:
                extracted = tar.extractfile(member)
                if extracted is None:
                    raise BuildError(f"{member} is not a regular file in the .deb")
                return extracted.read()
        offset += 60 + size + (size & 1)
    raise BuildError("no data.tar member in the .deb")


def inspect_elf(blob: bytes) -> dict:
    """Parses the ELF headers only. Raises unless it is a static AArch64 executable."""
    if blob[:4] != b"\x7fELF":
        raise BuildError("BusyBox is not an ELF file")
    if blob[4] != 2 or blob[5] != 1:
        raise BuildError("BusyBox is not a 64-bit little-endian ELF")
    e_type, e_machine = struct.unpack("<HH", blob[16:20])
    if e_machine != 183:
        raise BuildError(f"BusyBox e_machine is {e_machine}, expected 183 (AArch64)")
    if e_type not in (2, 3):
        raise BuildError(f"BusyBox e_type is {e_type}, not an executable")
    e_phoff = struct.unpack("<Q", blob[32:40])[0]
    e_phentsize, e_phnum = struct.unpack("<HH", blob[54:58])
    has_interp = False
    has_dynamic = False
    min_kernel = None
    for i in range(e_phnum):
        ph = blob[e_phoff + i * e_phentsize:e_phoff + (i + 1) * e_phentsize]
        p_type = struct.unpack("<I", ph[:4])[0]
        p_offset, _vaddr, _paddr, p_filesz = struct.unpack("<QQQQ", ph[8:40])
        if p_type == 3:
            has_interp = True
        elif p_type == 2:
            has_dynamic = True
        elif p_type == 4:
            note = blob[p_offset:p_offset + p_filesz]
            pos = 0
            while pos + 12 <= len(note):
                namesz, descsz, ntype = struct.unpack("<III", note[pos:pos + 12])
                name = note[pos + 12:pos + 12 + namesz]
                desc_at = pos + 12 + ((namesz + 3) & ~3)
                if name == b"GNU\0" and ntype == 1 and descsz >= 16:
                    _os, major, minor, patch = struct.unpack("<IIII", note[desc_at:desc_at + 16])
                    min_kernel = (major, minor, patch)
                pos = desc_at + ((descsz + 3) & ~3)
    if has_interp or has_dynamic:
        raise BuildError("BusyBox is not statically linked")
    if min_kernel is None:
        raise BuildError("BusyBox has no GNU ABI note, so its minimum kernel is unknown")
    if min_kernel > MAX_MINIMUM_KERNEL:
        raise BuildError(f"BusyBox needs kernel {min_kernel}, newer than {'.'.join(map(str, MAX_MINIMUM_KERNEL))}")
    return {"class": "ELF64", "machine": "AArch64", "e_type": e_type,
            "static": True, "minimum_kernel": ".".join(map(str, min_kernel))}


def read_applets(blob: bytes) -> list:
    """Reads the applet name table from the binary. It is never executed."""
    start = blob.find(b"[\0[[\0")
    if start < 0:
        raise BuildError("BusyBox applet table not found")
    names = []
    pos = start
    while True:
        end = blob.find(b"\0", pos)
        name = blob[pos:end]
        if not name:
            return names
        names.append(name.decode("ascii"))
        pos = end + 1


def read_version(blob: bytes) -> str:
    found = re.search(rb"BusyBox v[0-9][^\0\n]*\(Debian[^\0\n]*\)", blob)
    if not found:
        raise BuildError("BusyBox version string not found")
    return found.group(0).decode("ascii")


# ------------------------------------------------- boot-speed options ---

def parse_address(value, what: str) -> int:
    if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]+", value):
        return int(value, 16)
    raise BuildError(f"{what}: {value!r} is not a hex address such as \"0x03e80000\"")


def check_lz4_frame(payload: bytes) -> dict:
    """The frame as ulz4fn reads it (lib/lz4_wrapper.c): magic, version 1, independent
    blocks, reserved bits zero; then blocks up to the end mark. Here also: exactly the tested
    flags, blocks no larger than the frame says, and nothing after the content checksum."""
    if len(payload) < 7 or struct.unpack("<I", payload[:4])[0] != LZ4_FRAME_MAGIC:
        raise BuildError(f"{UIMAGE_NAME}: payload is not an LZ4 frame")
    if (payload[4], payload[5]) != (LZ4_FLG, LZ4_BD):
        raise BuildError(f"{UIMAGE_NAME}: LZ4 frame flags {payload[4]:#04x} {payload[5]:#04x}, expected "
                         f"{LZ4_FLG:#04x} {LZ4_BD:#04x} (independent 4 MiB blocks, no block checksums)")
    pos, blocks = 7, 0
    while True:
        if pos + 4 > len(payload):
            raise BuildError(f"{UIMAGE_NAME}: LZ4 frame ends inside a block header (truncated)")
        raw = struct.unpack("<I", payload[pos:pos + 4])[0]
        pos += 4
        if raw == 0:
            break
        size = raw & 0x7FFFFFFF
        if size > LZ4_BLOCK_MAX or pos + size > len(payload):
            raise BuildError(f"{UIMAGE_NAME}: LZ4 block {blocks} of {size} bytes does not fit (truncated?)")
        pos += size
        blocks += 1
    if pos + 4 != len(payload):
        raise BuildError(f"{UIMAGE_NAME}: {len(payload) - pos} bytes after the LZ4 end mark, expected the "
                         "4-byte content checksum")
    return {"blocks": blocks, "flg": f"{LZ4_FLG:#04x}", "bd": f"{LZ4_BD:#04x}"}


# U-Boot's own decoder, built for the host: lib/lz4_wrapper.c (which includes lib/lz4.c)
# with tools/uboot-lz4-host/ standing in for the U-Boot headers it includes.
LZ4_HOST_SOURCE = os.path.join("tools", "uboot-lz4-host", "decode.c")
# The U-Boot files the decoder is built from, byte for byte from U-Boot v2026.01, the source of both chips' loaders
# (packages/u-boot-sunxi/package.json source; THIRD_PARTY.md): UBOOT_FILES/u-boot/<path> is <path> in that source
# (lib/lz4_wrapper.c, lib/lz4.c, include/u-boot/lz4.h).
UBOOT_FILES = os.path.join("tools", "uboot-lz4-host")


def build_lz4_host_decoder(work_dir: str, cc: str, repo_root: str = None) -> str:
    """repo_root: the repository the decoder's source is read from: the calling family's REPO_ROOT (tests point
    a family's at a copy); None for this module's."""
    root = REPO_ROOT if repo_root is None else repo_root
    out = os.path.join(work_dir, "uboot-lz4-decode")
    shim = os.path.join(root, "tools", "uboot-lz4-host")
    result = subprocess.run([cc, "-std=gnu99", "-O2", "-w", "-I", shim,
                             "-I", os.path.join(root, UBOOT_FILES, "u-boot", "include"),
                             "-I", os.path.join(root, UBOOT_FILES, "u-boot", "lib"),
                             "-o", out, os.path.join(root, LZ4_HOST_SOURCE)],
                            capture_output=True, text=True, stdin=subprocess.DEVNULL)
    if result.returncode:
        raise BuildError(f"cannot build U-Boot's LZ4 decoder for the host: {result.stderr.strip()[:400]}")
    return out


def host_decode_lz4(decoder: str, payload: bytes, out_limit: int, work_dir: str) -> bytes:
    """Runs ulz4fn on the payload as bootm does (output room = SYS_BOOTM_LEN) and returns
    what it wrote. Any error ulz4fn returns would reset the board in bootm."""
    src = os.path.join(work_dir, "lz4-payload.bin")
    dst = os.path.join(work_dir, "lz4-decoded.bin")
    with open(src, "wb") as fh:
        fh.write(payload)
    result = subprocess.run([decoder, src, str(out_limit), dst], capture_output=True, text=True,
                            stdin=subprocess.DEVNULL)
    if result.returncode:
        raise BuildError(f"{UIMAGE_NAME}: U-Boot's ulz4fn refuses it on the host: {result.stdout.strip()} "
                         f"{result.stderr.strip()}: bootm would reset the board")
    with open(dst, "rb") as fh:
        data = fh.read()
    os.unlink(src)
    os.unlink(dst)
    return data


# ------------------------------------------------------------------- DTB ---

def fdt_nodes(blob: bytes) -> list:
    """Returns [(path, {property: (offset of value, length)})] in file order."""
    magic, _total, off_struct, off_strings = struct.unpack(">IIII", blob[:16])
    if magic != 0xD00DFEED:
        raise BuildError("not a device tree blob")
    size_struct = struct.unpack(">I", blob[36:40])[0]
    nodes, stack = [], []
    pos, limit = off_struct, off_struct + size_struct
    while pos < limit:
        token = struct.unpack(">I", blob[pos:pos + 4])[0]
        pos += 4
        if token == 1:  # FDT_BEGIN_NODE
            end = blob.index(b"\0", pos)
            name = blob[pos:end].decode("ascii")
            pos = (end + 4) & ~3
            path = (stack[-1][0].rstrip("/") + "/" + name) if stack else "/"
            node = (path, {})
            stack.append(node)
            nodes.append(node)
        elif token == 2:  # FDT_END_NODE
            stack.pop()
        elif token == 3:  # FDT_PROP
            length, nameoff = struct.unpack(">II", blob[pos:pos + 8])
            pos += 8
            end = blob.index(b"\0", off_strings + nameoff)
            stack[-1][1][blob[off_strings + nameoff:end].decode("ascii")] = (pos, length)
            pos = (pos + length + 3) & ~3
        elif token == 4:  # FDT_NOP
            continue
        elif token == 9:  # FDT_END
            break
        else:
            raise BuildError(f"bad device tree token {token}")
    return nodes


def fdt_cells(blob: bytes, props: dict, name: str, path: str = "") -> list:
    """A property's value as a list of u32 cells ([] for an empty property)."""
    if name not in props:
        raise BuildError(f"{path}: no {name}")
    offset, length = props[name]
    if length % 4:
        raise BuildError(f"{path}: {name} is {length} bytes, not whole cells")
    return list(struct.unpack(f">{length // 4}I", blob[offset:offset + length]))


# ------------------------------------------------------------------- MBR ---

def chs(lba: int) -> bytes:
    """CHS bytes for 255 heads and 63 sectors. Linux and U-Boot read only the LBA."""
    cylinder = lba // (255 * 63)
    if cylinder > 1023:
        return b"\xfe\xff\xff"
    head = (lba // 63) % 255
    sector = lba % 63 + 1
    return bytes((head, sector | ((cylinder >> 2) & 0xC0), cylinder & 0xFF))


# Written at the start of sector 0, whose bytes 0-439 no boot ROM reads (the loaders start at sector 16 or 64).
# Bytes 148-155 fill a tar header's checksum field with letters, so archive readers never take the sector for tar.
MBR_MARKER = b"PaperPlane".ljust(148, b"\0") + b"PaperPlane"


def build_mbr(signature: int, layout: Layout = LAYOUT) -> bytes:
    mbr = bytearray(SECTOR)
    mbr[:len(MBR_MARKER)] = MBR_MARKER
    mbr[440:444] = struct.pack("<I", signature)
    # Entries 1, 2 and 4; entry 3 (GAMES) is added by the first boot (ppgrow).
    for index, (ptype, start, count) in (
            (0, (layout.p1_type, layout.p1_start, layout.p1_sectors)),
            (1, (layout.p2_type, layout.p2_start, layout.p2_sectors)),
            (3, (layout.p4_type, layout.p4_start, layout.p4_sectors))):
        at = 446 + 16 * index
        mbr[at] = 0  # not marked active, same as ArkOS4Clone
        mbr[at + 1:at + 4] = chs(start)
        mbr[at + 4] = ptype
        mbr[at + 5:at + 8] = chs(start + count - 1)
        mbr[at + 8:at + 16] = struct.pack("<II", start, count)
    mbr[510:512] = b"\x55\xaa"
    return bytes(mbr)


# ------------------------------------------------------------------ ext4 ---

class Ext4:
    """Small read-only ext4 reader, also used to fix ownership.

    Handles the features this image enables: no journal, no checksums, no 64bit,
    no htree. Debugfs is not available on this host, so this is how the root
    filesystem gets verified.
    """

    def __init__(self, data) -> None:
        self.data = data
        sb = bytes(data[1024:2048])
        if struct.unpack("<H", sb[0x38:0x3A])[0] != 0xEF53:
            raise BuildError("not an ext filesystem")
        self.sb = sb
        self.block_size = 1024 << struct.unpack("<I", sb[0x18:0x1C])[0]
        self.blocks_count = struct.unpack("<I", sb[0x04:0x08])[0]
        self.first_data_block = struct.unpack("<I", sb[0x14:0x18])[0]
        self.blocks_per_group = struct.unpack("<I", sb[0x20:0x24])[0]
        self.inodes_per_group = struct.unpack("<I", sb[0x28:0x2C])[0]
        self.inodes_count = struct.unpack("<I", sb[0x00:0x04])[0]
        self.inode_size = struct.unpack("<H", sb[0x58:0x5A])[0]
        self.state = struct.unpack("<H", sb[0x3A:0x3C])[0]
        self.rev_level = struct.unpack("<I", sb[0x4C:0x50])[0]
        self.feature_compat, self.feature_incompat, self.feature_ro_compat = \
            struct.unpack("<III", sb[0x5C:0x68])
        self.journal_inum = struct.unpack("<I", sb[0xE0:0xE4])[0]
        self.label = sb[0x78:0x88].rstrip(b"\0").decode("ascii", "replace")
        self.group_count = (self.blocks_count - self.first_data_block
                            + self.blocks_per_group - 1) // self.blocks_per_group
        if self.feature_incompat & 0x80:
            raise BuildError("64bit is enabled")
        if self.feature_ro_compat & (0x10 | 0x400):
            raise BuildError("group or metadata checksums are enabled")

    def _group_desc(self, group: int) -> bytes:
        at = (self.first_data_block + 1) * self.block_size + group * 32
        return bytes(self.data[at:at + 32])

    def inode_offset(self, ino: int) -> int:
        group, index = (ino - 1) // self.inodes_per_group, (ino - 1) % self.inodes_per_group
        table = struct.unpack("<I", self._group_desc(group)[8:12])[0]
        return table * self.block_size + index * self.inode_size

    def inode_in_use(self, ino: int) -> bool:
        group, index = (ino - 1) // self.inodes_per_group, (ino - 1) % self.inodes_per_group
        bitmap = struct.unpack("<I", self._group_desc(group)[4:8])[0]
        return bool(self.data[bitmap * self.block_size + index // 8] >> (index % 8) & 1)

    def used_inodes(self):
        for ino in range(1, self.inodes_count + 1):
            if self.inode_in_use(ino):
                yield ino

    def inode(self, ino: int) -> dict:
        raw = bytes(self.data[self.inode_offset(ino):self.inode_offset(ino) + self.inode_size])
        size = struct.unpack("<I", raw[4:8])[0] | struct.unpack("<I", raw[0x6C:0x70])[0] << 32
        return {
            "mode": struct.unpack("<H", raw[0:2])[0],
            "uid": struct.unpack("<H", raw[2:4])[0] | struct.unpack("<H", raw[0x78:0x7A])[0] << 16,
            "gid": struct.unpack("<H", raw[0x18:0x1A])[0] | struct.unpack("<H", raw[0x7A:0x7C])[0] << 16,
            "size": size,
            "flags": struct.unpack("<I", raw[0x20:0x24])[0],
            "acl": struct.unpack("<I", raw[0x68:0x6C])[0],
            "block": raw[0x28:0x64],
        }

    def _extents(self, node: bytes):
        magic, entries, _max, depth = struct.unpack("<HHHH", node[:8])
        if magic != 0xF30A:
            raise BuildError("bad extent header")
        for i in range(entries):
            item = node[12 + 12 * i:24 + 12 * i]
            if depth == 0:
                logical, length, hi, lo = struct.unpack("<IHHI", item)
                if length > 32768:  # unwritten extent
                    length -= 32768
                yield logical, (hi << 32) | lo, length
            else:
                _logical, lo, hi, _unused = struct.unpack("<IIHH", item)
                child = ((hi << 32) | lo) * self.block_size
                yield from self._extents(bytes(self.data[child:child + self.block_size]))

    def read(self, ino: int) -> bytes:
        info = self.inode(ino)
        if stat.S_ISLNK(info["mode"]) and not info["flags"] & 0x80000:
            return info["block"][:info["size"]]
        if not info["flags"] & 0x80000:
            raise BuildError(f"inode {ino} does not use extents")
        out = bytearray(info["size"])
        for logical, physical, length in self._extents(info["block"]):
            start = logical * self.block_size
            if start >= info["size"]:
                continue
            count = min(length * self.block_size, info["size"] - start)
            at = physical * self.block_size
            out[start:start + count] = self.data[at:at + count]
        return bytes(out)

    def listdir(self, ino: int) -> dict:
        data = self.read(ino)
        entries = {}
        pos = 0
        while pos + 8 <= len(data):
            child, rec_len, name_len, _ftype = struct.unpack("<IHBB", data[pos:pos + 8])
            if rec_len < 8:
                raise BuildError("bad directory entry")
            if child:
                entries[data[pos + 8:pos + 8 + name_len].decode("utf-8")] = child
            pos += rec_len
        return entries

    def walk(self, ino: int = 2, prefix: str = "") -> dict:
        """Returns {path: inode number} for the whole tree, without following links."""
        out = {prefix or "/": ino}
        for name, child in sorted(self.listdir(ino).items()):
            if name in (".", ".."):
                continue
            path = f"{prefix}/{name}"
            if stat.S_ISDIR(self.inode(child)["mode"]):
                out.update(self.walk(child, path))
            else:
                out[path] = child
        return out


def normalize_ext4_inodes(data: bytearray) -> int:
    """Sets every used inode to uid 0, gid 0 and the fixed timestamp.

    mke2fs -d keeps the host owner and ctime, and debugfs is not available on this
    host. Everything on the device runs as root, so the file owner is for correctness
    rather than access. Patching in place is only safe because this image has no
    metadata checksums, which the Ext4 constructor checks.
    """
    fs = Ext4(data)
    epoch = struct.pack("<I", FIXED_EPOCH)
    changed = 0
    for ino in fs.used_inodes():
        at = fs.inode_offset(ino)
        data[at + 0x02:at + 0x04] = b"\0\0"          # i_uid
        data[at + 0x18:at + 0x1A] = b"\0\0"          # i_gid
        data[at + 0x78:at + 0x7C] = b"\0\0\0\0"      # i_uid_high, i_gid_high
        for field in (0x08, 0x0C, 0x10):             # atime, ctime, mtime
            data[at + field:at + field + 4] = epoch
        if fs.inode_size >= 0x98:
            data[at + 0x84:at + 0x90] = bytes(12)    # sub-second parts
            data[at + 0x90:at + 0x94] = epoch        # crtime
            data[at + 0x94:at + 0x98] = bytes(4)
        changed += 1
    return changed


# ------------------------------------------------- device facts and hooks ---

# The device's data (devices/<name>/device.json with its chip's device_defaults, image/devicedata.py) gives one value
# per key of this fixed list; the builder writes them to DEVICE_FACTS_CONF as PP_KEY='value' lines, which common.sh
# device_facts sources after the first frame. Each value must match its key's pattern, and no value can hold a quote,
# $, a backquote, a backslash or a control character, so the file only assigns. devices/<name>/hooks.sh (optional)
# holds pp_dev_* functions only, installed as DEVICE_HOOKS_PATH.
DEVICE_FACTS_NAME = "device.json"
DEVICE_HOOKS_NAME = "hooks.sh"
DEVICE_FACTS_CONF = "etc/paperplane-device"
DEVICE_HOOKS_PATH = "lib/paperplane/device-hooks.sh"
# chips/<chip>/chip.json's "family" (the chip device.json names): the boot module of image/boot/ that writes the
# device's BOOT and loader range (tools/build_image.py).
FAMILIES = {"rk3326-extlinux": "rockchip", "h700-extlinux": "extlinux"}
# device.json's "pins": the device's own pins file, a .json file of manifest/
# (manifest/a10mini-v4-image-inputs.json for the A10 Mini V4, manifest/rg-sp-image-inputs.json for the RG SP). Its
# device.path must be the device's folder. A family builds any device that names its own pins, and refuses one
# that names none (tools/build_image.py).
PINS_DIR = "manifest"
PINS_NAME = re.compile(r"[a-z0-9][a-z0-9-]{0,63}\.json")


def device_pins_file(record: dict, where: str) -> str:
    """The pins file a device.json record names ("pins"), as a repository path: manifest/<name>.json."""
    name = record.get("pins") if isinstance(record, dict) else None
    if name is None:
        raise BuildError(f"{where}: no pins: name the device's own pins file as \"pins\": "
                         f"\"{PINS_DIR}/<name>.json\"")
    head, _, tail = name.partition("/") if isinstance(name, str) else ("", "", "")
    if head != PINS_DIR or not PINS_NAME.fullmatch(tail):
        raise BuildError(f"{where}: pins {name!r} is not a file of {PINS_DIR}/ named <letters, digits, ->.json")
    return name


def inside(rel) -> bool:
    """A repository path that stays inside it: relative, not empty, no '..'."""
    return isinstance(rel, str) and bool(rel) and not rel.startswith("/") and ".." not in rel.split("/")


# A device's pins in two parts: the device's own part, the file its device.json names, names the chip-wide part as
# "chip"; the two merge into the one dict the family reads (merge_pins). The build id covers the merged pins.
CHIP_KEY = "chip"
# The chip-wide part: chips/<chip>/chip.json.
CHIP_FILE = re.compile(r"chips/[a-z0-9][a-z0-9-]{0,63}/chip\.json")


def read_pins_part(repo_root: str, rel: str) -> dict:
    """One pins file, format 1, with its lock (locks/<rel>: the expected output hashes) merged in."""
    path = os.path.join(repo_root, rel)
    if not os.path.isfile(path):
        raise BuildError(f"{rel}: no such file")
    with open(path, "rb") as fh:
        try:
            part = json.load(fh)
        except ValueError as exc:
            raise BuildError(f"{rel}: not JSON ({exc})")
    if not isinstance(part, dict) or part.get("format") != 1:
        raise BuildError(f"{rel}: format {part.get('format') if isinstance(part, dict) else None} is not one this "
                         "builder knows")
    return read_locked_doc(repo_root, rel, part)


def read_locked_doc(repo_root: str, rel: str, doc):
    """A pins file already read (doc) with its lock merged in (tools/locks.py)."""
    try:
        return locks.merged(doc, repo_root, rel)
    except locks.LockError as exc:
        raise BuildError(str(exc))


def read_locked(repo_root: str, rel: str):
    """Any pins file of the repository (a build record too) with its lock merged in."""
    path = os.path.join(repo_root, rel)
    try:
        with open(path, "rb") as fh:
            doc = json.load(fh)
    except (OSError, ValueError) as exc:
        raise BuildError(f"{rel}: cannot read it ({exc})")
    return read_locked_doc(repo_root, rel, doc)


def merge_pins(chip: dict, part: dict, where: str, path: str = "") -> dict:
    """The chip part and a device part as one: objects merge key by key; a key in both is refused, but for a text
    (comment, *_evidence: joined, the chip's first) and entry_args (joined, the chip's first, a word in both refused).
    So kernel.pins and the module sets merge per entry."""
    out = dict(chip)
    for key, value in part.items():
        at = f"{path}.{key}" if path else key
        if key not in chip:
            out[key] = value
        elif at == "format":
            continue  # both 1 (read_pins_part)
        elif isinstance(chip[key], dict) and isinstance(value, dict):
            out[key] = merge_pins(chip[key], value, where, at)
        elif (key == "comment" or key.endswith("_evidence")) and isinstance(chip[key], str) and isinstance(value, str):
            out[key] = chip[key] + " " + value
        elif at == "entry_args" and isinstance(chip[key], list) and isinstance(value, list):
            words = [str(w.get("arg")) if isinstance(w, dict) else str(w) for w in chip[key] + value]
            if len(set(words)) != len(words):
                raise BuildError(f"{where}: entry_args: a word in both parts")
            out[key] = chip[key] + value
        else:
            raise BuildError(f"{where}: {at} is in both the chip part and the device part: each pin has one place")
    return out


def load_pins_parts(repo_root: str, manifest: str, check_part) -> dict:
    """The device's pins: its own part (manifest) checked by the family's check_part(part, where), merged with the chip
    part it names; the chip part names no chip and no device."""
    part = read_pins_part(repo_root, manifest)
    check_part(part, manifest)
    chip_rel = part[CHIP_KEY]
    chip = read_pins_part(repo_root, chip_rel)
    if CHIP_KEY in chip or "device" in chip:
        raise BuildError(f"{chip_rel}: a chip part names no chip and no device")
    return merge_pins(chip, part, f"{manifest} and {chip_rel}")


# PaperPlane's test words, one list for every device: manifest/test-words.json in this
# repository (never a family's REPO_ROOT, which tests point at a copy of the family's inputs). A family refuses each
# name in a plain image (test_word_names); each family's pins hold the record, so the build id covers it.
TEST_WORDS = os.path.join("manifest", "test-words.json")
TEST_WORD_KEYS = {"comment", "format", "words"}
TEST_WORD_NAME = re.compile(r"pp_[a-z0-9_]{1,31}")


def load_test_words() -> dict:
    """manifest/test-words.json, checked: words, a list of distinct pp_ names."""
    where = TEST_WORDS
    with open(os.path.join(REPO_ROOT, TEST_WORDS), "rb") as fh:
        try:
            record = json.load(fh)
        except ValueError as exc:
            raise BuildError(f"{where}: not JSON ({exc})")
    if not isinstance(record, dict) or set(record) != TEST_WORD_KEYS or record["format"] != 1:
        raise BuildError(f"{where}: needs exactly {', '.join(sorted(TEST_WORD_KEYS))}, format 1")
    field = record["words"]
    if not isinstance(field, list) or not all(isinstance(n, str) and TEST_WORD_NAME.fullmatch(n) for n in field):
        raise BuildError(f"{where}: words must be a list of names pp_<letters, digits, _>")
    if len(set(field)) != len(field):
        raise BuildError(f"{where}: a name is given twice in words")
    return record


def test_word_names(record: dict, family: str) -> set:
    """The names every family refuses as test words: load_test_words's words."""
    return set(record["words"])


_FACT_WORDS = r"(?:[A-Za-z0-9_.-]+(?: [A-Za-z0-9_.-]+)*)?"
_FACT_NUMBER = r"(?:[1-9][0-9]{0,4})?"
_FACT_FLAG = r"[01]"
DEVICE_FACT_KEYS = {
    "PP_DEVICE": r"[a-z0-9][a-z0-9-]{0,31}",
    "PP_TITLE": r"(?:[A-Z0-9][A-Z0-9 .+-]{0,39})?",
    "PP_INPUT_JOYPAD": r"(?:[A-Za-z0-9_][A-Za-z0-9 _.,:+-]{0,63})?",
    "PP_INPUT_POWER": r"(?:[A-Za-z0-9_][A-Za-z0-9 _.,:+-]{0,63})?",
    "PP_KEY_SELECT": _FACT_NUMBER,
    "PP_KEY_START": _FACT_NUMBER,
    "PP_KEY_X": _FACT_NUMBER,
    "PP_KEY_Y": _FACT_NUMBER,
    "PP_BACKLIGHT_FALLBACK": _FACT_NUMBER,
    "PP_RESTART_WORD": r"(?:[A-Z][a-z]{1,31})?",
    "PP_LOADER_KIND": r"(?:rk_slot_crc|sha256)?",
    "PP_LOADER_SLOT_SECTOR": r"(?:[1-9][0-9]{0,9})?",
    "PP_LOADER_READ": r"(?:every_record|test_first_record_or_failure_poweroff)?",
    "PP_CAP_SDTUNE": _FACT_FLAG,
    "PP_CAP_SEQUENCE": _FACT_FLAG,
    "PP_SEQ_DIR": r"(?:[a-z0-9_][a-z0-9_.-]{0,31})?",
    "PP_SEQ_CONF": r"(?:[a-z0-9_][a-z0-9_.-]{0,63})?",
    "PP_SEQ_ENTRY_MAX": _FACT_NUMBER,
    "PP_SEQ_LABEL": r"(?:[A-Za-z][A-Za-z0-9_-]{0,15})?",
    "PP_CAP_REBOOT_TEST": _FACT_FLAG,
    "PP_CAP_WIFI_HOST": _FACT_FLAG,
    "PP_WIFI_KEEP_LEASE": _FACT_FLAG,
    "PP_WIFI_ASK_ADDRESS": _FACT_FLAG,
    "PP_WIFI_CHANNEL_FIRST": _FACT_FLAG,
    "PP_RECORD_DEVFREQ": _FACT_WORDS,
    "PP_RECORD_MIXER": r"(?:[0-9]{1,2} [A-Za-z0-9_][A-Za-z0-9 _.-]{0,39})?",
    "PP_RECORD_LIBPATH": r"(?:/[A-Za-z0-9_][A-Za-z0-9_./-]{0,127}(?::/[A-Za-z0-9_][A-Za-z0-9_./-]{0,127}){0,7})?",
    "PP_RECORD_NODES": _FACT_WORDS,
    "PP_RECORD_MMC_GLOB": r"(?:\*\.[A-Za-z0-9_-]{1,31})?",
    "PP_RECORD_REGULATORS": _FACT_WORDS,
    # One logger.sh: the record's "power supply" files ("<entry>/<file>"; none: every entry by type), and the shared
    # parts a device's record has without the test word too (boot-record.sh record_has).
    "PP_RECORD_SUPPLIES": r"(?:[A-Za-z0-9_.:-]{1,40}/[a-z_]{1,32}(?: [A-Za-z0-9_.:-]{1,40}/[a-z_]{1,32}){0,15})?",
    "PP_RECORD_ALWAYS": r"(?:(?:stages|entry|backlight)(?: (?:stages|entry|backlight)){0,2})?",
    "PP_GPU_MODULES": r"(?:[a-z0-9_]{1,40}(?: [a-z0-9_]{1,40}){0,15})?",
    "PP_SLEEP_STUB_REGS": r"(?:0x[0-9a-f]{8}(?: 0x[0-9a-f]{8}){0,31})?",
    "PP_WIFI_HOST_NODE": r"(?:[a-z0-9_][A-Za-z0-9_,.@-]{0,63}(?:/[A-Za-z0-9_][A-Za-z0-9_,.@-]{0,63}){0,7})?",
    # What the custom menu does on the device, for the menu to read after its first frame (a missing file or key is
    # the menu's built-in value for its platform). No script in system/ reads them. The lid; the headphone jack
    # switching the speaker; a Power tap or the lid sleeping on the charger; the first game's read-ahead; the
    # speaker's warm-up before a clip; the F+Start text menu.
    "PP_CAP_LID": _FACT_FLAG,
    "PP_CAP_JACK_SPEAKER": _FACT_FLAG,
    "PP_CAP_SLEEP_ON_CHARGER": _FACT_FLAG,
    "PP_CAP_READAHEAD": _FACT_FLAG,
    "PP_CAP_SPEAKER_WARMUP": _FACT_FLAG,
    "PP_CAP_TEXT_MENU": _FACT_FLAG,
    # The custom menu's base text size step, Settings > Text size's Normal (its Large one step more): 1 (12 x 24 body
    # text), 2 (16 x 32) or 3 (24 x 48). The menu reads it after its first frame, always step 1's.
    "PP_TEXT_SIZE": r"[123]",
    # The device's name the custom menu's Settings > About shows.
    "PP_DEVICE_NAME": r"[A-Za-z0-9][A-Za-z0-9 .+-]{0,39}",
    # The device has Wi-Fi for the custom menu's Wi-Fi and File transfer settings (1), or the
    # menu hides them (0). The menu reads it after its first frame; no script in system/ reads it.
    "PP_CAP_WIFI": _FACT_FLAG,
    # One custom menu binary for every chip: the device has a TV output (capabilities.hdmi) and Bluetooth
    # controllers (wireless.bluetooth); the menu runs their code only with 1. Read after its first frame; no script in
    # system/ reads them (ppbt has its own device.conf).
    "PP_CAP_HDMI": _FACT_FLAG,
    "PP_CAP_BLUETOOTH": _FACT_FLAG,
    "PP_CAP_STICKS": r"[0-4]?",
}
# The button codes the text menu names from the facts (common.sh key_name, menu.sh): each a different code.
INPUT_CODE_FACTS = (("select_code", "PP_KEY_SELECT"), ("start_code", "PP_KEY_START"), ("x_code", "PP_KEY_X"),
                    ("y_code", "PP_KEY_Y"))
# Whatever a key's pattern says: never these in a value of a file the shell sources.
FACT_FORBIDDEN = re.compile(r"['$`\\\x00-\x1f\x7f]")
# What a capability needs beside it: a key that is 1 needs these keys non-empty.
FACT_NEEDS = {
    ("PP_CAP_SEQUENCE", "1"): ("PP_SEQ_DIR", "PP_SEQ_CONF", "PP_SEQ_ENTRY_MAX", "PP_SEQ_LABEL"),
    ("PP_CAP_WIFI_HOST", "1"): ("PP_WIFI_HOST_NODE",),
    ("PP_LOADER_KIND", "rk_slot_crc"): ("PP_LOADER_SLOT_SECTOR", "PP_LOADER_READ"),
    ("PP_LOADER_KIND", "sha256"): ("PP_LOADER_READ",),
}
# hooks.sh: at the top level only blank lines, comments, "pp_dev_<name>() {" and the closing "}";
# every other line is indented (a function's body).
HOOK_DEF = re.compile(r"pp_dev_[a-z0-9_]{1,40}\(\) \{")


def check_device_hooks(text: str, where: str) -> list:
    """The hooks file's rules: returns its function names, in order."""
    names, open_def = [], None
    for number, line in enumerate(text.split("\n"), 1):
        if "\x00" in line:
            raise BuildError(f"{where}:{number}: a NUL byte")
        if not line or line[0] in " \t#":
            continue
        if HOOK_DEF.fullmatch(line):
            if open_def:
                raise BuildError(f"{where}:{number}: {line} inside {open_def}")
            open_def = line.split("(", 1)[0]
            if open_def in names:
                raise BuildError(f"{where}:{number}: {open_def} is defined twice")
            names.append(open_def)
        elif line == "}" and open_def:
            open_def = None
        else:
            raise BuildError(f"{where}:{number}: only pp_dev_* function definitions may be at the top level, "
                             f"found {line[:60]!r}")
    if open_def:
        raise BuildError(f"{where}: {open_def} has no closing }} at the start of a line")
    if not names:
        raise BuildError(f"{where}: no pp_dev_* function")
    return names


def device_file_hashes(repo_root: str, pins: dict, where: str) -> dict:
    """The device folder's files the build reads (the pins' device.files, a list of names: git versions them, so no
    hash is pinned), each with its SHA-256 for the build's identity and report."""
    names = pins["device"].get("files")
    if not isinstance(names, list) or not all(isinstance(n, str) and inside(n) for n in names) \
            or len(set(names)) != len(names):
        raise BuildError(f"{where}: device.files is a list of the device folder's file names")
    found = {}
    for rel in sorted(names):
        path = os.path.join(repo_root, pins["device"]["path"], rel)
        if not os.path.isfile(path):
            raise BuildError(f"{pins['device']['path']}/{rel}: no such file ({where} device.files)")
        found[rel] = sha256_file(path)
    return found


def device_data(repo_root: str, device: str) -> dict:
    """The device's data (image/devicedata.py load: chips/<chip>/chip.json device_defaults merged with
    devices/<device>/device.json, both checked against schema/), refused as a BuildError."""
    try:
        return devicedata.load(repo_root, device)
    except devicedata.DeviceDataError as exc:
        raise BuildError(str(exc))


def device_folder(device_dir: str, pins: dict) -> tuple:
    """(the repository, the device's name) of a device folder the pins name (device.path, devices/<name>): the folder
    must be that device's (its data, hooks, overlay and trees are read from it)."""
    rel_dir = pins["device"]["path"]
    head, _, name = rel_dir.partition("/")
    if head != "devices" or not devicedata.DEVICE_NAME.fullmatch(name):
        raise BuildError(f"pins device.path {rel_dir!r} is not a folder devices/<name>")
    folder = os.path.normpath(device_dir)
    if os.path.basename(folder) != name or os.path.basename(os.path.dirname(folder)) != head:
        raise BuildError(f"device folder {device_dir}: not {rel_dir}, the device its pins name")
    root = os.path.dirname(os.path.dirname(folder))
    return root, name


def check_device_facts(values: dict, where: str) -> None:
    """The facts (devicedata facts) as the facts file holds them: the fixed list, each value its key's pattern, and
    the values a capability needs (FACT_NEEDS). The image builder and tools/device_facts.py (the menu's built-in
    facts) check the same way."""
    if list(values) != list(DEVICE_FACT_KEYS):
        raise BuildError(f"{where}: the facts are not the fixed list (image/devicedata.py FACT_SOURCES)")
    for key, pattern in DEVICE_FACT_KEYS.items():
        value = values[key]
        if not isinstance(value, str) or FACT_FORBIDDEN.search(value) or not re.fullmatch(pattern, value):
            raise BuildError(f"{where}: {key}: value {value!r} does not match {pattern}")
    seen = {}
    for name, key in INPUT_CODE_FACTS:
        if values[key] in seen:
            raise BuildError(f"{where}: input.{seen[values[key]]} and input.{name} are the same code")
        if values[key]:
            seen[values[key]] = name
    for (key, value), needed in FACT_NEEDS.items():
        empty = [n for n in needed if values[key] == value and not values[n]]
        if empty:
            raise BuildError(f"{where}: {key} {value} needs {', '.join(empty)}")


def load_device_facts(device_dir: str, pins: dict) -> dict:
    """devices/<name>/device.json with its chip's defaults (device_data) and the optional hooks.sh, both named in the
    manifest's device files. Returns {"text": the facts file, "facts": {key: value}, "source", "sha256",
    "hooks": None or {"text", "functions", "source", "sha256"}, "family": one of FAMILIES, "pins": the device's pins
    file (device_pins_file), "data": the device's data (device_data)}."""
    rel_dir = pins["device"]["path"]
    named = pins["device"]["files"]
    if DEVICE_FACTS_NAME not in named:
        raise BuildError(f"{rel_dir}/{DEVICE_FACTS_NAME} is not named in the manifest's device files")
    where = f"{rel_dir}/{DEVICE_FACTS_NAME}"
    repo_root, name = device_folder(device_dir, pins)
    data = device_data(repo_root, name)
    record = data["record"]
    if data["family"] not in FAMILIES:
        raise BuildError(f"{data['chip_where']}: family {data['family']!r} is not a known family: {', '.join(FAMILIES)}")
    pins_file = device_pins_file(record, where)
    values = data["facts"]
    check_device_facts(values, where)
    lines = [f"# Written by tools/build_image.py from {where}. common.sh device_facts sources it",
             "# after the first frame; values only, each checked against its key's pattern."]
    lines += [f"{key}='{value}'" for key, value in values.items()]
    text = "\n".join(lines) + "\n"
    out = {"text": text, "facts": values, "source": where, "sha256": data["sha256"], "hooks": None,
           "family": data["family"], "pins": pins_file, "data": data}
    hooks_path = os.path.join(device_dir, DEVICE_HOOKS_NAME)
    if os.path.lexists(hooks_path):
        hwhere = f"{rel_dir}/{DEVICE_HOOKS_NAME}"
        if DEVICE_HOOKS_NAME not in named:
            raise BuildError(f"{hwhere} is not named in the manifest's device files")
        if os.path.islink(hooks_path) or not os.path.isfile(hooks_path):
            raise BuildError(f"{hwhere} is not a file")
        with open(hooks_path, "rb") as fh:
            hraw = fh.read()
        try:
            htext = hraw.decode("utf-8")
        except UnicodeDecodeError:
            raise BuildError(f"{hwhere}: not UTF-8 text")
        out["hooks"] = {"text": htext, "functions": check_device_hooks(htext, hwhere), "source": hwhere,
                        "sha256": sha256_bytes(hraw)}
    elif DEVICE_HOOKS_NAME in named:
        raise BuildError(f"{rel_dir}/{DEVICE_HOOKS_NAME} is named in the manifest but missing")
    return out


def stage_device_facts(stage: str, facts: dict) -> dict:
    """Writes the facts file (0644) and, when the device has hooks, the hooks file (0644) on the root.
    Refused: either already on the root, from system/ or any overlay: only the builder writes them.
    Returns the report."""
    for rel in (DEVICE_FACTS_CONF, DEVICE_HOOKS_PATH):
        if os.path.lexists(os.path.join(stage, rel)):
            raise BuildError(f"/{rel} is already on the root: only the builder writes it")
    written = [(DEVICE_FACTS_CONF, facts["text"])]
    if facts["hooks"]:
        written.append((DEVICE_HOOKS_PATH, facts["hooks"]["text"]))
    for rel, text in written:
        target = os.path.join(stage, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "w") as fh:
            fh.write(text)
        os.chmod(target, 0o644)
    return {"file": "/" + DEVICE_FACTS_CONF, "sha256": sha256_bytes(facts["text"].encode()),
            "source": facts["source"], "source_sha256": facts["sha256"], "keys": len(facts["facts"]),
            "hooks": facts["hooks"] and {"file": "/" + DEVICE_HOOKS_PATH, "source": facts["hooks"]["source"],
                                         "sha256": facts["hooks"]["sha256"],
                                         "functions": facts["hooks"]["functions"]},
            "status": "Built, not booted: the values are what this device's scripts did before they moved to the "
                      "device data."}


# ------------------------------------------------------------ root staging ---

def overlay_files(overlay: str) -> list:
    """Returns (relative path, mode) for every file in system/ or a frontend's overlay,
    in a fixed order."""
    found = []
    for base, dirs, files in os.walk(overlay):
        dirs.sort()
        for name in sorted(files):
            if name in locks.HOST_FILES:
                continue
            path = os.path.join(base, name)
            found.append((os.path.relpath(path, overlay), os.stat(path).st_mode & 0o777))
    return found


def overlay_mode(rel: str) -> int:
    """Only common.sh and netapps.sh are sourced rather than executed. /etc, /usr/share and .cfg files hold data;
    /etc/shadow (root's password for SSH) is root's alone."""
    if rel == "etc/shadow":
        return 0o600
    return 0o644 if rel.endswith(("common.sh", "netapps.sh", ".cfg")) or rel.startswith(("etc/", "usr/share/")) \
        else 0o755


def copy_overlay(stage: str, overlay: str, skip=()) -> None:
    for rel, _mode in overlay_files(overlay):
        if rel in skip:
            continue
        target = os.path.join(stage, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        shutil.copyfile(os.path.join(overlay, rel), target)
        os.chmod(target, overlay_mode(rel))


# system/'s files that only some images carry: the text menu (menu.sh and its input daemon) on the diagnostic image
# and in a test kit that asks for it; the reboot test (reboottest) in a test kit that asks for it, with the
# text menu (it leaves the frontend for the text menu each cycle); the soak test (soaktest: power-off and power-on
# by itself, each boot to the frontend's first frame) in a test kit that asks for it. Without the text menu, boot.sh
# shows its failure screen where it would have opened the menu.
TEXT_MENU_FILES = ("lib/paperplane/menu.sh", "lib/paperplane/inputd.sh")
REBOOT_TEST_FILES = ("lib/paperplane/reboottest",)
SOAK_TEST_FILES = ("lib/paperplane/soaktest",)
# The slot test (slottest: the boot control record's trial starts and fallbacks, run by boot.sh) in a test kit that
# asks for it ("slot_test": true), on either chip.
SLOT_TEST_FILES = ("lib/paperplane/slottest",)
# The sleep test (sleeptest: timed sleeps with an RTC wake, run by boot.sh) in a test kit that asks for it
# ("sleep_test": true), on either chip.
SLEEP_TEST_FILES = ("lib/paperplane/sleeptest",)
# The Bluetooth audio measurement (btaudiolog, with its hooks: image/btaudio.py) in an H700 test kit that asks for it
# ("bt_audio_test": true).
BT_AUDIO_TEST_FILES = ("lib/paperplane/btaudiolog",)


def root_extras(frontend, kit, facts: dict, where: str) -> dict:
    """{"text_menu", "reboot_test", "soak_test", "slot_test", "sleep_test", "bt_audio_test"}: which of system/'s optional
    parts this image carries. The slot test: a kit's "slot_test": true. The sleep test: a kit's "sleep_test": true, with
    pp_testlog=1 on every entry (it runs only on a test boot). The Bluetooth audio measurement: a kit's "bt_audio_test": true,
    with a frontend and pp_testlog=1 on every entry (it runs only on a test boot). The text
    menu: an image without a frontend (the diagnostic image), or a test kit's "text_menu": true; the reboot test: a
    kit's "reboot_test": true, on a device with the capability reboot_test, with the text menu; the soak test: a kit's
    "soak_test": true, on a device with the capability reboot_test (unattended restarts), with a frontend, a test boot
    and no reboot test. A device whose data offers the text menu from its frontend (capabilities.text_menu: F+Start)
    needs it on the image."""
    spec = kit["spec"] if kit else {}
    text_menu = frontend is None or spec.get("text_menu") is True
    reboot_test = spec.get("reboot_test") is True
    if reboot_test and not text_menu:
        raise BuildError(f"{kit['where']}: reboot_test needs text_menu: the reboot test leaves the frontend for the "
                         "text menu each cycle")
    if reboot_test and facts.get("PP_CAP_REBOOT_TEST") != "1":
        raise BuildError(f"{kit['where']}: reboot_test, but {where} has no capability reboot_test")
    soak_test = spec.get("soak_test") is True
    tested = any("pp_testlog=1" in (e.get("args") or []) for e in spec.get("entries") or [] if isinstance(e, dict))
    if soak_test and (frontend is None or reboot_test or not tested or facts.get("PP_CAP_REBOOT_TEST") != "1"):
        raise BuildError(f"{kit['where']}: soak_test needs a frontend (each cycle waits for its first frame), "
                         "pp_testlog=1 (each cycle waits for its record), no reboot_test, and a device with the "
                         f"capability reboot_test ({where})")
    if facts.get("PP_CAP_TEXT_MENU") == "1" and not text_menu:
        raise BuildError(f"{where}: capabilities.text_menu (F+Start opens the text menu), but this image has no text "
                         "menu: only the diagnostic image and a test kit with text_menu carry it")
    bt_audio_test = spec.get("bt_audio_test") is True
    entries = [e for e in spec.get("entries") or [] if isinstance(e, dict)]
    if bt_audio_test and (frontend is None or not entries or
                          not all("pp_testlog=1" in (e.get("args") or []) for e in entries)):
        raise BuildError(f"{kit['where']}: bt_audio_test needs a frontend and pp_testlog=1 on every entry (the test runs "
                         "only on a test boot)")
    extras = {"text_menu": text_menu, "reboot_test": reboot_test, "soak_test": soak_test,
              "slot_test": spec.get("slot_test") is True}
    # Named only when asked for, so every other image's identity (its build id) stays as it was.
    if bt_audio_test:
        extras["bt_audio_test"] = True
    if spec.get("sleep_test") is True:
        if not entries or not all("pp_testlog=1" in (e.get("args") or []) for e in entries):
            raise BuildError(f"{kit['where']}: sleep_test needs pp_testlog=1 on every entry (the test runs only on a "
                             "test boot)")
        extras["sleep_test"] = True
    return extras


# The soak test's two calls, which only an image with the soak test carries (add_soak_hooks): boot.sh's services timer
# starts it after the reboot test's early step, and shutdown.sh sets its power-on alarm last before the power-off.
# Each is inserted next to an anchor line that must be in the script exactly once ("after" or "before" it).
SOAK_TEST_HOOKS = (
    ("lib/paperplane/boot.sh", "after", "    reboot_test_early\n",
     "    # The soak test (soaktest) waits for the first frame itself.\n"
     "    \"$LIB/soaktest\" boot &\n"),
    ("lib/paperplane/shutdown.sh", "before",
     "[ -n \"$POWERCUT_MS\" ] && exec \"$RUN_BB\" sh \"$RUN_DIR/bb/powercut.sh\" ",
     "# The soak test's power-on alarm, set last, so the unit stays off for the time soaktest chose.\n"
     "[ \"$action\" = poweroff ] && [ -e \"$RUN_DIR/soaktest.alarm\" ] && \"$LIB/soaktest\" alarm </dev/null >/dev/null "
     "2>>\"$RUN_DIR/soaktest.err\"\n"),
)


# The slot test's call, which only an image with the slot test carries (add_slot_test_hooks): boot.sh's services timer
# starts it after the reboot test's early step (beside the soak test's, when both are there).
SLOT_TEST_HOOKS = (
    ("lib/paperplane/boot.sh", "after", "    reboot_test_early\n", "    \"$LIB/slottest\" boot &\n"),
)


# The sleep test's call, which only an image with the sleep test carries (add_sleep_test_hooks): boot.sh's services
# timer starts it after the reboot test's early step.
SLEEP_TEST_HOOKS = (
    ("lib/paperplane/boot.sh", "after", "    reboot_test_early\n", "    \"$LIB/sleeptest\" boot &\n"),
)


def add_soak_hooks(stage: str) -> list:
    """Inserts SOAK_TEST_HOOKS into the staged root's scripts (an image whose root_extras has the soak test). Returns
    the scripts changed, for the manifest."""
    return add_hooks(stage, SOAK_TEST_HOOKS, "the soak test")


def add_slot_test_hooks(stage: str) -> list:
    """Inserts SLOT_TEST_HOOKS into the staged root's scripts (an image whose root_extras has the slot test), whose
    slottest must be on the root. Returns the scripts changed, for the manifest."""
    for rel in SLOT_TEST_FILES:
        if not os.path.isfile(os.path.join(stage, *rel.split("/"))):
            raise BuildError(f"the slot test needs /{rel} on the root (system/)")
    return add_hooks(stage, SLOT_TEST_HOOKS, "the slot test")


def add_sleep_test_hooks(stage: str) -> list:
    """Inserts SLEEP_TEST_HOOKS into the staged root's scripts (an image whose root_extras has the sleep test), whose
    sleeptest must be on the root. Returns the scripts changed, for the manifest."""
    for rel in SLEEP_TEST_FILES:
        if not os.path.isfile(os.path.join(stage, *rel.split("/"))):
            raise BuildError(f"the sleep test needs /{rel} on the root (system/)")
    return add_hooks(stage, SLEEP_TEST_HOOKS, "the sleep test")


def add_hooks(stage: str, hooks: tuple, what: str) -> list:
    """Inserts hooks ((script, "after" or "before", anchor line, lines)) into the staged root's scripts: each anchor
    must start exactly one line. Returns the scripts changed."""
    changed = []
    for rel, where, anchor, lines in hooks:
        path = os.path.join(stage, *rel.split("/"))
        with open(path) as fh:
            text = fh.read()
        starts = [i for i in range(len(text)) if text.startswith(anchor, i) and (i == 0 or text[i - 1] == "\n")]
        if len(starts) != 1:
            raise BuildError(f"/{rel}: {what}'s anchor {anchor.strip()!r} starts {len(starts)} lines, not one")
        at = starts[0] if where == "before" else text.index("\n", starts[0]) + 1
        with open(path, "w") as fh:
            fh.write(text[:at] + lines + text[at:])
        changed.append("/" + rel)
    return changed


def root_skip(extras: dict) -> tuple:
    """system/'s files this image leaves out (root_extras)."""
    return ((() if extras["text_menu"] else TEXT_MENU_FILES) + (() if extras["reboot_test"] else REBOOT_TEST_FILES)
            + (() if extras.get("soak_test") else SOAK_TEST_FILES)
            + (() if extras.get("slot_test") else SLOT_TEST_FILES)
            + (() if extras.get("sleep_test") else SLEEP_TEST_FILES)
            + (() if extras.get("bt_audio_test") else BT_AUDIO_TEST_FILES))


def stage_rootfs(stage: str, overlay: str, busybox: bytes, build_id: str, skip=()) -> None:
    if os.path.exists(stage):
        shutil.rmtree(stage)
    os.makedirs(stage)
    for rel in ROOT_DIRS:
        os.makedirs(os.path.join(stage, rel), exist_ok=True)

    target = os.path.join(stage, "bin", "busybox")
    with open(target, "wb") as fh:
        fh.write(busybox)
    os.chmod(target, 0o755)
    for applet in REQUIRED_APPLETS:
        if applet not in APPLETS_WITHOUT_SYMLINK:
            os.symlink("busybox", os.path.join(stage, "bin", applet))

    copy_overlay(stage, overlay, skip)
    with open(os.path.join(stage, "etc", "paperplane-build-id"), "w") as fh:
        fh.write(build_id + "\n")
    os.chmod(os.path.join(stage, "etc", "paperplane-build-id"), 0o644)


# The system's boot files: the kernel, its trees and the extlinux files in the root's /boot, which the loader reads
# from the system partition the card's boot control record names (packages/ppbootctl). The kernel's command line
# takes the partition and the start's words from the loader: SYSTEM_ROOT_WORDS in place of ROOT_WORD.
SYSTEM_BOOT_DIR = "boot"
ROOT_WORD = "root=/dev/mmcblk0p2"
SYSTEM_ROOT_WORDS = ("root=/dev/mmcblk0p${pp_slot}", "${pp_bc}")


def system_root_words(words: list) -> list:
    """words with ROOT_WORD (exactly once) replaced by SYSTEM_ROOT_WORDS: the root partition (2 or 4) and the start's
    boot control words (empty on a normal start, pp_bc=trial or pp_bc=fallback), both set by the loader."""
    if words.count(ROOT_WORD) != 1 or any(w in SYSTEM_ROOT_WORDS for w in words):
        raise BuildError(f"the command line must have {ROOT_WORD} once, and none of {' '.join(SYSTEM_ROOT_WORDS)}")
    at = words.index(ROOT_WORD)
    return words[:at] + list(SYSTEM_ROOT_WORDS) + words[at + 1:]


def stage_system_boot(stage: str, files: dict) -> dict:
    """The system's boot files on the staged root: files {path below /boot: bytes, or ("file", source path)}, written
    under SYSTEM_BOOT_DIR in the given order (0644, folders 0755). Only the builder writes /boot. Returns
    {"/boot/<path>": {"sha256", "bytes"}}."""
    top = os.path.join(stage, SYSTEM_BOOT_DIR)
    if os.path.lexists(top):
        raise BuildError(f"/{SYSTEM_BOOT_DIR} is already on the root: only the builder writes it")
    report = {}
    for rel, data in files.items():
        parts = rel.split("/")
        if rel.startswith("/") or any(p in ("", ".", "..") for p in parts):
            raise BuildError(f"/{SYSTEM_BOOT_DIR}/{rel}: not a plain path")
        target = os.path.join(top, *parts)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        if isinstance(data, tuple):
            shutil.copyfile(data[1], target)
            with open(target, "rb") as fh:
                data = fh.read()
        else:
            with open(target, "wb") as fh:
                fh.write(data)
        os.chmod(target, 0o644)
        report[f"/{SYSTEM_BOOT_DIR}/{rel}"] = {"sha256": sha256_bytes(data), "bytes": len(data)}
    return report


def finish_stage(stage: str) -> None:
    """Fixed modes on directories and fixed timestamps on everything. Runs last."""
    for base, dirs, files in os.walk(stage, topdown=False):
        for name in dirs + files:
            path = os.path.join(base, name)
            if not os.path.islink(path) and os.path.isdir(path):
                os.chmod(path, 0o755)
            os.utime(path, (FIXED_EPOCH, FIXED_EPOCH), follow_symlinks=False)
    os.chmod(os.path.join(stage, "tmp"), 0o1777)
    os.utime(os.path.join(stage, "tmp"), (FIXED_EPOCH, FIXED_EPOCH))
    os.utime(stage, (FIXED_EPOCH, FIXED_EPOCH))


# ------------------------------------------------------------------ GAMES ---

def games_layout_text(layout: Layout = LAYOUT) -> str:
    """/etc/paperplane-games: the layout gamessetup.sh checks the card against before it adds p3."""
    return ("# Written by tools/build_image.py: the card as this image makes it, in 512-byte\n"
            "# sectors (P4: SYSTEM-B, MBR entry 4). gamessetup.sh adds GAMES at P3_START on the first boot.\n"
            f"P1_START={layout.p1_start}\nP1_SECTORS={layout.p1_sectors}\nP2_START={layout.p2_start}\n"
            f"P2_SECTORS={layout.p2_sectors}\nP4_START={layout.p4_start}\nP4_SECTORS={layout.p4_sectors}\n"
            f"P3_START={layout.p3_start}\n")


def check_game_dirs(dirs) -> list:
    """frontend.json game_partition_dirs: relative folder names a FAT32 volume can hold, each
    once (FAT compares names without case), parents before their children."""
    if not isinstance(dirs, (list, tuple)):
        raise BuildError("frontend.json: game_partition_dirs must be a list")
    seen = set()
    for name in dirs:
        parts = name.split("/") if isinstance(name, str) else [""]
        if any(not GAME_DIR_PART.fullmatch(part) or part in (".", "..") or part[-1] in ". "
               for part in parts):
            raise BuildError(f"frontend.json: game_partition_dirs: bad folder {name!r}")
        if name.lower() in seen:
            raise BuildError(f"frontend.json: game_partition_dirs: {name!r} twice")
        if len(parts) > 1 and "/".join(parts[:-1]).lower() not in seen:
            raise BuildError(f"frontend.json: game_partition_dirs: {name!r} before its parent")
        seen.add(name.lower())
    return list(dirs)


def stage_games_setup(stage: str, pins: dict, repo_root: str, readme: bytes, dirs: list,
                      layout: Layout = LAYOUT) -> dict:
    """What the first boot needs to make GAMES: ppgrow, the layout file, and the skeleton that
    GAMES had in the image before (README.txt and the frontend's folders) with the empty GAMES_UPDATE_DIR, unless the
    frontend lists it (FAT compares names without case). And what every start needs to repair a FAT left dirty:
    fsck.fat."""
    tools = {GAMES_TOOL: pins["games_setup"]["binaries"]["ppgrow"],
             FAT_REPAIR_TOOL: pins["fat_repair"]["binaries"]["fsck_fat"]}
    blobs = {}
    for rel, tool in tools.items():
        data = read_pinned(repo_root, tool, "games setup")
        info = elf_deps.parse_elf(data)
        if info["machine"] != "AArch64" or info.get("interp") or info.get("needed"):
            raise BuildError(f"{pin_label(tool)}: must be a static AArch64 program")
        blobs[rel] = data
    for rel in (GAMES_TOOL, FAT_REPAIR_TOOL, GAMES_LAYOUT_FILE, GAMES_SKEL_DIR):
        if os.path.lexists(os.path.join(stage, rel)):
            raise BuildError(f"{rel} is already on the root: only the builder writes it")
    for rel, data in blobs.items():
        target = os.path.join(stage, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "wb") as fh:
            fh.write(data)
        os.chmod(target, 0o755)
    layout = games_layout_text(layout)
    target = os.path.join(stage, GAMES_LAYOUT_FILE)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "w") as fh:
        fh.write(layout)
    os.chmod(target, 0o644)
    skel = os.path.join(stage, GAMES_SKEL_DIR)
    os.makedirs(skel)
    with open(os.path.join(skel, "README.txt"), "wb") as fh:
        fh.write(readme)
    os.chmod(os.path.join(skel, "README.txt"), 0o644)
    dirs = list(dirs)
    if GAMES_UPDATE_DIR.lower() not in (name.lower() for name in dirs):
        dirs.append(GAMES_UPDATE_DIR)
    for name in dirs:
        os.makedirs(os.path.join(skel, *name.split("/")))
    return {
        "made_on": "the first boot (system/lib/paperplane/gamessetup.sh)",
        "tool": "/" + GAMES_TOOL, "tool_sha256": tools[GAMES_TOOL]["sha256"],
        "fat_repair_tool": "/" + FAT_REPAIR_TOOL, "fat_repair_tool_sha256": tools[FAT_REPAIR_TOOL]["sha256"],
        "layout_file": "/" + GAMES_LAYOUT_FILE, "layout_sha256": sha256_bytes(layout.encode()),
        "skeleton": "/" + GAMES_SKEL_DIR, "readme_sha256": sha256_bytes(readme), "dirs": list(dirs),
    }


# ------------------------------------------------------------ boot control ---

BOOT_CONTROL_TOOL = "usr/sbin/ppbootctl"
UPDATE_TOOL = "usr/sbin/ppupdate"


def stage_static_tool(stage: str, rel: str, pin: dict, repo_root: str, what: str) -> bytes:
    """A pinned static AArch64 program from the build cache at rel on the root, mode 0755. Refused if anything is
    there already. Returns its bytes."""
    data = read_pinned(repo_root, pin, what)
    info = elf_deps.parse_elf(data)
    if info["machine"] != "AArch64" or info.get("interp") or info.get("needed"):
        raise BuildError(f"{pin_label(pin)}: must be a static AArch64 program")
    target = os.path.join(stage, rel)
    if os.path.lexists(target):
        raise BuildError(f"{rel} is already on the root: only the builder writes it")
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "wb") as fh:
        fh.write(data)
    os.chmod(target, 0o755)
    return data


def stage_boot_control(stage: str, pins: dict, repo_root: str) -> dict:
    """ppbootctl on the root (BOOT_CONTROL_TOOL): the boot control record's tool, as the chip's
    boot_control.binaries.ppbootctl pins it. boot.sh runs it after the menu's first frame on a start whose command
    line has pp_bc= (a trial or a fallback)."""
    pin = pins["boot_control"]["binaries"]["ppbootctl"]
    data = stage_static_tool(stage, BOOT_CONTROL_TOOL, pin, repo_root, "boot control")
    return {"tool": "/" + BOOT_CONTROL_TOOL, "sha256": pin["sha256"], "bytes": len(data),
            "used_by": "boot.sh after the menu's first frame, only on a start with pp_bc= (packages/ppbootctl)"}


def stage_update_tool(stage: str, pins: dict, repo_root: str) -> dict:
    """ppupdate on the root (UPDATE_TOOL): the update installer, as the chip's update.binaries.ppupdate pins it. The
    menu runs its check and install; boot.sh its done step after a trial start was marked good."""
    pin = pins["update"]["binaries"]["ppupdate"]
    data = stage_static_tool(stage, UPDATE_TOOL, pin, repo_root, "update")
    return {"tool": "/" + UPDATE_TOOL, "sha256": pin["sha256"], "bytes": len(data),
            "games_folder": GAMES_UPDATE_DIR,
            "used_by": "the menu's Update screen (check, install); boot.sh after a trial start was marked good "
                       "(done) (packages/ppupdate)"}


# ------------------------------------------------------------------ Wi-Fi ---

PPWIFI_DEVICE_CONF = "etc/ppwifi/device.conf"
WIFI_TOOLS_DIR = "usr/sbin"
WIFI_TOOLS = ("wpa_supplicant", "wpa_cli")
# The SNTP client pptime runs after a lease: only in images with Wi-Fi, beside the
# Wi-Fi tools. Pinned in the manifest's time_sync.
TIME_TOOLS = ("ppsntp",)
# The file transfer server ppxfer runs while a frontend's screen asks for it: only in
# images with Wi-Fi, beside the Wi-Fi tools. Pinned in the manifest's file_transfer.
XFER_TOOLS = ("ppxferd",)
# The SSH server ppssh runs while the person's switch and Wi-Fi are both on: only in
# images with Wi-Fi, beside the Wi-Fi tools. Dropbear (dropbear, dropbearkey and scp in one program,
# the last two links to it) and OpenSSH's sftp-server. Pinned in the manifest's ssh.
SSH_TOOLS = ("dropbear", "sftp-server")
SSH_LINKS = ("dropbearkey", "scp")
RESOLV_CONF_TARGET = "/run/ppwifi/resolv.conf"
MODULE_NAME = re.compile(r"[a-z0-9_]{1,40}")
MODULE_PATH = re.compile(r"kernel/[a-z0-9_][a-z0-9_./-]{0,200}\.ko")
IFACE_NAME = re.compile(r"[a-z][a-z0-9]{1,14}")
WPA_DRIVERS = re.compile(r"(nl80211|wext)(,(nl80211|wext))?")
# module_parameters reach device.conf, which ppwifi sources and expands unquoted on insmod's
# command line: no space, quote, $, glob or other shell character can pass.
PARAM_NAME = re.compile(r"[a-z_][a-z0-9_]{0,63}")
PARAM_TEXT = re.compile(r"[A-Za-z0-9_.,:-]{1,64}")


def stage_ssh_links(stage: str) -> dict:
    """/usr/sbin/dropbearkey and /usr/sbin/scp, links to the Dropbear program beside them (it picks
    what to be by the name it was started as). Refused if either is already on the root."""
    out = {}
    for name in SSH_LINKS:
        link = os.path.join(stage, WIFI_TOOLS_DIR, name)
        if os.path.lexists(link):
            raise BuildError(f"/{WIFI_TOOLS_DIR}/{name} is already on the root: only the builder writes it")
        os.symlink(SSH_TOOLS[0], link)
        out[f"/{WIFI_TOOLS_DIR}/{name}"] = SSH_TOOLS[0]
    return out


def check_module_parameters(params, module_names: list, where: str) -> None:
    """The shape and characters of the wireless section's module_parameters (see wireless.load_record)."""
    if not isinstance(params, dict):
        raise BuildError(f"{where}: module_parameters must be an object of module -> parameters")
    for module, values in params.items():
        if module not in module_names:
            raise BuildError(f"{where}: module_parameters for {module!r}, which the record does not load")
        if not isinstance(values, dict) or not values:
            raise BuildError(f"{where}: module_parameters[{module!r}] must be a non-empty object")
        for name, value in values.items():
            if not PARAM_NAME.fullmatch(str(name)):
                raise BuildError(f"{where}: bad parameter name {name!r} for {module}")
            if isinstance(value, bool) or not isinstance(value, (int, str)):
                raise BuildError(f"{where}: {module} {name}: the value must be an integer or text")
            if isinstance(value, str) and not PARAM_TEXT.fullmatch(value):
                raise BuildError(f"{where}: {module} {name}: bad value {value!r}")


def module_param_words(record: dict, name: str) -> list:
    """insmod's name=value words for one module, in the record's order."""
    return [f"{k}={v}" for k, v in record.get("module_parameters", {}).get(name, {}).items()]


def module_info(blob: bytes) -> dict:
    """modinfo strings of a .ko, read as data: vermagic, depends, name."""
    info = {}
    for key in (b"vermagic", b"depends", b"name"):
        found = re.search(rb"(?:^|\0)" + key + rb"=([^\0]*)", blob)
        info[key.decode()] = found.group(1).decode() if found else None
    return info


# -------------------------------------------------------------- the frontend ---

def load_frontend(frontend_dir: str) -> tuple:
    """Reads frontend.json from an external directory and checks the slot's contract.

    Returns (spec, directory). A fork's top folder works too, when it has frontend/frontend.json.
    """
    if not os.path.exists(os.path.join(frontend_dir, "frontend.json")) and \
            os.path.exists(os.path.join(frontend_dir, "frontend", "frontend.json")):
        frontend_dir = os.path.join(frontend_dir, "frontend")
    path = os.path.join(frontend_dir, "frontend.json")
    if not os.path.exists(path):
        raise BuildError(f"no frontend.json in {frontend_dir}")
    with open(path) as fh:
        spec = json.load(fh)
    if spec.get("format", 1) != 1:
        raise BuildError(f"frontend.json: format {spec['format']} is not one this builder knows")
    name = spec.get("name", "")
    if not re.fullmatch(r"[a-z0-9_-]+", name) or name in (BASE_NAME, BASE_FRONTEND_WORD):
        raise BuildError(f"frontend.json: bad name {name!r}")
    spec.setdefault("build_prefix", "f1")
    if not re.fullmatch(r"[a-z][a-z0-9]", spec["build_prefix"]):
        raise BuildError("frontend.json: build_prefix must be two characters, such as f1")
    spec.setdefault("overlay", "overlay")
    start = os.path.join(frontend_dir, spec["overlay"], "frontend", name, "start.sh")
    if not os.path.isfile(start):
        raise BuildError(f"{start} is missing: the slot runs /frontend/{name}/start.sh")
    if "logo" in spec and spec["logo"] not in LOGO_CHOICES:
        raise BuildError(f"frontend.json: logo must be \"on\" or \"off\", not {spec['logo']!r}")
    release = spec.get("release")
    if release and not release.get("sha256") and release.get("sha256_path"):
        with open(os.path.join(frontend_dir, release["sha256_path"])) as fh:
            release["sha256"] = fh.read().split()[0]
    return spec, frontend_dir


# ------------------------------------------------------------ BOOT extras ---

def stage_frontend_release(stage: str, spec: dict, frontend_dir: str) -> dict:
    """Copies the listed files from the release zip, read as data, onto the root.

    The binaries keep the zip's modes. Paths named in links_to_game_partition become links
    to p3, because root is read-only. compiled_in_path is for a path built into binaries.
    """
    release = spec["release"]
    if not release.get("sha256"):
        raise BuildError("frontend.json: the release has no sha256")
    zip_path = os.path.join(frontend_dir, release["cache_path"])
    if not os.path.exists(zip_path):
        if not release.get("url"):
            raise BuildError(f"{zip_path} is missing and the release has no url")
        download_verified(release["url"], zip_path, release["sha256"])
    found = sha256_file(zip_path)
    if found != release["sha256"]:
        raise BuildError(f"{release['asset']}: hash {found}, expected {release['sha256']}")
    home = os.path.join(stage, spec["root_path"].lstrip("/"))
    hashes = {}
    with zipfile.ZipFile(zip_path) as archive:
        for rel in spec["files"]:
            info = archive.getinfo(spec.get("zip_prefix", "") + rel)
            target = os.path.join(home, rel)
            os.makedirs(os.path.dirname(target), exist_ok=True)
            data = archive.read(info)
            with open(target, "wb") as fh:
                fh.write(data)
            mode = (info.external_attr >> 16) & 0o777
            os.chmod(target, mode if mode else 0o644)
            hashes[rel] = sha256_bytes(data)
    for name in spec.get("links_to_game_partition", ()):
        target = os.path.join(home, name)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        os.symlink(f"/mnt/games/{name}", target)
    if spec.get("compiled_in_path"):
        alias = os.path.join(stage, spec["compiled_in_path"].lstrip("/"))
        os.makedirs(os.path.dirname(alias), exist_ok=True)
        os.symlink(spec["root_path"], alias)
    return hashes


def modules_list_text(rels) -> str:
    """MODULES_LIST_CONF's text: "/<path>" per line, in load order; empty for none."""
    return "".join("/" + rel + "\n" for rel in rels)


def write_modules_list(stage: str, rels) -> None:
    """Writes MODULES_LIST_CONF (0644) on the staged root, replacing any file there: the builder's
    list is the one boot.sh reads (both builders)."""
    target = os.path.join(stage, *MODULES_LIST_CONF.split("/"))
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "w") as fh:
        fh.write(modules_list_text(rels))
    os.chmod(target, 0o644)


# ------------------------------------------------- name lookup, TLS roots ---

# /etc/nsswitch.conf and /etc/hosts, when a program on the root looks names up (stage_name_lookup; both chips): every
# database glibc knows, each to files, so none falls back to glibc's built-in "nis [NOTFOUND=return] files".
NSSWITCH_TEXT = ("passwd:     files\ngroup:      files\nshadow:     files\ngshadow:    files\n"
                 "hosts:      files dns\nnetworks:   files\nprotocols:  files\nservices:   files\n"
                 "ethers:     files\nrpc:        files\nnetgroup:   files\naliases:    files\n")
HOSTS_TEXT = "127.0.0.1\tlocalhost\n::1\t\tlocalhost ip6-localhost ip6-loopback\n"
# From glibc 2.34 the files and dns lookups are inside libc.so.6 (nss/nss_module.c, the built-in modules): nothing is
# loaded by name for a lookup, so no NSS module is on the root (the library set's glibc is 2.41).
BUILTIN_NSS_GLIBC = (2, 34)


def elf_version_definitions(blob: bytes) -> list:
    """The version names an ELF defines (its SHT_GNU_verdef section), read as data. [] if none."""
    if blob[:4] != b"\x7fELF" or blob[4] != 2 or blob[5] != 1:
        return []
    try:
        shoff, = struct.unpack_from("<Q", blob, 0x28)
        shentsize, shnum = struct.unpack_from("<HH", blob, 0x3A)
        sections = [struct.unpack_from("<IIQQQQIIQQ", blob, shoff + i * shentsize) for i in range(shnum)]
        names = []
        for sh in sections:
            if sh[1] != 0x6FFFFFFD:  # SHT_GNU_verdef
                continue
            strtab = sections[sh[6]]
            str_off = strtab[4]
            at, count = sh[4], sh[7]
            for _ in range(count):
                _ver, _flags, _ndx, cnt, _hash, aux, nxt = struct.unpack_from("<HHHHIII", blob, at)
                if cnt:
                    name_off, = struct.unpack_from("<I", blob, at + aux)
                    end = blob.index(b"\0", str_off + name_off)
                    names.append(blob[str_off + name_off:end].decode("ascii", "replace"))
                if not nxt:
                    break
                at += nxt
        return names
    except (struct.error, ValueError, IndexError):
        return []


def glibc_of_libc(name: str, blob: bytes):
    """(major, minor) of a libc.so.6: its file name libc-X.Y.so (glibc before 2.34), else the newest
    GLIBC_X.Y it defines. None when neither shows one."""
    found = re.fullmatch(r"libc-(\d+)\.(\d+)\.so", os.path.basename(name or ""))
    if found:
        return tuple(map(int, found.groups()))
    versions = [tuple(map(int, m.groups())) for v in elf_version_definitions(blob)
                for m in (re.fullmatch(r"GLIBC_(\d+)\.(\d+)", v),) if m]
    return max(versions) if versions else None


def root_glibc(root):
    """The same for a root (StageRoot or Ext4Root)."""
    for directory in LIBRARY_DIRS:
        final = resolve_in_root(root, f"/{directory}/libc.so.6")
        if final is not None:
            return glibc_of_libc(final, root.read(final))
    return None


def stage_name_lookup(stage: str, users: dict) -> dict:
    """/etc/nsswitch.conf and /etc/hosts, when something on the root looks names up."""
    if not (users["hosts"] or users["users"]):
        return None
    report = {}
    for rel, text in ((NSSWITCH_CONF, NSSWITCH_TEXT), (HOSTS_FILE, HOSTS_TEXT)):
        target = os.path.join(stage, rel)
        if os.path.lexists(target):
            raise BuildError(f"{rel} is already on the root: only the builder writes it")
        with open(target, "w") as fh:
            fh.write(text)
        os.chmod(target, 0o644)
        report[rel] = sha256_bytes(text.encode())
    return report


def name_lookup_users(blobs: dict) -> dict:
    """{"hosts": {name: [functions]}, "users": {...}, "unknown": [names]} for the dynamic ELF
    files among blobs ({name: bytes}). "unknown": dynamic files whose imports can't be read."""
    out = {"hosts": {}, "users": {}, "unknown": []}
    for name, blob in sorted(blobs.items()):
        if blob[:4] != b"\x7fELF":
            continue
        try:
            info = elf_deps.parse_elf(blob)
            if not info.get("dynamic"):
                continue
            imports = elf_deps.dynamic_imports(blob)
        except elf_deps.NotElf:
            continue
        if imports is None:
            out["unknown"].append(name)
            continue
        for key, functions in (("hosts", NSS_HOST_FUNCTIONS), ("users", NSS_USER_FUNCTIONS)):
            found = sorted(imports.intersection(functions))
            if found:
                out[key][name] = found
    return out


def nss_modules_for(users: dict) -> tuple:
    """The NSS modules (and libresolv) the users need, in a fixed order."""
    names = (NSS_HOST_MODULES if users["hosts"] else ()) + (NSS_USER_MODULES if users["users"] else ())
    return tuple(dict.fromkeys(names))


def stage_ca_bundle(stage: str, pins: dict, repo_root: str) -> dict:
    """The TLS roots at /etc/ssl/certs/ca-certificates.crt: the pinned download (curl's CA bundle), from the download
    cache."""
    spec = pins["tls"]["ca_bundle"]
    data = read_pinned(repo_root, {k: v for k, v in spec.items() if k != "path"}, "TLS roots")
    try:
        count = parse_ca_bundle(data)
    except ValueError as exc:
        raise BuildError(f"{spec['url']}: {exc}") from None
    if count != spec["certificates"]:
        raise BuildError(f"{spec['url']}: {count} certificates, the pin says {spec['certificates']}")
    target = os.path.join(stage, CA_BUNDLE)
    if os.path.lexists(target):
        raise BuildError(f"{CA_BUNDLE} is already on the root: only the builder writes it")
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "wb") as fh:
        fh.write(data)
    os.chmod(target, 0o644)
    return {"file": "/" + CA_BUNDLE, "sha256": spec["sha256"], "certificates": count,
            "mozilla_as_of": spec["mozilla_as_of"], "source": spec["url"]}


def _der_length(der: bytes, at: int) -> tuple:
    """(length, offset of the content) of the DER item at `at`."""
    first = der[at + 1]
    if first < 0x80:
        return first, at + 2
    count = first & 0x7F
    if not 1 <= count <= 4 or at + 2 + count > len(der):
        raise ValueError("bad DER length")
    return int.from_bytes(der[at + 2:at + 2 + count], "big"), at + 2 + count


def parse_ca_bundle(data: bytes) -> int:
    """Counts the certificates in a PEM bundle; ValueError unless every one is whole.

    Each BEGIN line has its END line, the base64 between them decodes, and each decodes to one
    DER SEQUENCE (the certificate) holding a SEQUENCE (tbsCertificate). The markers are also
    counted anywhere in the bytes, the way BearSSL's strstr() finds them, and must agree."""
    import base64
    import binascii
    count, body = 0, None
    for number, raw in enumerate(data.split(b"\n"), 1):
        line = raw.rstrip(b"\r").strip()
        if line == PEM_BEGIN:
            if body is not None:
                raise ValueError(f"line {number}: BEGIN inside a certificate")
            body = []
        elif line == PEM_END:
            if body is None:
                raise ValueError(f"line {number}: END with no BEGIN")
            try:
                der = base64.b64decode(b"".join(body), validate=True)
            except binascii.Error as exc:
                raise ValueError(f"line {number}: bad base64: {exc}") from None
            if len(der) < 4 or der[0] != 0x30:
                raise ValueError(f"line {number}: not a DER SEQUENCE")
            length, start = _der_length(der, 0)
            if start + length != len(der) or der[start] != 0x30:
                raise ValueError(f"line {number}: not one whole certificate")
            count += 1
            body = None
        elif body is not None:
            body.append(line)
    if body is not None:
        raise ValueError("the last certificate has no END line")
    if data.count(PEM_BEGIN) != count or data.count(PEM_END) != count:
        raise ValueError("BEGIN or END markers outside whole lines")
    return count


class StageRoot:
    """A root filesystem by absolute path ("/etc/hosts"): the builder's staging folder."""

    def __init__(self, stage: str) -> None:
        self.stage = stage

    def _host(self, path: str) -> str:
        return os.path.join(self.stage, path.lstrip("/"))

    def kind(self, path: str):
        try:
            mode = os.lstat(self._host(path)).st_mode
        except FileNotFoundError:
            return None
        return "link" if stat.S_ISLNK(mode) else "dir" if stat.S_ISDIR(mode) else \
            "file" if stat.S_ISREG(mode) else "other"

    def readlink(self, path: str) -> str:
        return os.readlink(self._host(path))

    def read(self, path: str) -> bytes:
        with open(self._host(path), "rb") as fh:
            return fh.read()

    def files(self) -> list:
        out = []
        for base, dirs, names in os.walk(self.stage):
            dirs.sort()
            for name in sorted(names):
                full = os.path.join(base, name)
                if stat.S_ISREG(os.lstat(full).st_mode):
                    out.append("/" + os.path.relpath(full, self.stage))
        return out


class Ext4Root(StageRoot):
    """The same view of a built image's root (an Ext4 object)."""

    def __init__(self, fs) -> None:
        self.fs = fs
        self.tree = fs.walk()

    def kind(self, path: str):
        if path not in self.tree:
            return None
        mode = self.fs.inode(self.tree[path])["mode"]
        return "link" if stat.S_ISLNK(mode) else "dir" if stat.S_ISDIR(mode) else \
            "file" if stat.S_ISREG(mode) else "other"

    def readlink(self, path: str) -> str:
        return self.fs.read(self.tree[path]).decode()

    def read(self, path: str) -> bytes:
        return self.fs.read(self.tree[path])

    def files(self) -> list:
        return [p for p in self.tree if self.kind(p) == "file"]


def resolve_in_root(root, path: str):
    """Follows links inside the root, as the loader would. The final path of a regular file,
    or None."""
    for _ in range(32):
        parts = [p for p in path.split("/") if p]
        current = ""
        for index, part in enumerate(parts):
            current += "/" + part
            kind = root.kind(current)
            if kind is None:
                return None
            if kind == "link":
                target = root.readlink(current)
                base = target if target.startswith("/") else os.path.join(os.path.dirname(current), target)
                path = os.path.normpath("/".join([base] + parts[index + 1:]))
                break
        else:
            return path if root.kind(path) == "file" else None
    return None


def nsswitch_services(text: str) -> dict:
    """{database: [services]} from nsswitch.conf text, actions like [NOTFOUND=return] left out."""
    out = {}
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if ":" not in line:
            continue
        database, _, rest = line.partition(":")
        out[database.strip()] = [w for w in re.sub(r"\[[^]]*\]", " ", rest).split()]
    return out


def check_network_root(root) -> tuple:
    """(report, problems) for name lookup and the TLS roots on a root (StageRoot or Ext4Root).

    Any dynamic ELF that imports a host lookup needs libnss_files, libnss_dns and libresolv
    from libc's own glibc build, /etc/nsswitch.conf with "hosts: files dns" and /etc/hosts with
    localhost; a user or group lookup needs libnss_files and passwd and group lines that name
    files. A file naming the CA bundle's path, on a root with /etc/resolv.conf (a network),
    needs the bundle; a bundle that is there must parse with a sane number of certificates."""
    problems = []
    blobs, ca_users = {}, []
    for path in root.files():
        blob = root.read(path)
        if blob[:4] != b"\x7fELF":
            continue
        blobs[path] = blob
        if b"/" + CA_BUNDLE.encode() in blob:
            ca_users.append(path)
    users = name_lookup_users(blobs)
    report = {"name_lookup_users": {k: users[k] for k in ("hosts", "users")}, "ca_bundle_users": ca_users}
    for name in users["unknown"]:
        problems.append(f"{name}: dynamic, but its imports can't be read (no DT_HASH or DT_GNU_HASH)")

    libc = None
    for directory in LIBRARY_DIRS:
        libc = libc or resolve_in_root(root, f"/{directory}/libc.so.6")
    version = re.fullmatch(r"libc-(\d+\.\d+)\.so", os.path.basename(libc or "")) if libc else None
    glibc = root_glibc(root)
    modules = {}
    # From glibc 2.34 (BUILTIN_NSS_GLIBC) the files and dns lookups are inside libc.so.6: no module is loaded by
    # name, so none is needed; the files below still are.
    for soname in () if glibc is not None and glibc >= BUILTIN_NSS_GLIBC else nss_modules_for(users):
        final = None
        for directory in LIBRARY_DIRS:
            final = final or resolve_in_root(root, f"/{directory}/{soname}")
        modules[soname] = final
        stem = soname.split(".so", 1)[0]
        if final is None:
            problems.append(f"{soname} is not on the root: glibc loads it by name to look names up")
        elif version is None:
            problems.append(f"{soname}: libc.so.6 is not a libc-X.Y.so, so the glibc build can't be matched")
        elif os.path.basename(final) != f"{stem}-{version.group(1)}.so":
            problems.append(f"{soname} is {final}, not from libc's glibc {version.group(1)}")
        elif elf_deps.parse_elf(root.read(final)).get("machine") != "AArch64":
            problems.append(f"{soname} is not AArch64")
    report["nss_modules"] = modules
    if glibc is not None and glibc >= BUILTIN_NSS_GLIBC:
        report["nss_modules"] = {"built_in": f"glibc {glibc[0]}.{glibc[1]}: files and dns are inside libc.so.6; no "
                                             "module is loaded by name"}

    services = None
    if users["hosts"] or users["users"]:
        conf = resolve_in_root(root, "/" + NSSWITCH_CONF)
        if conf is None:
            problems.append("/etc/nsswitch.conf is missing")
        else:
            services = nsswitch_services(root.read(conf).decode("utf-8", "replace"))
            report["nsswitch"] = services
    if users["hosts"]:
        if services is not None and not {"files", "dns"} <= set(services.get("hosts", [])):
            problems.append(f"/etc/nsswitch.conf hosts: {services.get('hosts')}, needs files and dns")
        hosts = resolve_in_root(root, "/" + HOSTS_FILE)
        if hosts is None:
            problems.append("/etc/hosts is missing")
        elif not re.search(r"(?m)^\s*127\.0\.0\.1\s+(\S+\s+)*localhost(\s|$)",
                           root.read(hosts).decode("utf-8", "replace")):
            problems.append("/etc/hosts has no 127.0.0.1 localhost line")
    if users["users"]:
        for database in ("passwd", "group"):
            if services is not None and "files" not in services.get(database, ["files"]):
                problems.append(f"/etc/nsswitch.conf {database}: {services[database]}, needs files")
            if resolve_in_root(root, f"/etc/{database}") is None:
                problems.append(f"/etc/{database} is missing")

    bundle = resolve_in_root(root, "/" + CA_BUNDLE)
    if bundle is None:
        if ca_users and root.kind("/etc/resolv.conf") is not None:
            problems.append(f"/{CA_BUNDLE} is missing; {', '.join(ca_users)} read it for TLS")
    else:
        data = root.read(bundle)
        try:
            count = parse_ca_bundle(data)
        except ValueError as exc:
            problems.append(f"/{CA_BUNDLE}: {exc}")
        else:
            report["ca_bundle"] = {"sha256": sha256_bytes(data), "certificates": count}
            low, high = CA_BUNDLE_COUNT
            if not low <= count <= high:
                problems.append(f"/{CA_BUNDLE}: {count} certificates, expected {low} to {high}")
    return report, problems


# The root's inodes (mke2fs -N, -I): 16384 of 256 bytes on every device, for the Ports libraries' many files.
ROOT_INODES = 16384
ROOT_INODE_SIZE = 256


def build_ext4(path: str, stage: str, config_file: str, mke2fs: str, *, sectors: int, inodes: int = ROOT_INODES,
               inode_size: int = ROOT_INODE_SIZE, label: str = ROOT_LABEL) -> dict:
    """The root's ext4 file system of sectors 512-byte sectors from the staged root: PaperPlane's mke2fs settings,
    features, UUID, hash seed and fixed time, with inodes inodes of inode_size bytes, then the inodes normalized
    (normalize_ext4_inodes). One writer for every family (frozen-rule audit #2)."""
    with open(path, "wb") as fh:
        fh.truncate(sectors * SECTOR)
    env = dict(os.environ, E2FSPROGS_FAKE_TIME=str(FIXED_EPOCH), MKE2FS_CONFIG=config_file)
    subprocess.run(
        [mke2fs, "-q", "-t", "ext4", "-b", str(EXT4_BLOCK_SIZE), "-I", str(inode_size), "-m", "0",
         "-L", label, "-U", FS_UUID, "-N", str(inodes),
         "-E", f"hash_seed={FS_UUID},lazy_itable_init=0,root_owner=0:0",
         "-O", EXT4_FEATURES, "-d", stage, "-F", path,
         str(sectors * SECTOR // EXT4_BLOCK_SIZE)],
        check=True, env=env, stdin=subprocess.DEVNULL)
    with open(path, "rb") as fh:
        data = bytearray(fh.read())
    changed = normalize_ext4_inodes(data)
    with open(path, "wb") as fh:
        fh.write(data)
    return {"inodes_normalized": changed}


def remove_label_long_name(path: str, label: str = FAT_LABEL) -> None:
    """Drops the long-name entry that mformat puts before the volume label (4.0.50 puts none: nothing to drop).

    U-Boot's directory walk would otherwise report the label as a file called
    BOOT. That is harmless at source level, and a label with no long name is the
    usual layout.
    """
    with open(path, "r+b") as fh:
        boot = fh.read(SECTOR)
        reserved = struct.unpack("<H", boot[14:16])[0]
        fats = boot[16]
        fat_sectors = struct.unpack("<I", boot[36:40])[0]
        root = (reserved + fats * fat_sectors) * SECTOR
        fh.seek(root)
        first, second = fh.read(32), fh.read(32)
        if first[11] == 0x08 and first[:11] == label.ljust(11).encode() and not any(second):
            return
        if first[11] != 0x0F or second[11] != 0x08 or second[:11] != label.ljust(11).encode():
            raise BuildError("unexpected first entries in the new FAT root directory")
        fh.seek(root)
        fh.write(second + bytes(32))


def build_fat(path: str, files: list, mformat: str, mcopy: str, *, sectors: int = LAYOUT.p1_sectors,
              start: int = LAYOUT.p1_start, cluster: int = FAT_SECTORS_PER_CLUSTER,
              label: str = FAT_LABEL, serial: str = FAT_SERIAL, dirs: tuple = ()) -> None:
    with open(path, "wb") as fh:
        fh.truncate(sectors * SECTOR)
    env = dict(os.environ, MTOOLS_SKIP_CHECK="1", SOURCE_DATE_EPOCH=str(FIXED_EPOCH),
               LC_ALL="C", TZ="UTC")
    subprocess.run(
        [mformat, "-i", path, "-T", str(sectors), "-h", "255", "-s", "63",
         "-H", str(start), "-c", str(cluster), "-F",
         "-v", label, "-N", serial, "::"],
        check=True, env=env, stdin=subprocess.DEVNULL)
    remove_label_long_name(path, label)
    mmd = os.path.join(os.path.dirname(mcopy), "mmd")
    for name in dirs:
        subprocess.run([mmd, "-i", path, "-D", "s", f"::{name}"],
                       check=True, env=env, stdin=subprocess.DEVNULL)
    for source, name in files:
        os.utime(source, (FIXED_EPOCH, FIXED_EPOCH))
        subprocess.run([mcopy, "-i", path, "-m", source, f"::{name}"],
                       check=True, env=env, stdin=subprocess.DEVNULL)


# -------------------------------------------------------------- the build ---

def compute_build_id(pins: dict, overlays: tuple, builder_path: str, prefix: str = BASE_BUILD_PREFIX,
                     extra: tuple = ()) -> str:
    """pins: the build's identity. builder_path: a file hashed last, or None (the builders pass None; the code that
    builds the image is in the identity, as "code")."""
    h = hashlib.sha256()
    for item in extra:
        h.update(item.encode())
    h.update(json.dumps(pins, sort_keys=True).encode())
    for overlay in overlays:
        for rel, _mode in overlay_files(overlay):
            h.update(rel.encode())
            h.update(sha256_file(os.path.join(overlay, rel)).encode())
    if builder_path is not None:
        h.update(sha256_file(builder_path).encode())
    return f"{prefix}-" + h.hexdigest()[:8]


def tool_version(command: list) -> str:
    result = subprocess.run(command, capture_output=True, text=True, stdin=subprocess.DEVNULL)
    text = (result.stdout + result.stderr).strip().splitlines()
    return text[0] if text else "unknown"


def copy_sparse(source: str, image, offset: int) -> None:
    """Writes source into image at offset, leaving all-zero runs as holes."""
    with open(source, "rb") as part:
        position = offset
        while True:
            chunk = part.read(1024 * 1024)
            if not chunk:
                return
            if chunk.count(0) != len(chunk):
                image.seek(position)
                image.write(chunk)
            position += len(chunk)


# ------------------------------------------------------------- panel size ---

# The screen's size for the custom menu (display.width_px and height_px, required of every device;
# check_display_size_record): SCREEN_WORD on the kernel command line after frontend=, which the menu reads as the
# panel size it expects (the A10 Mini V4's 720x540, the R36S V30's and the RG40XXH's 640x480, the RG SP's 720x480).
# Each family's builder checks it: the RK3326's against the kernel tree's native timing (rockchip.py), the H700's
# against each panel table's preferred timing (extlinux.py check_panels).
DISPLAY_SIZE_KEYS = ("width_px", "height_px")
DISPLAY_SIZE_MAX = 4096
SCREEN_WORD = "pp_screen={}x{}"


def check_display_size_record(display: dict, where: str):
    """The display's width_px and height_px, both required of every device (no size is assumed); (width, height)."""
    given = [k for k in DISPLAY_SIZE_KEYS if k in display]
    if len(given) != len(DISPLAY_SIZE_KEYS):
        raise BuildError(f"{where}: {' and '.join(DISPLAY_SIZE_KEYS)} are required: the panel's size, which the menu "
                         "is told and the builder checks against the device tree")
    size = []
    for key in DISPLAY_SIZE_KEYS:
        value = display[key]
        if isinstance(value, bool) or not isinstance(value, int) or not 1 <= value <= DISPLAY_SIZE_MAX:
            raise BuildError(f"{where}: {key} {value!r} is not a whole number of pixels, 1 to {DISPLAY_SIZE_MAX}")
        size.append(value)
    return tuple(size)
