#!/usr/bin/env python3
"""Read-only inspector for a disk image held in a regular file.

For firmware images and card backups whose layout is not known in advance: it reports what it can establish and lists
what it could not; it never guesses. Only regular files are accepted (devices, FIFOs and anything under /dev are
refused before opening), the image is opened O_RDONLY and nothing in it is run. Reports go to --out-dir, which must
not be the image's own directory. Standard library only; memory use does not grow with the image's size.

Run untrusted images with `python3 -I tools/inspect_image.py ...`. Exit status: 0 report written, 2 refused or unusable
arguments, 3 could not write the report.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import os
import re
import stat
import struct
import sys
import zlib
from typing import Any, Dict, Iterator, List, Optional, Tuple

TOOL_VERSION = "1"
SECTOR = 512
CHUNK = 1024 * 1024
ZERO_SECTOR = bytes(SECTOR)
FF_SECTOR = b"\xff" * SECTOR

MBR_TYPES = {
    0x00: "empty", 0x01: "FAT12", 0x04: "FAT16 <32M", 0x05: "extended (CHS)",
    0x06: "FAT16", 0x07: "NTFS/exFAT/HPFS", 0x0B: "FAT32 (CHS)",
    0x0C: "FAT32 (LBA)", 0x0E: "FAT16 (LBA)", 0x0F: "extended (LBA)",
    0x82: "Linux swap", 0x83: "Linux", 0x85: "Linux extended", 0x8E: "Linux LVM",
    0xEE: "GPT protective", 0xEF: "EFI system", 0xFD: "Linux RAID",
}
MBR_EXTENDED = {0x05, 0x0F, 0x85}

GPT_TYPES = {
    "C12A7328-F81F-11D2-BA4B-00A0C93EC93B": "EFI system",
    "EBD0A0A2-B9E5-4433-87C0-68B6B72699C7": "Microsoft basic data",
    "0FC63DAF-8483-4772-8E79-3D69D8477DE4": "Linux filesystem",
    "0657FD6D-A4AB-43C4-84E5-0933C84B4F4F": "Linux swap",
    "E6D6D379-F507-44C2-A23C-238F2A3DF928": "Linux LVM",
    "21686148-6449-6E6F-744E-656564454649": "BIOS boot",
    "BC13C2FF-59E6-4262-A352-B275FD6F7172": "Linux extended boot",
    "69DAD710-2CE4-4E3C-B16C-21A1D49ABED3": "Linux root (ARM32)",
    "B921B045-1DF0-41C3-AF44-4C6F280D3FAE": "Linux root (ARM64)",
}

# Rockchip ID-block header (u-boot tools/rkcommon.c): magic and RC4 key.
RK_IDB_MAGIC = struct.pack("<I", 0x0FF0AA55)
RK_RC4_KEY = bytes([124, 78, 3, 4, 85, 5, 9, 7, 45, 44, 123, 56, 23, 13, 23, 17])

STRING_PATTERNS = [
    ("u-boot", re.compile(rb"U-Boot(?: SPL| TPL)? 20\d\d\.\d\d[\x20-\x7e]{0,100}")),
    ("linux", re.compile(rb"Linux version \d+\.\d+[\x20-\x7e]{0,240}")),
    ("atf", re.compile(rb"(?:BL3[123]: )?v\d\.\d+\([\w-]+\):[\x20-\x7e]{0,80}")),
    ("rk-chip", re.compile(rb"rockchip,(?:rk|px)\d{2,4}[a-z0-9-]*")),
]
STRING_OVERLAP = 512
MAX_STRINGS_PER_KIND = 40
MD_FILE_LIMIT = 200
MD_STRING_LIMIT = 12


# ---------------------------------------------------------------- refusal -----

class Refusal(Exception):
    """The arguments are unsafe or unusable; no image data has been read."""


def check_image_path(path: str) -> str:
    """Return the resolved path of a regular file, or raise Refusal.

    Uses stat() before any open() so that a device node is never opened.
    """
    resolved = os.path.realpath(path)
    for candidate in (os.path.abspath(path), resolved):
        if candidate == "/dev" or candidate.startswith("/dev/"):
            raise Refusal(f"refusing a path under /dev: {candidate}")
    try:
        st = os.stat(path)
    except OSError as exc:
        raise Refusal(f"cannot stat {path}: {exc}") from exc
    mode = st.st_mode
    if stat.S_ISBLK(mode):
        raise Refusal(f"refusing a block device: {path}")
    if stat.S_ISCHR(mode):
        raise Refusal(f"refusing a character device: {path}")
    if stat.S_ISDIR(mode):
        raise Refusal(f"refusing a directory: {path}")
    if not stat.S_ISREG(mode):
        raise Refusal(f"refusing a non-regular file: {path}")
    return resolved


def check_out_dir(out_dir: str, image_path: str) -> str:
    """Return the output directory's real path, or raise Refusal."""
    resolved = os.path.realpath(out_dir)
    if resolved == "/dev" or resolved.startswith("/dev/"):
        raise Refusal(f"refusing an output directory under /dev: {resolved}")
    if resolved == os.path.dirname(image_path):
        raise Refusal("refusing to write reports beside the input image; "
                      "choose another --out-dir")
    if os.path.exists(resolved) and not os.path.isdir(resolved):
        raise Refusal(f"--out-dir exists and is not a directory: {resolved}")
    return resolved


# ---------------------------------------------------------------- reading -----

class Image:
    """Bounded positional reads from a read-only file descriptor."""

    def __init__(self, path: str) -> None:
        flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOCTTY", 0)
        self.fd = os.open(path, flags)
        st = os.fstat(self.fd)
        if not stat.S_ISREG(st.st_mode):  # lost a race with the stat() check
            os.close(self.fd)
            raise Refusal(f"not a regular file once opened: {path}")
        self.size = st.st_size
        self.path = path

    def read(self, offset: int, length: int) -> bytes:
        """Read up to length bytes; short or empty at or past end of file."""
        if offset < 0 or length <= 0 or offset >= self.size:
            return b""
        out = []
        remaining = length
        while remaining > 0:
            part = os.pread(self.fd, min(remaining, CHUNK), offset)
            if not part:
                break
            out.append(part)
            offset += len(part)
            remaining -= len(part)
        return b"".join(out)

    def chunks(self, start: int, end: int, size: int = CHUNK) -> Iterator[Tuple[int, bytes]]:
        pos = max(start, 0)
        end = min(end, self.size)
        while pos < end:
            data = self.read(pos, min(size, end - pos))
            if not data:
                return
            yield pos, data
            pos += len(data)

    def close(self) -> None:
        os.close(self.fd)


def sha256_range(img: Image, start: int, end: int) -> str:
    digest = hashlib.sha256()
    for _, data in img.chunks(start, end):
        digest.update(data)
    return digest.hexdigest()


def ascii_field(raw: bytes) -> str:
    return raw.split(b"\0", 1)[0].decode("ascii", "replace").strip()


def fmt_guid(raw: bytes) -> str:
    a, b, c = struct.unpack("<IHH", raw[:8])
    tail = raw[8:16].hex().upper()
    return f"{a:08X}-{b:04X}-{c:04X}-{tail[:4]}-{tail[4:]}"


def fmt_uuid(raw: bytes) -> str:
    h = raw.hex()
    return f"{h[:8]}-{h[8:12]}-{h[12:16]}-{h[16:20]}-{h[20:32]}"


def human(n: int) -> str:
    value = float(n)
    for unit in ("B", "KiB", "MiB", "GiB", "TiB"):
        if value < 1024 or unit == "TiB":
            return f"{int(value)} B" if unit == "B" else f"{value:.1f} {unit}"
        value /= 1024
    return f"{n} B"


# ------------------------------------------------------------ partitioning -----

def parse_mbr(img: Image, notes: List[str]) -> Dict[str, Any]:
    result: Dict[str, Any] = {"present": False, "partitions": []}
    sector0 = img.read(0, SECTOR)
    if len(sector0) < SECTOR:
        notes.append(f"Image is smaller than one sector ({len(sector0)} bytes); no MBR.")
        return result
    if sector0[510:512] != b"\x55\xaa":
        return result
    result["boot_signature"] = True
    entries = []
    for index in range(4):
        raw = sector0[446 + index * 16: 446 + (index + 1) * 16]
        boot, ptype = raw[0], raw[4]
        start, count = struct.unpack("<II", raw[8:16])
        entries.append((index + 1, boot, ptype, start, count))
    valid_flags = all(e[1] in (0x00, 0x80) for e in entries)
    used = [e for e in entries if e[2] != 0 and e[4] != 0]
    if not valid_flags or not used:
        # 55 AA alone also marks a FAT volume boot sector with no partition table.
        result["boot_signature_only"] = True
        return result
    result["present"] = True
    result["disk_signature"] = f"0x{struct.unpack('<I', sector0[440:444])[0]:08X}"
    result["bootcode_nonzero_bytes"] = sum(1 for b in sector0[:440] if b)
    for number, boot, ptype, start, count in used:
        result["partitions"].append({
            "number": number,
            "scheme": "MBR",
            "bootable": boot == 0x80,
            "type_id": f"0x{ptype:02X}",
            "type_name": MBR_TYPES.get(ptype, "unknown"),
            "start_lba": start,
            "sectors": count,
        })
    for part in list(result["partitions"]):
        if int(part["type_id"], 16) in MBR_EXTENDED:
            result["partitions"].extend(_walk_ebr(img, part["start_lba"], part["sectors"], notes))
    return result


def _walk_ebr(img: Image, base: int, span: int, notes: List[str]) -> List[Dict[str, Any]]:
    logical: List[Dict[str, Any]] = []
    seen = set()
    current = base
    number = 5
    while current not in seen and len(logical) < 128:
        seen.add(current)
        sector = img.read(current * SECTOR, SECTOR)
        if len(sector) < SECTOR or sector[510:512] != b"\x55\xaa":
            notes.append(f"EBR at LBA {current} is missing or has no signature; "
                         "logical-partition walk stopped.")
            break
        first = sector[446:462]
        second = sector[462:478]
        ptype = first[4]
        rel, count = struct.unpack("<II", first[8:16])
        if ptype and count:
            logical.append({
                "number": number, "scheme": "MBR-logical", "bootable": first[0] == 0x80,
                "type_id": f"0x{ptype:02X}", "type_name": MBR_TYPES.get(ptype, "unknown"),
                "start_lba": current + rel, "sectors": count,
            })
            number += 1
        next_rel = struct.unpack("<I", second[8:12])[0]
        if second[4] not in MBR_EXTENDED or not next_rel or next_rel >= span:
            return logical
        current = base + next_rel
    if current in seen and len(seen) > 1:
        notes.append("EBR chain revisits a sector or is too long; walk stopped.")
    return logical


def parse_gpt(img: Image, notes: List[str]) -> Dict[str, Any]:
    result: Dict[str, Any] = {"present": False, "partitions": []}
    for sector_size in (512, 4096):
        header = img.read(sector_size, 92)
        if len(header) >= 92 and header[:8] == b"EFI PART":
            result["present"] = True
            result["sector_size"] = sector_size
            break
    else:
        return result
    sector_size = result["sector_size"]
    fields = struct.unpack("<8sIII4xQQQQ16sQIII", header[:92])
    (_, revision, header_size, header_crc, current_lba, backup_lba, first_lba,
     last_lba, disk_guid, entries_lba, entry_count, entry_size, entries_crc) = fields
    result.update({
        "revision": f"0x{revision:08X}", "header_size": header_size,
        "current_lba": current_lba, "backup_lba": backup_lba,
        "first_usable_lba": first_lba, "last_usable_lba": last_lba,
        "disk_guid": fmt_guid(disk_guid), "entries_lba": entries_lba,
        "entry_count": entry_count, "entry_size": entry_size,
    })
    if 92 <= header_size <= sector_size:
        full = bytearray(img.read(sector_size, header_size))
        if len(full) == header_size:
            full[16:20] = b"\0\0\0\0"
            result["header_crc_ok"] = (zlib.crc32(bytes(full)) & 0xFFFFFFFF) == header_crc
    else:
        notes.append(f"GPT header size {header_size} is implausible; CRC not checked.")
    if not (128 <= entry_size <= 4096 and 0 < entry_count <= 4096):
        notes.append(f"GPT entry geometry ({entry_count} x {entry_size}) is implausible; "
                     "entries not read.")
        return result
    table = img.read(entries_lba * sector_size, entry_count * entry_size)
    if len(table) < entry_count * entry_size:
        notes.append("GPT entry table is cut off by the end of the image.")
    else:
        result["entries_crc_ok"] = (zlib.crc32(table) & 0xFFFFFFFF) == entries_crc
    for index in range(len(table) // entry_size):
        raw = table[index * entry_size:(index + 1) * entry_size]
        if raw[:16] == bytes(16):
            continue
        first, last, attrs = struct.unpack("<QQQ", raw[32:56])
        guid = fmt_guid(raw[:16])
        name = raw[56:128].decode("utf-16-le", "replace").split("\0", 1)[0]
        result["partitions"].append({
            "number": index + 1, "scheme": "GPT", "bootable": bool(attrs & 4),
            "type_id": guid, "type_name": GPT_TYPES.get(guid, "unknown"),
            "name": name, "unique_guid": fmt_guid(raw[16:32]),
            "attributes": f"0x{attrs:016X}", "start_lba": first,
            "sectors": max(last - first + 1, 0),
        })
    backup = img.read(backup_lba * sector_size, 8) if backup_lba else b""
    result["backup_header_found"] = backup == b"EFI PART"
    if not result["backup_header_found"]:
        notes.append(f"GPT backup header not found at LBA {backup_lba} "
                     "(a truncated or resized image can cause this).")
    return result


# ------------------------------------------------------------- filesystems -----

def probe_filesystem(img: Image, start: int) -> Optional[Dict[str, Any]]:
    """Identify a filesystem from magic numbers at byte offset start."""
    head = img.read(start, 4096)
    if not head:
        return None
    info = _probe_fat_family(head)
    if info:
        return info
    sb = img.read(start + 1024, 1024)
    if len(sb) >= 264 and sb[56:58] == b"\x53\xef":
        return _probe_ext(sb)
    if sb[:4] == struct.pack("<I", 0xF2F52010):
        return {"type": "f2fs"}
    if sb[:4] == struct.pack("<I", 0xE0F5E1E2):
        return {"type": "erofs"}
    btrfs = img.read(start + 0x10000, 0x400)
    if len(btrfs) >= 0x22B and btrfs[0x40:0x48] == b"_BHRfS_M":
        return _probe_btrfs(btrfs)
    if head[:4] in (b"hsqs", b"sqsh"):
        return _probe_squashfs(head)
    if head[:4] == b"XFSB":
        return {"type": "xfs", "block_size": struct.unpack(">I", head[4:8])[0],
                "label": ascii_field(head[108:120])}
    if head[:8] == b"-rom1fs-":
        return {"type": "romfs"}
    if head[:4] in (b"\x45\x3d\xcd\x28", b"\x28\xcd\x3d\x45"):
        return {"type": "cramfs"}
    if head[:6] == b"LUKS\xba\xbe":
        return {"type": "luks"}
    if head[:8] == b"ANDROID!":
        return {"type": "android-boot-image", "note": "not a filesystem"}
    if len(head) >= 4096 and head[4086:4096] in (b"SWAPSPACE2", b"SWAP-SPACE"):
        return {"type": "linux-swap"}
    iso = img.read(start + 32769, 5)
    if iso == b"CD001":
        return {"type": "iso9660"}
    return None


def _probe_fat_family(head: bytes) -> Optional[Dict[str, Any]]:
    if len(head) < 512:
        return None
    if head[3:11] == b"EXFAT   ":
        shift = head[108]
        spc_shift = head[109]
        size = struct.unpack("<Q", head[72:80])[0]
        return {"type": "exfat", "volume_sectors": size,
                "bytes_per_sector": 1 << shift if shift < 16 else None,
                "cluster_bytes": (1 << (shift + spc_shift)) if shift + spc_shift < 32 else None,
                "listing": "not supported (exFAT directory parser not implemented)"}
    if head[3:11] == b"NTFS    ":
        return {"type": "ntfs"}
    bpb = parse_bpb(head)
    return bpb


def parse_bpb(head: bytes) -> Optional[Dict[str, Any]]:
    """Validate a FAT BIOS parameter block and classify by cluster count."""
    if len(head) < 512 or head[510:512] != b"\x55\xaa":
        return None
    if head[0] not in (0xEB, 0xE9, 0xE8, 0x00):
        return None
    bps = struct.unpack("<H", head[11:13])[0]
    spc = head[13]
    reserved = struct.unpack("<H", head[14:16])[0]
    fats = head[16]
    root_entries = struct.unpack("<H", head[17:19])[0]
    total16 = struct.unpack("<H", head[19:21])[0]
    fat16 = struct.unpack("<H", head[22:24])[0]
    total32 = struct.unpack("<I", head[32:36])[0]
    fat32 = struct.unpack("<I", head[36:40])[0]
    if bps not in (512, 1024, 2048, 4096) or spc == 0 or spc & (spc - 1):
        return None
    if reserved == 0 or fats == 0 or fats > 4:
        return None
    fat_size = fat16 or fat32
    total = total16 or total32
    if not fat_size or not total:
        return None
    root_sectors = ((root_entries * 32) + (bps - 1)) // bps
    data_start = reserved + fats * fat_size + root_sectors
    if data_start >= total:
        return None
    clusters = (total - data_start) // spc
    if clusters < 4085:
        kind = "fat12"
    elif clusters < 65525:
        kind = "fat16"
    else:
        kind = "fat32"
    info: Dict[str, Any] = {
        "type": kind, "bytes_per_sector": bps, "sectors_per_cluster": spc,
        "reserved_sectors": reserved, "fat_count": fats, "fat_sectors": fat_size,
        "root_entries": root_entries, "total_sectors": total, "clusters": clusters,
        "first_data_sector": data_start,
        "oem": head[3:11].decode("ascii", "replace").strip(),
    }
    if kind == "fat32":
        info["root_cluster"] = struct.unpack("<I", head[44:48])[0]
        info["volume_label"] = head[71:82].decode("ascii", "replace").strip()
        info["volume_id"] = f"{struct.unpack('<I', head[67:71])[0]:08X}"
    else:
        info["volume_label"] = head[43:54].decode("ascii", "replace").strip()
        info["volume_id"] = f"{struct.unpack('<I', head[39:43])[0]:08X}"
    return info


EXT_COMPAT = {0x4: "has_journal"}
EXT_INCOMPAT = {0x2: "filetype", 0x4: "recover", 0x8: "journal_dev", 0x10: "meta_bg",
                0x40: "extents", 0x80: "64bit", 0x100: "mmp", 0x200: "flex_bg",
                0x400: "ea_inode", 0x1000: "dirdata", 0x2000: "csum_seed",
                0x4000: "large_dir", 0x8000: "inline_data", 0x10000: "encrypt"}
EXT_ROCOMPAT = {0x1: "sparse_super", 0x2: "large_file", 0x8: "huge_file", 0x10: "gdt_csum",
                0x20: "dir_nlink", 0x40: "extra_isize", 0x400: "metadata_csum",
                0x1000: "readonly", 0x2000: "project"}


def _flag_names(value: int, table: Dict[int, str]) -> List[str]:
    names = [name for bit, name in table.items() if value & bit]
    unknown = value & ~sum(table)
    if unknown:
        names.append(f"unknown(0x{unknown:x})")
    return names


def _probe_ext(sb: bytes) -> Dict[str, Any]:
    blocks_lo, log_block = struct.unpack("<I", sb[4:8])[0], struct.unpack("<I", sb[24:28])[0]
    compat, incompat, rocompat = struct.unpack("<III", sb[92:104])
    blocks_hi = struct.unpack("<I", sb[336:340])[0] if len(sb) >= 340 and incompat & 0x80 else 0
    block_size = 1024 << log_block if log_block < 8 else None
    if incompat & 0x2C0 or rocompat & 0x478:
        kind = "ext4"
    elif compat & 0x4:
        kind = "ext3"
    else:
        kind = "ext2"
    blocks = (blocks_hi << 32) | blocks_lo
    return {
        "type": kind,
        "classification": "derived from feature flags",
        "block_size": block_size,
        "blocks": blocks,
        "size_bytes": blocks * block_size if block_size else None,
        "uuid": fmt_uuid(sb[104:120]),
        "label": ascii_field(sb[120:136]),
        "last_mount_path": ascii_field(sb[136:200]),
        "features_compat": _flag_names(compat, EXT_COMPAT),
        "features_incompat": _flag_names(incompat, EXT_INCOMPAT),
        "features_ro_compat": _flag_names(rocompat, EXT_ROCOMPAT),
    }


def _probe_btrfs(sb: bytes) -> Dict[str, Any]:
    generation, _root = struct.unpack("<QQ", sb[0x48:0x58])
    total, used = struct.unpack("<QQ", sb[0x70:0x80])
    sectorsize, nodesize = struct.unpack("<II", sb[0x90:0x98])
    compat, ro_compat, incompat = struct.unpack("<QQQ", sb[0xAC:0xC4])
    csum_type = struct.unpack("<H", sb[0xC4:0xC6])[0]
    return {
        "type": "btrfs",
        "fsid": fmt_uuid(sb[0x20:0x30]),
        "label": ascii_field(sb[0x12B:0x22B]),
        "generation": generation, "total_bytes": total, "bytes_used": used,
        "sectorsize": sectorsize, "nodesize": nodesize,
        "compat_flags": f"0x{compat:x}", "compat_ro_flags": f"0x{ro_compat:x}",
        "incompat_flags": f"0x{incompat:x}", "csum_type": csum_type,
    }


SQUASH_COMP = {1: "gzip", 2: "lzma", 3: "lzo", 4: "xz", 5: "lz4", 6: "zstd"}


def _probe_squashfs(head: bytes) -> Dict[str, Any]:
    order = "<" if head[:4] == b"hsqs" else ">"
    inodes, _mtime, block_size = struct.unpack(order + "III", head[4:16])
    compression = struct.unpack(order + "H", head[20:22])[0]
    major, minor = struct.unpack(order + "HH", head[28:32])
    size = struct.unpack(order + "Q", head[40:48])[0]
    return {"type": "squashfs", "version": f"{major}.{minor}", "inodes": inodes,
            "block_size": block_size,
            "compression": SQUASH_COMP.get(compression, f"unknown({compression})"),
            "bytes_used": size}


# ---------------------------------------------------------- FAT file listing --

class FatReader:
    """Minimal read-only FAT12/16/32 walker, resistant to corrupt structures."""

    MAX_ENTRIES = 20000
    MAX_DEPTH = 16

    def __init__(self, img: Image, start: int, bpb: Dict[str, Any], notes: List[str]) -> None:
        self.img = img
        self.start = start
        self.bpb = bpb
        self.notes = notes
        self.bps = bpb["bytes_per_sector"]
        self.cluster_bytes = self.bps * bpb["sectors_per_cluster"]
        self.fat_offset = start + bpb["reserved_sectors"] * self.bps
        self.data_offset = start + bpb["first_data_sector"] * self.bps
        self.kind = bpb["type"]
        self.max_cluster = bpb["clusters"] + 1
        self.entries = 0
        self.truncated = False
        self._fat_cache: Dict[int, bytes] = {}

    def _fat_read(self, offset: int, length: int) -> bytes:
        page = offset // 4096
        result = b""
        while len(result) < length:
            data = self._fat_cache.get(page)
            if data is None:
                data = self.img.read(self.fat_offset + page * 4096, 4096)
                if len(self._fat_cache) > 256:
                    self._fat_cache.clear()
                self._fat_cache[page] = data
            within = offset + len(result) - page * 4096
            part = data[within:within + (length - len(result))]
            if not part:
                return result
            result += part
            page += 1
        return result

    def next_cluster(self, cluster: int) -> Optional[int]:
        """Return the following cluster, or None at end of chain or on damage."""
        if self.kind == "fat32":
            raw = self._fat_read(cluster * 4, 4)
            if len(raw) < 4:
                return None
            value = struct.unpack("<I", raw)[0] & 0x0FFFFFFF
            end = 0x0FFFFFF8
        elif self.kind == "fat16":
            raw = self._fat_read(cluster * 2, 2)
            if len(raw) < 2:
                return None
            value = struct.unpack("<H", raw)[0]
            end = 0xFFF8
        else:
            raw = self._fat_read(cluster * 3 // 2, 2)
            if len(raw) < 2:
                return None
            word = struct.unpack("<H", raw)[0]
            value = word >> 4 if cluster & 1 else word & 0x0FFF
            end = 0xFF8
        if value >= end or value < 2 or value > self.max_cluster:
            return None
        return value

    def chain(self, first: int, limit_bytes: Optional[int] = None) -> Iterator[int]:
        seen = set()
        cluster = first
        produced = 0
        while cluster is not None and 2 <= cluster <= self.max_cluster:
            if cluster in seen:
                self.notes.append(f"FAT chain loop detected at cluster {cluster}; stopped.")
                return
            seen.add(cluster)
            yield cluster
            produced += self.cluster_bytes
            if limit_bytes is not None and produced >= limit_bytes:
                return
            cluster = self.next_cluster(cluster)

    def cluster_offset(self, cluster: int) -> int:
        return self.data_offset + (cluster - 2) * self.cluster_bytes

    def read_file(self, first: int, size: int, limit: Optional[int] = None) -> Iterator[bytes]:
        """Yield the file's content; stops short if the chain or image ends."""
        remaining = size if limit is None else min(size, limit)
        if remaining <= 0 or first < 2:
            return
        for cluster in self.chain(first, remaining):
            part = self.img.read(self.cluster_offset(cluster), min(self.cluster_bytes, remaining))
            if not part:
                return
            yield part
            remaining -= len(part)
            if remaining <= 0 or len(part) < min(self.cluster_bytes, remaining + len(part)):
                return

    def _dir_data(self, cluster: Optional[int]) -> Iterator[bytes]:
        if cluster is None:  # fixed FAT12/16 root directory
            start = self.start + (self.bpb["reserved_sectors"] +
                                  self.bpb["fat_count"] * self.bpb["fat_sectors"]) * self.bps
            data = self.img.read(start, self.bpb["root_entries"] * 32)
            if data:
                yield data
            return
        for item in self.chain(cluster):
            data = self.img.read(self.cluster_offset(item), self.cluster_bytes)
            if not data:
                return
            yield data

    def walk(self) -> List[Dict[str, Any]]:
        root = self.bpb.get("root_cluster") if self.kind == "fat32" else None
        out: List[Dict[str, Any]] = []
        self._walk_dir(root, "", 0, out, set())
        return out

    def _walk_dir(self, cluster: Optional[int], prefix: str, depth: int,
                  out: List[Dict[str, Any]], visited: set) -> None:
        if depth > self.MAX_DEPTH:
            self.notes.append(f"FAT directory depth limit reached at {prefix or '/'}.")
            return
        if cluster is not None:
            if cluster in visited:
                self.notes.append(f"FAT directory loop detected at {prefix or '/'}; skipped.")
                return
            visited.add(cluster)
        lfn: Dict[int, str] = {}
        for data in self._dir_data(cluster):
            for pos in range(0, len(data) - 31, 32):
                entry = data[pos:pos + 32]
                first = entry[0]
                if first == 0x00:
                    return
                if first == 0xE5:
                    lfn.clear()
                    continue
                attr = entry[11]
                if attr == 0x0F:
                    seq = first & 0x1F
                    part = (entry[1:11] + entry[14:26] + entry[28:32]).decode("utf-16-le", "replace")
                    lfn[seq] = part.split("\0", 1)[0].rstrip("￿")
                    continue
                if attr & 0x08:  # volume label
                    lfn.clear()
                    continue
                name = "".join(lfn[k] for k in sorted(lfn)) if lfn else _short_name(entry)
                lfn.clear()
                if name in (".", ".."):
                    continue
                self.entries += 1
                if self.entries > self.MAX_ENTRIES:
                    if not self.truncated:
                        self.notes.append(f"FAT listing stopped at {self.MAX_ENTRIES} entries.")
                    self.truncated = True
                    return
                hi, lo = struct.unpack("<H", entry[20:22])[0], struct.unpack("<H", entry[26:28])[0]
                first_cluster = (hi << 16 | lo) if self.kind == "fat32" else lo
                size = struct.unpack("<I", entry[28:32])[0]
                path = f"{prefix}/{name}"
                is_dir = bool(attr & 0x10)
                record = {"path": path, "dir": is_dir, "size": 0 if is_dir else size,
                          "attr": f"0x{attr:02X}", "first_cluster": first_cluster,
                          "mtime": _fat_time(entry[22:26])}
                out.append(record)
                if is_dir:
                    self._walk_dir(first_cluster, path, depth + 1, out, visited)
                    if self.truncated:
                        return


def _short_name(entry: bytes) -> str:
    """An 8.3 name; byte 12 says which part is shown in lower case (Windows NT's flags, which mtools 4.0.50 writes)."""
    base = entry[0:8].decode("cp437", "replace").rstrip()
    ext = entry[8:11].decode("cp437", "replace").rstrip()
    if entry[0] == 0x05:
        base = "å" + base[1:]
    if entry[12] & 0x08:
        base = base.lower()
    if entry[12] & 0x10:
        ext = ext.lower()
    return f"{base}.{ext}" if ext else base


def _fat_time(raw: bytes) -> Optional[str]:
    tval, dval = struct.unpack("<HH", raw)
    if not dval:
        return None
    year, month, day = 1980 + (dval >> 9), (dval >> 5) & 0xF, dval & 0x1F
    hour, minute, sec = tval >> 11, (tval >> 5) & 0x3F, (tval & 0x1F) * 2
    return f"{year:04d}-{month:02d}-{day:02d} {hour:02d}:{minute:02d}:{sec:02d}"


# --------------------------------------------- kernel module directories -----
# A kernel release string (and any -g<hash> it carries) is the directory name
# under lib/modules.  Only directory names are read; symlinks are not followed,
# so the common locations are each tried directly.

MODULE_DIR_PATHS = ("usr/lib/modules", "lib/modules", "system/lib/modules", "vendor/lib/modules")
GIT_HASH_SUFFIX = re.compile(r"-g([0-9a-f]{7,40})(?:-dirty)?(?:$|[^0-9a-f])")
MAX_TREE_NODES = 4096
MAX_DIR_BYTES = 16 * 1024 * 1024


class BtrfsDirs:
    """Directory lookups in a single-device btrfs, by tree descent."""

    UNSUPPORTED_PROFILES = 0x8 | 0x40 | 0x80 | 0x100  # RAID0, RAID10, RAID5, RAID6

    def __init__(self, img: Image, start: int) -> None:
        self.img = img
        self.start = start
        sb = img.read(start + 0x10000, 4096)
        if len(sb) < 0xB2B or sb[0x40:0x48] != b"_BHRfS_M":
            raise ValueError("btrfs superblock is incomplete")
        self.root_tree = struct.unpack("<Q", sb[0x50:0x58])[0]
        chunk_root = struct.unpack("<Q", sb[0x58:0x60])[0]
        self.nodesize = struct.unpack("<I", sb[0x94:0x98])[0]
        if not 4096 <= self.nodesize <= 65536:
            raise ValueError(f"implausible btrfs node size {self.nodesize}")
        self.nodes_read = 0
        self.chunks: List[Tuple[int, int, int]] = []
        array_size = struct.unpack("<I", sb[0xA0:0xA4])[0]
        array = sb[0x32B:0x32B + min(array_size, 2048)]
        pos = 0
        while pos + 17 + 48 <= len(array):
            logical = struct.unpack("<Q", array[pos + 9:pos + 17])[0]
            pos += 17
            pos += self._add_chunk(logical, array[pos:])
        for items in self._walk_all(chunk_root):
            for _obj, ktype, offset, data in items:
                if ktype == 228:
                    self._add_chunk(offset, data)
        self.fs_tree = None
        for items in self._walk_all(self.root_tree, wanted=5):
            for obj, ktype, _offset, data in items:
                if obj == 5 and ktype == 132:
                    self.fs_tree = struct.unpack("<Q", data[176:184])[0]
        if self.fs_tree is None:
            raise ValueError("btrfs FS_TREE root not found")

    def _add_chunk(self, logical: int, raw: bytes) -> int:
        length, _owner, _stripe, ctype = struct.unpack("<QQQQ", raw[:32])
        stripes = struct.unpack("<H", raw[44:46])[0]
        if ctype & self.UNSUPPORTED_PROFILES:
            raise ValueError("btrfs striped profile is not supported")
        physical = struct.unpack("<Q", raw[56:64])[0]
        self.chunks.append((logical, length, physical))
        return 48 + 32 * stripes

    def _node(self, logical: int) -> bytes:
        self.nodes_read += 1
        if self.nodes_read > MAX_TREE_NODES:
            raise ValueError("btrfs node-read limit reached")
        for first, length, physical in self.chunks:
            if first <= logical < first + length:
                data = self.img.read(self.start + physical + logical - first, self.nodesize)
                if len(data) < self.nodesize:
                    raise ValueError("btrfs node is cut off by the end of the image")
                return data
        raise ValueError(f"btrfs logical address {logical:#x} is not mapped")

    def _walk_all(self, root: int, wanted: Optional[int] = None) -> Iterator[List[Tuple[int, int, int, bytes]]]:
        """Yield leaf items, restricted to one objectid if wanted is given."""
        stack = [root]
        while stack:
            node = self._node(stack.pop())
            count = struct.unpack("<I", node[0x60:0x64])[0]
            if count > self.nodesize // 25:
                raise ValueError("btrfs node item count is implausible")
            base = 0x65
            if node[0x64]:
                keys = [struct.unpack("<Q", node[base + i * 33:base + i * 33 + 8])[0] for i in range(count)]
                children = []
                for i in range(count):
                    if wanted is not None:
                        if keys[i] > wanted or (i + 1 < count and keys[i + 1] < wanted):
                            continue
                    children.append(struct.unpack("<Q", node[base + i * 33 + 17:base + i * 33 + 25])[0])
                stack.extend(reversed(children))
                continue
            items = []
            for i in range(count):
                obj, ktype, offset, data_off, size = struct.unpack("<QBQII", node[base + i * 25:base + i * 25 + 25])
                if wanted is None or obj == wanted:
                    items.append((obj, ktype, offset, node[base + data_off:base + data_off + size]))
            yield items

    def entries(self, inode: int) -> Dict[str, int]:
        found: Dict[str, int] = {}
        for items in self._walk_all(self.fs_tree, wanted=inode):
            for _obj, ktype, _offset, data in items:
                if ktype == 96 and len(data) >= 30:  # DIR_INDEX
                    name_len = struct.unpack("<H", data[27:29])[0]
                    name = data[30:30 + name_len].decode("utf-8", "replace")
                    found[name] = struct.unpack("<Q", data[0:8])[0]
        return found

    root_inode = 256


class ExtDirs:
    """Directory lookups in ext2/3/4 using extents or classic block maps."""

    root_inode = 2

    def __init__(self, img: Image, start: int) -> None:
        self.img = img
        self.start = start
        sb = img.read(start + 1024, 1024)
        if len(sb) < 256 or sb[56:58] != b"\x53\xef":
            raise ValueError("ext superblock is incomplete")
        self.block = 1024 << struct.unpack("<I", sb[24:28])[0]
        self.first_data = struct.unpack("<I", sb[20:24])[0]
        self.inodes_per_group = struct.unpack("<I", sb[40:44])[0]
        self.inode_size = struct.unpack("<H", sb[88:90])[0] or 128
        incompat = struct.unpack("<I", sb[96:100])[0]
        self.desc_size = 32
        if incompat & 0x80:
            self.desc_size = max(struct.unpack("<H", sb[254:256])[0], 32)
        if not self.inodes_per_group:
            raise ValueError("ext superblock has no inodes per group")

    def _read_block(self, number: int) -> bytes:
        data = self.img.read(self.start + number * self.block, self.block)
        if len(data) < self.block:
            raise ValueError("ext block is cut off by the end of the image")
        return data

    def _inode(self, number: int) -> bytes:
        group = (number - 1) // self.inodes_per_group
        desc_offset = (self.first_data + 1) * self.block + group * self.desc_size
        desc = self.img.read(self.start + desc_offset, self.desc_size)
        if len(desc) < 32:
            raise ValueError("ext group descriptor is cut off")
        table = struct.unpack("<I", desc[8:12])[0]
        if self.desc_size >= 64 and len(desc) >= 44:
            table |= struct.unpack("<I", desc[40:44])[0] << 32
        index = (number - 1) % self.inodes_per_group
        raw = self.img.read(self.start + table * self.block + index * self.inode_size, 128)
        if len(raw) < 128:
            raise ValueError("ext inode is cut off")
        return raw

    def _extent_blocks(self, node: bytes, depth_limit: int = 5) -> Iterator[int]:
        magic, entries, _max, depth = struct.unpack("<HHHH", node[:8])
        if magic != 0xF30A or depth_limit == 0:
            raise ValueError("bad ext extent header")
        for i in range(entries):
            raw = node[12 + i * 12:24 + i * 12]
            if len(raw) < 12:
                return
            if depth:
                leaf = struct.unpack("<I", raw[4:8])[0] | (struct.unpack("<H", raw[8:10])[0] << 32)
                yield from self._extent_blocks(self._read_block(leaf), depth_limit - 1)
            else:
                count = struct.unpack("<H", raw[4:6])[0]
                if count > 32768:  # uninitialised extent: nothing written there
                    continue
                first = struct.unpack("<I", raw[8:12])[0] | (struct.unpack("<H", raw[6:8])[0] << 32)
                yield from range(first, first + count)

    def _map_blocks(self, block_area: bytes) -> Iterator[int]:
        pointers = struct.unpack("<15I", block_area[:60])
        yield from (p for p in pointers[:12] if p)
        per_block = self.block // 4
        if pointers[12]:
            yield from (p for p in struct.unpack(f"<{per_block}I", self._read_block(pointers[12])) if p)
        if pointers[13]:
            for indirect in struct.unpack(f"<{per_block}I", self._read_block(pointers[13])):
                if indirect:
                    yield from (p for p in struct.unpack(f"<{per_block}I", self._read_block(indirect)) if p)

    def entries(self, inode: int) -> Dict[str, int]:
        raw = self._inode(inode)
        mode = struct.unpack("<H", raw[0:2])[0]
        if (mode & 0xF000) != 0x4000:
            return {}
        flags = struct.unpack("<I", raw[32:36])[0]
        if flags & 0x10000000:
            raise ValueError("ext inline directory is not supported")
        area = raw[40:100]
        blocks = self._extent_blocks(area) if flags & 0x80000 else self._map_blocks(area)
        found: Dict[str, int] = {}
        read = 0
        for number in blocks:
            read += self.block
            if read > MAX_DIR_BYTES:
                raise ValueError("ext directory is implausibly large")
            data = self._read_block(number)
            pos = 0
            while pos + 8 <= len(data):
                child, rec_len, name_len = struct.unpack("<IHB", data[pos:pos + 7])
                if rec_len < 8:
                    break
                if child:
                    name = data[pos + 8:pos + 8 + name_len].decode("utf-8", "replace")
                    if name not in (".", ".."):
                        found[name] = child
                pos += rec_len
        return found


def find_module_dirs(img: Image, start: int, fs_type: str) -> List[Dict[str, Any]]:
    """List directory names under the usual lib/modules paths of a filesystem."""
    reader: Any = BtrfsDirs(img, start) if fs_type == "btrfs" else ExtDirs(img, start)
    results = []
    for path in MODULE_DIR_PATHS:
        inode = reader.root_inode
        for part in path.split("/"):
            inode = reader.entries(inode).get(part)
            if inode is None:
                break
        if inode is None:
            continue
        names = sorted(reader.entries(inode))
        results.append({"path": "/" + path, "kernel_releases": names,
                        "git_hashes": sorted({m.group(1) for n in names for m in [GIT_HASH_SUFFIX.search(n)] if m})})
    return results


# --------------------------------------------------- blob identification -----

def identify_blob(head: bytes, total: Optional[int] = None) -> Optional[Dict[str, Any]]:
    """Name a payload format from its first bytes.  Returns None if unknown."""
    if len(head) >= 64 and head[:4] == b"\x27\x05\x19\x56":
        return _identify_uimage(head)
    if len(head) >= 64 and head[56:60] == b"ARM\x64":
        text_offset, image_size = struct.unpack("<QQ", head[8:24])
        return {"format": "arm64 Linux Image (uncompressed)", "text_offset": f"0x{text_offset:x}",
                "header_image_size": image_size}
    if len(head) >= 48 and head[36:40] == struct.pack("<I", 0x016F2818):
        return {"format": "arm32 zImage"}
    if len(head) >= 24 and head[:4] == b"\xd0\x0d\xfe\xed":
        size, _struct, _strings, _rsv, version = struct.unpack(">IIIII", head[4:24])
        return {"format": "flattened device tree", "fdt_totalsize": size, "fdt_version": version}
    if head[:3] == b"\x1f\x8b\x08":
        return {"format": "gzip"}
    if head[:6] == b"\xfd7zXZ\x00":
        return {"format": "xz"}
    if head[:4] == b"\x04\x22\x4d\x18":
        return {"format": "lz4 frame"}
    if head[:4] == b"\x02\x21\x4c\x18":
        return {"format": "lz4 legacy"}
    if head[:4] == b"\x28\xb5\x2f\xfd":
        return {"format": "zstd"}
    if head[:4] == b"\x7fELF":
        return {"format": "ELF", "class": {1: "32-bit", 2: "64-bit"}.get(head[4], "unknown")}
    if head[:2] == b"BM" and len(head) >= 30:
        file_size, _r, data_offset, _h, width, height, _p, bpp = struct.unpack("<IIIIiiHH", head[2:30])
        return {"format": "BMP", "width": width, "height": height, "bpp": bpp, "file_size": file_size}
    if head[:6] in (b"070701", b"070702"):
        return {"format": "cpio newc"}
    if head[:2] == b"#!":
        return {"format": "script", "interpreter": ascii_field(head[2:80].split(b"\n", 1)[0])}
    return None


UIMAGE_OS = {5: "Linux"}
UIMAGE_ARCH = {2: "ARM", 22: "AArch64"}
UIMAGE_TYPE = {1: "standalone", 2: "kernel", 3: "ramdisk", 4: "multi", 5: "firmware",
               6: "script", 8: "flat_dt"}
UIMAGE_COMP = {0: "none", 1: "gzip", 2: "bzip2", 3: "lzma", 4: "lzo", 5: "lz4", 6: "zstd"}


def _identify_uimage(head: bytes) -> Dict[str, Any]:
    _magic, _hcrc, stamp, size, load, entry, _dcrc, os_id, arch, itype, comp = \
        struct.unpack(">IIIIIIIBBBB", head[:32])
    info: Dict[str, Any] = {
        "format": "U-Boot legacy uImage",
        "name": ascii_field(head[32:64]),
        "os": UIMAGE_OS.get(os_id, os_id), "arch": UIMAGE_ARCH.get(arch, arch),
        "image_type": UIMAGE_TYPE.get(itype, itype),
        "compression": UIMAGE_COMP.get(comp, comp),
        "data_size": size, "load_address": f"0x{load:08x}", "entry_point": f"0x{entry:08x}",
        "created_utc": _dt.datetime.fromtimestamp(stamp, _dt.timezone.utc).isoformat(),
    }
    inner = identify_blob(head[64:]) if len(head) > 72 else None
    if inner:
        info["payload"] = inner
    return info


def identify_rk_header(sector: bytes, keystream: bytes) -> Optional[Dict[str, Any]]:
    """Recognise Rockchip boot-chain headers at the start of a sector."""
    if len(sector) < 64:
        return None
    if sector[:4] == RK_IDB_MAGIC or (len(keystream) >= 4 and
                                      bytes(a ^ b for a, b in zip(sector[:4], keystream)) == RK_IDB_MAGIC):
        plain = sector
        rc4 = sector[:4] != RK_IDB_MAGIC
        if rc4 and len(sector) >= 512:
            plain = bytes(a ^ b for a, b in zip(sector[:512], keystream))
        info: Dict[str, Any] = {"format": "Rockchip ID block (idbloader header)",
                                "header_rc4": rc4}
        if len(plain) >= 512:
            info["disable_rc4"] = struct.unpack("<I", plain[8:12])[0]
            info["init_offset_sectors"] = struct.unpack("<H", plain[12:14])[0]
            info["init_size_sectors"] = struct.unpack("<H", plain[506:508])[0]
            info["init_boot_size_sectors"] = struct.unpack("<H", plain[508:510])[0]
        return info
    if sector[:8] == b"LOADER  ":
        version, _r, addr, size, crc, hash_len = struct.unpack("<IIIIII", sector[8:32])
        return {"format": "Rockchip second-stage loader (uboot.img style)",
                "version": version, "load_address": f"0x{addr:08x}", "load_size": size,
                "crc32": f"0x{crc:08x}", "hash_len": hash_len}
    if sector[:8] == b"TOS     ":
        version, _r, addr, size, crc = struct.unpack("<IIIII", sector[8:28])
        return {"format": "Rockchip trust loader wrapper (TOS)", "version": version,
                "load_address": f"0x{addr:08x}", "load_size": size, "crc32": f"0x{crc:08x}"}
    if sector[:4] == b"BL3X":
        version, flags, size = struct.unpack("<III", sector[4:16])
        return {"format": "Rockchip trust image (BL3X)", "version_field": f"0x{version:08x}",
                "flags_field": f"0x{flags:08x}", "size_field": f"0x{size:08x}"}
    if sector[:4] in (b"RKNS", b"RKSS"):
        return {"format": "Rockchip newer boot header", "magic": sector[:4].decode()}
    if sector[:4] == b"RKFW":
        return {"format": "Rockchip RKFW update image"}
    if sector[:4] == b"RKAF":
        return {"format": "Rockchip RKAF update image"}
    if sector[:4] == b"PARM":
        length = struct.unpack("<I", sector[4:8])[0]
        return {"format": "Rockchip parameter block", "length": length,
                "text": sector[8:8 + min(length, 504)].decode("ascii", "replace").split("\0", 1)[0]}
    if sector[:4] == b"KRNL":
        return {"format": "Rockchip KRNL wrapped kernel/resource",
                "length": struct.unpack("<I", sector[4:8])[0]}
    if sector[:8] == b"RSCE\x00\x00\x00\x00" or sector[:4] == b"RSCE":
        return {"format": "Rockchip resource image (RSCE)"}
    return None


def _rc4(key: bytes, length: int) -> bytes:
    state = list(range(256))
    j = 0
    for i in range(256):
        j = (j + state[i] + key[i % len(key)]) & 255
        state[i], state[j] = state[j], state[i]
    out = bytearray()
    i = j = 0
    for _ in range(length):
        i = (i + 1) & 255
        j = (j + state[i]) & 255
        state[i], state[j] = state[j], state[i]
        out.append(state[(state[i] + state[j]) & 255])
    return bytes(out)


# ------------------------------------------------------------ region scans -----

class StringScanner:
    """Collect version-like strings from (offset, bytes) pairs.

    Input is re-buffered so that small reads (FAT clusters) cost little, and a
    match that runs into the end of a buffer is left for the next buffer, where
    the overlap holds it whole.  A gap in the offsets ends the buffer.
    """

    def __init__(self) -> None:
        self.found: Dict[str, Dict[str, Dict[str, Any]]] = {k: {} for k, _ in STRING_PATTERNS}

    def _scan(self, label: str, buffer: bytes, base: int, final: bool) -> None:
        for kind, pattern in STRING_PATTERNS:
            bucket = self.found[kind]
            for match in pattern.finditer(buffer):
                if match.end() == len(buffer) and not final:
                    continue
                text = match.group(0).decode("ascii", "replace")
                if text not in bucket and len(bucket) < MAX_STRINGS_PER_KIND:
                    bucket[text] = {"text": text, "where": label, "offset": base + match.start()}

    def scan_stream(self, label: str, stream) -> None:
        parts: List[bytes] = []
        held = 0
        base = 0
        expected = None
        for offset, data in stream:
            if expected is not None and offset != expected:
                self._scan(label, b"".join(parts), base, True)
                parts, held = [], 0
            if not parts:
                base = offset
            parts.append(data)
            held += len(data)
            expected = offset + len(data)
            if held >= CHUNK:
                buffer = b"".join(parts)
                self._scan(label, buffer, base, False)
                keep = buffer[-STRING_OVERLAP:]
                base += len(buffer) - len(keep)
                parts, held = [keep], len(keep)
        if parts:
            self._scan(label, b"".join(parts), base, True)

    def results(self) -> Dict[str, List[Dict[str, Any]]]:
        return {kind: list(values.values()) for kind, values in self.found.items() if values}


def with_offsets(stream) -> Iterator[Tuple[int, bytes]]:
    """Number the chunks of a file-relative byte stream from offset 0."""
    pos = 0
    for data in stream:
        yield pos, data
        pos += len(data)


def scan_region(img: Image, start: int, end: int, keystream: bytes, label: str,
                scanner: StringScanner, limit: int, merge_gap: int) -> Dict[str, Any]:
    """Summarise a byte range: non-empty spans, boot headers, version strings."""
    requested_end = end
    available_end = min(end, img.size)
    capped_end = min(available_end, start + limit)
    region: Dict[str, Any] = {
        "label": label, "start_lba": start // SECTOR, "end_lba_exclusive": end // SECTOR,
        "bytes": end - start, "spans": [], "signatures": [],
    }
    if requested_end > img.size:
        region["cut_off_by_image_end"] = True
    if capped_end < available_end:
        region["scan_limited_to_bytes"] = limit

    spans: List[List[int]] = []
    nonzero = 0
    erased = 0

    def stream():
        nonlocal nonzero, erased
        for offset, data in img.chunks(start, capped_end):
            if data.count(0) == len(data):
                continue
            for pos in range(0, len(data), SECTOR):
                sector = data[pos:pos + SECTOR]
                if sector == ZERO_SECTOR or not any(sector):
                    continue
                if sector == FF_SECTOR:
                    erased += len(sector)
                    continue
                nonzero += len(sector)
                sector_off = offset + pos
                if spans and sector_off - spans[-1][1] <= merge_gap:
                    spans[-1][1] = sector_off + len(sector)
                else:
                    spans.append([sector_off, sector_off + len(sector)])
                header = identify_rk_header(sector, keystream)
                if not header:
                    header = identify_blob(sector)
                    if header and header["format"] in ("script", "BMP", "gzip", "xz", "lz4 legacy",
                                                       "lz4 frame", "zstd", "cpio newc"):
                        header = None  # too weak or too noisy at arbitrary sector offsets
                if header:
                    region["signatures"].append(dict(header, lba=sector_off // SECTOR))
            yield offset, data

    scanner.scan_stream(label, stream())
    region["nonzero_bytes_sector_granular"] = nonzero
    region["erased_ff_bytes"] = erased
    if len(region["signatures"]) > 200:
        region["signatures_dropped"] = len(region["signatures"]) - 200
        region["signatures"] = region["signatures"][:200]
    for first, last in spans[:256]:
        region["spans"].append({
            "start_lba": first // SECTOR, "end_lba_exclusive": last // SECTOR,
            "bytes": last - first, "sha256": sha256_range(img, first, last),
        })
    if len(spans) > 256:
        region["spans_dropped"] = len(spans) - 256
    return region


# ------------------------------------------------------------------ report -----

TEXT_FILE_NAMES = {"boot.ini", "extlinux.conf", "boot.cmd", "cmdline.txt", "uenv.txt",
                   "config.txt", "armbianenv.txt", "boot.txt", "parameter", "parameter.txt"}
KERNEL_NAME = re.compile(r"(^|/)(image|zimage|uimage|vmlinu[xz][^/]*|kernel[^/]*|u-boot[^/]*|uboot[^/]*)$",
                         re.IGNORECASE)


def inspect_fat(img: Image, part: Dict[str, Any], sector_size: int, bpb: Dict[str, Any],
                scanner: StringScanner, args, notes: List[str]) -> Dict[str, Any]:
    start = part["start_lba"] * sector_size
    reader = FatReader(img, start, bpb, notes)
    files = reader.walk()
    hash_limit = args.hash_limit_mb * 1024 * 1024
    text_files = []
    for record in files:
        if record["dir"]:
            continue
        size = record["size"]
        head = b"".join(reader.read_file(record["first_cluster"], size, limit=4096))
        record["read_ok_head"] = len(head) == min(size, 4096)
        kind = identify_blob(head)
        if kind:
            record["identified"] = kind
        if size == 0:
            record["sha256"] = hashlib.sha256(b"").hexdigest()
            continue
        if size <= hash_limit:
            digest = hashlib.sha256()
            total = 0
            for data in reader.read_file(record["first_cluster"], size):
                digest.update(data)
                total += len(data)
            if total == size:
                record["sha256"] = digest.hexdigest()
            else:
                record["sha256"] = None
                record["read_short_bytes"] = size - total
                notes.append(f"{record['path']}: read {total} of {size} bytes "
                             "(truncated image or damaged FAT chain).")
        else:
            record["sha256"] = None
            notes.append(f"{record['path']}: not hashed, size exceeds --hash-limit-mb.")
        base = record["path"].rsplit("/", 1)[-1].lower()
        if KERNEL_NAME.search(record["path"]) or kind and kind["format"].startswith("arm64"):
            scanner.scan_stream(f"file:{record['path']}",
                                with_offsets(reader.read_file(record["first_cluster"], size)))
        if base in TEXT_FILE_NAMES and size <= 65536:
            text = b"".join(reader.read_file(record["first_cluster"], size))
            text_files.append({"path": record["path"], "size": size,
                               "text": text.decode("utf-8", "replace")})
    return {"files": files, "text_files": text_files, "listing_truncated": reader.truncated}


def build_regions(partitions: List[Dict[str, Any]], image_sectors: int,
                  table_end_lba: int) -> List[Tuple[str, int, int]]:
    """Return (label, start_lba, end_lba) for space outside all partitions.

    Sectors before table_end_lba hold the partition table and are not listed.
    """
    spans = sorted((p["start_lba"], p["start_lba"] + p["sectors"]) for p in partitions
                   if p["sectors"] > 0 and not _is_extended(p))
    regions: List[Tuple[str, int, int]] = []
    cursor = table_end_lba
    label = "reserved region before first partition"
    for first, last in spans:
        if first > cursor:
            regions.append((label, cursor, first))
        cursor = max(cursor, last)
        label = "gap between partitions"
    if image_sectors > cursor:
        regions.append(("space after last partition" if spans else
                        "whole image (no partition table)", cursor, image_sectors))
    return regions


def _is_extended(part: Dict[str, Any]) -> bool:
    return part.get("scheme") == "MBR" and int(part["type_id"], 16) in MBR_EXTENDED


def check_geometry(partitions: List[Dict[str, Any]], img: Image, sector_size: int,
                   notes: List[str]) -> None:
    ordered = sorted((p for p in partitions if not _is_extended(p)), key=lambda p: p["start_lba"])
    for part in partitions:
        end = (part["start_lba"] + part["sectors"]) * sector_size
        part["end_lba_inclusive"] = part["start_lba"] + part["sectors"] - 1
        part["bytes"] = part["sectors"] * sector_size
        if part["start_lba"] * sector_size >= img.size:
            # An entry only: the image holds none of its bytes (a partition the card's own data fills later).
            part["in_image"] = False
            notes.append(f"Partition {part['number']} starts at byte {part['start_lba'] * sector_size}, at or past "
                         f"the image end at {img.size}: an entry only, not in the image.")
        elif end > img.size:
            part["extends_past_image_end"] = True
            notes.append(f"Partition {part['number']} ends at byte {end}, past the "
                         f"image end at {img.size}: truncated image, wrong sector size, or a file system "
                         "smaller than its partition (see its file system's size).")
    for left, right in zip(ordered, ordered[1:]):
        if left["start_lba"] + left["sectors"] > right["start_lba"]:
            notes.append(f"Partitions {left['number']} and {right['number']} overlap.")


def inspect(image_path: str, args) -> Dict[str, Any]:
    img = Image(image_path)
    notes: List[str] = []
    undetermined: List[str] = []
    errors: List[Dict[str, str]] = []
    st = os.fstat(img.fd)
    report: Dict[str, Any] = {
        "tool": {"name": "inspect_image.py", "version": TOOL_VERSION},
        "generated_utc": _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds"),
        "image": {
            "path": image_path, "name": os.path.basename(image_path), "size_bytes": img.size,
            "size_sectors_512": img.size // SECTOR, "remainder_bytes": img.size % SECTOR,
            "mtime_utc": _dt.datetime.fromtimestamp(st.st_mtime, _dt.timezone.utc).isoformat(timespec="seconds"),
        },
        "notes": notes, "not_determined": undetermined, "errors": errors,
    }

    def guarded(name: str, func, *a, **k):
        try:
            return func(*a, **k)
        except Exception as exc:  # report and continue: odd input must not crash the tool
            errors.append({"section": name, "error": f"{type(exc).__name__}: {exc}"})
            undetermined.append(f"{name}: failed while parsing ({type(exc).__name__}).")
            return None

    try:
        if args.no_hash:
            report["image"]["sha256"] = None
            undetermined.append("Whole-image SHA-256: skipped by --no-hash.")
        else:
            report["image"]["sha256"] = guarded("image hash", sha256_range, img, 0, img.size)

        if img.size == 0:
            undetermined.append("Image is empty; nothing else can be determined.")
            return report
        if img.size % SECTOR:
            notes.append(f"Image size is not a multiple of 512 ({img.size % SECTOR} extra bytes): "
                         "possibly truncated.")

        head = img.read(0, 4096)
        whole = identify_rk_header(head[:SECTOR], b"")
        if whole and whole["format"] in ("Rockchip RKFW update image", "Rockchip RKAF update image"):
            report["whole_file_format"] = whole
            notes.append("File is a Rockchip update package, not a raw disk image; "
                         "partition findings below may not apply.")

        mbr = guarded("MBR", parse_mbr, img, notes) or {"present": False, "partitions": []}
        gpt = guarded("GPT", parse_gpt, img, notes) or {"present": False, "partitions": []}
        report["mbr"] = {k: v for k, v in mbr.items() if k != "partitions"}
        report["gpt"] = {k: v for k, v in gpt.items() if k != "partitions"}

        protective = any(p["type_id"] == "0xEE" for p in mbr["partitions"])
        if gpt["present"]:
            scheme = "GPT (protective MBR)" if protective else "GPT"
            partitions = gpt["partitions"]
            sector_size = gpt.get("sector_size", SECTOR)
            if mbr["present"] and not protective:
                notes.append("Both a non-protective MBR and a GPT are present (hybrid layout); "
                             "GPT entries are listed, MBR entries are in mbr_partitions.")
                report["mbr_partitions"] = mbr["partitions"]
        elif mbr["present"]:
            scheme = "MBR"
            partitions = mbr["partitions"]
            sector_size = SECTOR
        else:
            scheme = "none found"
            partitions = []
            sector_size = SECTOR
            undetermined.append("No valid MBR or GPT was found.")
        report["partition_scheme"] = scheme
        report["sector_size"] = {
            "bytes": sector_size,
            "basis": ("GPT header location" if gpt["present"] else
                      "assumed 512: an image file does not record the medium's sector size"),
        }
        check_geometry(partitions, img, sector_size, notes)

        scanner = StringScanner()
        keystream = _rc4(RK_RC4_KEY, 512)
        report["filesystem_at_offset_0"] = guarded("filesystem at offset 0", probe_filesystem, img, 0)
        limit = args.max_scan_mb * 1024 * 1024
        for part in partitions:
            offset = part["start_lba"] * sector_size
            if _is_extended(part) or part.get("in_image") is False:
                part["filesystem"] = None
                continue
            fs = guarded(f"partition {part['number']} filesystem", probe_filesystem, img, offset)
            part["filesystem"] = fs
            if fs and part.get("extends_past_image_end") and isinstance(fs.get("size_bytes"), int):
                # A file system smaller than its partition: whole in the image when it ends by the image end.
                part["filesystem_in_image"] = offset + fs["size_bytes"] <= img.size
            if fs is None:
                undetermined.append(f"Partition {part['number']}: no recognised filesystem magic "
                                    f"at LBA {part['start_lba']}.")
            elif fs["type"] in ("fat12", "fat16", "fat32"):
                listing = guarded(f"partition {part['number']} FAT listing", inspect_fat, img, part,
                                  sector_size, fs, scanner, args, notes)
                if listing:
                    part["fat"] = listing
                else:
                    undetermined.append(f"Partition {part['number']}: FAT listing failed.")
            elif fs["type"] == "exfat":
                undetermined.append(f"Partition {part['number']}: exFAT file listing is not implemented.")
            if fs and fs["type"] in ("btrfs", "ext2", "ext3", "ext4"):
                dirs = guarded(f"partition {part['number']} module directories", find_module_dirs,
                               img, offset, fs["type"])
                if dirs is not None:
                    part["module_dirs"] = dirs
            if fs is None or fs["type"] == "android-boot-image":
                # An unrecognised partition can hold raw loader or kernel data.
                end = min(offset + part["sectors"] * sector_size, img.size)
                region = guarded(f"partition {part['number']} raw scan", scan_region, img, offset, end,
                                 keystream, f"partition {part['number']} (raw)", scanner, limit,
                                 args.merge_gap_kb * 1024)
                if region:
                    part["raw_scan"] = region
            elif args.scan_all:
                end = min(offset + part["sectors"] * sector_size, img.size)
                guarded(f"partition {part['number']} string scan", scanner.scan_stream,
                        f"partition {part['number']} (full)", img.chunks(offset, end))
        report["partitions"] = partitions

        regions: List[Dict[str, Any]] = []
        image_sectors = (img.size + sector_size - 1) // sector_size
        table_end = 0
        if gpt["present"] and gpt.get("entries_lba") and gpt.get("entry_count") and gpt.get("entry_size"):
            table_end = gpt["entries_lba"] + (gpt["entry_count"] * gpt["entry_size"] + sector_size - 1) // sector_size
        elif mbr["present"]:
            table_end = 1
        report["partition_table_end_lba"] = table_end
        if sector_size != SECTOR:
            notes.append("Region and span LBAs are in 512-byte units; partition LBAs use the GPT sector size.")
        scale = sector_size // SECTOR
        for label, first, last in [(lab, a * scale, b * scale) for lab, a, b in
                                   build_regions(partitions, image_sectors, table_end)]:
            region = guarded(f"region {label}", scan_region, img, first * SECTOR, last * SECTOR,
                             keystream, label, scanner, limit, args.merge_gap_kb * 1024)
            if region:
                regions.append(region)
                if region.get("scan_limited_to_bytes"):
                    undetermined.append(f"{label}: only the first {args.max_scan_mb} MiB were scanned "
                                        "(raise --max-scan-mb to scan more).")
        report["regions_outside_partitions"] = regions
        report["strings"] = scanner.results()

        if not any(r.get("signatures") for r in regions):
            undetermined.append("No Rockchip loader signature was found outside partitions.")
        if "u-boot" not in report["strings"]:
            undetermined.append("No U-Boot version string in the scanned areas "
                                "(compressed payloads and non-FAT filesystems are not searched "
                                "unless --scan-all is given; compressed data is never searched).")
        if "linux" not in report["strings"]:
            undetermined.append("No Linux version string in the scanned areas (a compressed kernel "
                                "would not show one).")
        fs_types = {(p.get("filesystem") or {}).get("type") for p in partitions}
        if fs_types & {"ext2", "ext3", "ext4", "btrfs", "squashfs", "f2fs", "xfs", "erofs"}:
            undetermined.append("Files inside ext*, btrfs, squashfs and other non-FAT filesystems are "
                                "not listed by this tool, apart from lib/modules directory names on "
                                "ext* and btrfs.")
        if fs_types & {"squashfs", "f2fs", "xfs", "erofs"}:
            undetermined.append("lib/modules names were not read on squashfs, f2fs, xfs or erofs.")
        all_dirs = [d for p in partitions for d in (p.get("module_dirs") or [])]
        if all_dirs and not any(d["git_hashes"] for d in all_dirs):
            undetermined.append("Kernel git commit: no lib/modules name carries a -g<hash> suffix.")
    finally:
        img.close()
    return report


def render_markdown(report: Dict[str, Any]) -> str:
    image = report["image"]
    lines = [f"# Image inspection: {image['name']}", "",
             f"Generated {report['generated_utc']} by inspect_image.py v{report['tool']['version']}. "
             "This reports structures found in a file. It says nothing about whether the image "
             "boots on any device.", "",
             "## Image", "",
             f"- Path: `{image['path']}`",
             f"- Size: {image['size_bytes']} bytes ({human(image['size_bytes'])}), "
             f"{image['size_sectors_512']} 512-byte sectors",
             f"- SHA-256: `{image.get('sha256')}`"]
    if "partition_scheme" in report:
        sector = report.get("sector_size", {})
        lines += [f"- Partition scheme: {report['partition_scheme']}",
                  f"- Sector size: {sector.get('bytes')} ({sector.get('basis')})"]
    if report.get("whole_file_format"):
        lines.append(f"- Whole-file format: {report['whole_file_format']['format']}")
    mbr = report.get("mbr") or {}
    if mbr.get("present"):
        lines.append(f"- MBR disk signature: {mbr.get('disk_signature')}, "
                     f"non-zero bytes in boot code area: {mbr.get('bootcode_nonzero_bytes')}")
    gpt = report.get("gpt") or {}
    if gpt.get("present"):
        lines.append(f"- GPT: disk GUID {gpt.get('disk_guid')}, header CRC ok: {gpt.get('header_crc_ok')}, "
                     f"entries CRC ok: {gpt.get('entries_crc_ok')}, backup found: {gpt.get('backup_header_found')}")

    partitions = report.get("partitions") or []
    lines += ["", "## Partitions", ""]
    if partitions:
        lines += ["| # | Scheme | Boot | Type | Name | Start LBA | End LBA | Sectors | Size | Filesystem | Label |",
                  "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
        for part in partitions:
            fs = part.get("filesystem") or {}
            label = fs.get("label") or fs.get("volume_label") or ""
            lines.append(
                f"| {part['number']} | {part['scheme']} | {'yes' if part.get('bootable') else 'no'} "
                f"| {part['type_id']} {part['type_name']} | {part.get('name', '')} | {part['start_lba']} "
                f"| {part.get('end_lba_inclusive')} | {part['sectors']} | {human(part.get('bytes', 0))} "
                f"| {fs.get('type', 'not recognised')} | {label} |")
    else:
        lines.append("None found.")
    if report.get("filesystem_at_offset_0"):
        lines += ["", f"Filesystem magic at offset 0: {report['filesystem_at_offset_0'].get('type')}"]

    for part in partitions:
        fs = part.get("filesystem")
        if fs:
            lines += ["", f"### Partition {part['number']} filesystem details", "",
                      "```json", json.dumps({k: v for k, v in fs.items()}, indent=1), "```"]
        fat = part.get("fat")
        if fat:
            lines += ["", f"### Partition {part['number']} files", "",
                      "| Path | Size | Modified | SHA-256 | Identified |",
                      "| --- | --- | --- | --- | --- |"]
            for rec in fat["files"][:MD_FILE_LIMIT]:
                kind = rec.get("identified", {}).get("format", "") if not rec["dir"] else "directory"
                lines.append(f"| `{rec['path']}` | {rec['size']} | {rec.get('mtime') or ''} "
                             f"| {('`' + rec['sha256'] + '`') if rec.get('sha256') else ''} | {kind} |")
            if len(fat["files"]) > MD_FILE_LIMIT:
                lines += ["", f"{len(fat['files']) - MD_FILE_LIMIT} more entries are listed only in the JSON report."]
            for text in fat["text_files"]:
                lines += ["", f"`{text['path']}` verbatim:", "", "```text", text["text"].rstrip("\n"), "```"]

    module_rows = [(p["number"], d) for p in partitions for d in (p.get("module_dirs") or [])]
    if module_rows:
        lines += ["", "## Kernel module directories", ""]
        for number, item in module_rows:
            hashes = ", ".join(item["git_hashes"]) or "none"
            names = ", ".join(f"`{n}`" for n in item["kernel_releases"]) or "(empty)"
            lines.append(f"- Partition {number}, `{item['path']}`: {names}. Git hash in name: {hashes}.")

    lines += ["", "## Regions outside partitions", ""]
    regions = report.get("regions_outside_partitions") or []
    if not regions:
        lines.append("None scanned.")
    for region in regions:
        lines += [f"### {region['label']}: LBA {region['start_lba']} to {region['end_lba_exclusive'] - 1}", "",
                  f"Non-zero data: {region['nonzero_bytes_sector_granular']} bytes at sector granularity. "
                  f"All-0xFF sectors: {region['erased_ff_bytes']} bytes."]
        if region.get("cut_off_by_image_end"):
            lines.append("The image ends inside this region.")
        if region.get("scan_limited_to_bytes"):
            lines.append(f"Scan limited to the first {region['scan_limited_to_bytes']} bytes.")
        lines.append("")
        if region["spans"]:
            lines += ["| Start LBA | End LBA (excl.) | Bytes | SHA-256 |", "| --- | --- | --- | --- |"]
            for span in region["spans"]:
                lines.append(f"| {span['start_lba']} | {span['end_lba_exclusive']} | {span['bytes']} | `{span['sha256']}` |")
            if region.get("spans_dropped"):
                lines.append(f"| ... | {region['spans_dropped']} more spans not listed | | |")
            lines.append("")
        if region["signatures"]:
            lines.append("Signatures at sector starts:")
            lines.append("")
            for sig in region["signatures"]:
                detail = ", ".join(f"{k}={v}" for k, v in sig.items() if k not in ("format", "lba"))
                lines.append(f"- LBA {sig['lba']}: {sig['format']}" + (f" ({detail})" if detail else ""))
            lines.append("")

    lines += ["## Version strings", ""]
    strings = report.get("strings") or {}
    if strings:
        for kind, items in strings.items():
            lines += [f"**{kind}**", ""]
            for item in items[:MD_STRING_LIMIT]:
                lines.append(f"- `{item['text']}` ({item['where']}, offset {item['offset']})")
            if len(items) > MD_STRING_LIMIT:
                lines.append(f"- {len(items) - MD_STRING_LIMIT} more in the JSON report.")
            lines.append("")
    else:
        lines += ["None found in the scanned areas.", ""]

    lines += ["## Notes", ""]
    lines += [f"- {n}" for n in report.get("notes", [])] or ["None."]
    lines += ["", "## Not determined", ""]
    lines += [f"- {n}" for n in report.get("not_determined", [])] or ["Nothing recorded."]
    if report.get("errors"):
        lines += ["", "## Parser errors", ""]
        lines += [f"- {e['section']}: {e['error']}" for e in report["errors"]]
    return "\n".join(lines) + "\n"


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Read-only inspector for a disk image in a regular file.")
    parser.add_argument("image", help="regular image file (block and character devices are refused)")
    parser.add_argument("--out-dir", required=True, help="directory for the reports; not the image's directory")
    parser.add_argument("--max-scan-mb", type=int, default=512,
                        help="limit for each region or raw partition scan (default 512)")
    parser.add_argument("--hash-limit-mb", type=int, default=256,
                        help="hash FAT files up to this size (default 256)")
    parser.add_argument("--merge-gap-kb", type=int, default=64,
                        help="merge non-empty spans separated by at most this many KiB (default 64)")
    parser.add_argument("--no-hash", action="store_true", help="skip the whole-image SHA-256")
    parser.add_argument("--scan-all", action="store_true",
                        help="also search raw bytes of recognised filesystems for version strings")
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    try:
        image_path = check_image_path(args.image)
        out_dir = check_out_dir(args.out_dir, image_path)
        report = inspect(image_path, args)
    except Refusal as exc:
        print(f"inspect_image: {exc}", file=sys.stderr)
        return 2
    except OSError as exc:
        print(f"inspect_image: cannot read {args.image}: {exc}", file=sys.stderr)
        return 2

    stem = re.sub(r"[^A-Za-z0-9._-]+", "_", os.path.basename(image_path)) or "image"
    try:
        os.makedirs(out_dir, exist_ok=True)
        json_path = os.path.join(out_dir, f"{stem}.inspect.json")
        md_path = os.path.join(out_dir, f"{stem}.inspect.md")
        with open(json_path, "w", encoding="utf-8") as handle:
            json.dump(report, handle, indent=2, ensure_ascii=False)
            handle.write("\n")
        with open(md_path, "w", encoding="utf-8") as handle:
            handle.write(render_markdown(report))
    except OSError as exc:
        print(f"inspect_image: cannot write reports: {exc}", file=sys.stderr)
        return 3
    print(f"Wrote {md_path}")
    print(f"Wrote {json_path}")
    if report["errors"]:
        print(f"{len(report['errors'])} section(s) failed while parsing; see the report.", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
