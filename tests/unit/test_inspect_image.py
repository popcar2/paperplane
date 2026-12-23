#!/usr/bin/env python3
"""Host-side tests for tools/inspect_image.py using synthetic images only.

Run with: python3 -I tests/unit/test_inspect_image.py
"""
import hashlib
import importlib.util
import json
import os
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
import uuid
import zlib
from unittest import mock

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TOOL = os.path.join(ROOT, "tools", "inspect_image.py")

_spec = importlib.util.spec_from_file_location("inspect_image", TOOL)
ii = importlib.util.module_from_spec(_spec)
sys.modules["inspect_image"] = ii
_spec.loader.exec_module(ii)

SECTOR = 512
BOOT_INI = b'odroidgoa-uboot-config\nsetenv bootargs "root=/dev/mmcblk0p2"\nbooti a b c\n'


# --------------------------------------------------------- image builders ---

def lfn_entries(name, short):
    checksum = 0
    for byte in short:
        checksum = (((checksum & 1) << 7) + (checksum >> 1) + byte) & 0xFF
    units = name.encode("utf-16-le") + b"\0\0"
    units += b"\xff" * (26 - len(units) % 26 if len(units) % 26 else 0)
    chunks = [units[i:i + 26] for i in range(0, len(units), 26)]
    entries = []
    for seq, part in reversed(list(enumerate(chunks, start=1))):
        flag = 0x40 if seq == len(chunks) else 0
        entries.append(bytes([seq | flag]) + part[:10] + bytes([0x0F, 0, checksum]) +
                       part[10:22] + b"\0\0" + part[22:26])
    return b"".join(entries)


def dir_entry(short, attr, cluster, size):
    return short + bytes([attr]) + bytes(8) + struct.pack("<H", cluster >> 16) + \
        struct.pack("<HH", 0x6000, 0x5A21) + struct.pack("<HI", cluster & 0xFFFF, size)


def build_fat16(files):
    """Build a FAT16 volume. files: list of (lfn or None, short11, bytes, subfiles)."""
    total_sectors = 8400
    reserved, fats, fat_sectors, root_entries = 4, 2, 40, 512
    root_sectors = root_entries * 32 // SECTOR
    data_start = reserved + fats * fat_sectors + root_sectors
    data = bytearray(total_sectors * SECTOR)
    fat = bytearray(fat_sectors * SECTOR)
    struct.pack_into("<HH", fat, 0, 0xFFF8, 0xFFFF)
    next_cluster = [2]

    def store(content):
        first = next_cluster[0]
        count = max(1, (len(content) + SECTOR - 1) // SECTOR)
        for i in range(count):
            value = 0xFFFF if i == count - 1 else first + i + 1
            struct.pack_into("<H", fat, (first + i) * 2, value)
        offset = (data_start + first - 2) * SECTOR
        data[offset:offset + len(content)] = content
        next_cluster[0] = first + count
        return first

    def directory(entries):
        out = b""
        for lfn, short, content, children in entries:
            if lfn:
                out += lfn_entries(lfn, short)
            if children is not None:
                cluster = store(directory(children))
                out += dir_entry(short, 0x10, cluster, 0)
            else:
                cluster = store(content)
                out += dir_entry(short, 0x20, cluster, len(content))
        return out

    root = directory(files)
    root_off = (reserved + fats * fat_sectors) * SECTOR
    root = dir_entry(b"BOOT       ", 0x08, 0, 0) + root
    data[root_off:root_off + len(root)] = root
    for index in range(fats):
        off = (reserved + index * fat_sectors) * SECTOR
        data[off:off + len(fat)] = fat
    head = bytearray(SECTOR)
    head[0:3] = b"\xeb\x3c\x90"
    head[3:11] = b"mkfs.fat"
    struct.pack_into("<HBHBHHBH", head, 11, SECTOR, 1, reserved, fats, root_entries,
                     total_sectors, 0xF8, fat_sectors)
    head[39:43] = struct.pack("<I", 0x12345678)
    head[43:54] = b"BOOT       "
    head[510:512] = b"\x55\xaa"
    data[0:SECTOR] = head
    return bytes(data)


def fake_kernel():
    head = bytearray(128)
    head[8:24] = struct.pack("<QQ", 0x80000, 0x1000000)
    head[56:60] = b"ARM\x64"
    return bytes(head) + b"\0" * 400 + \
        b"Linux version 4.4.189 (test@host) (gcc 6.3.1) #1 SMP Wed Sep 2 2026\0" + b"\0" * 2000


def fake_uinitrd():
    payload = b"\x1f\x8b\x08\0" + b"\0" * 100
    head = struct.pack(">IIIIIIIBBBB", 0x27051956, 0, 1788325126, len(payload), 0, 0, 0, 5, 22, 3, 0)
    return head + b"uInitrd".ljust(32, b"\0") + payload


def ext4_superblock(label=b"rootfs"):
    sb = bytearray(1024)
    struct.pack_into("<I", sb, 4, 1024)
    struct.pack_into("<I", sb, 20, 1)      # first data block
    struct.pack_into("<I", sb, 24, 0)      # 1 KiB blocks
    struct.pack_into("<I", sb, 40, 32)     # inodes per group
    sb[56:58] = b"\x53\xef"
    struct.pack_into("<H", sb, 88, 128)    # inode size
    struct.pack_into("<III", sb, 92, 0x4, 0x42, 0x1)
    sb[104:120] = uuid.UUID(int=1).bytes
    sb[120:120 + len(label)] = label
    return bytes(sb)


def ext_dirent(inode, name, ftype, rec_len=None):
    encoded = name.encode()
    length = rec_len or ((8 + len(encoded) + 3) & ~3)
    return struct.pack("<IHBB", inode, length, len(encoded), ftype) + encoded + bytes(length - 8 - len(encoded))


def ext_dir_block(entries):
    """entries: list of (inode, name). The last record fills the 1 KiB block."""
    out = b""
    for index, (inode, name) in enumerate(entries):
        if index == len(entries) - 1:
            out += ext_dirent(inode, name, 2, 1024 - len(out))
        else:
            out += ext_dirent(inode, name, 2)
    return out


def ext_inode(block, use_extents=True):
    raw = bytearray(128)
    struct.pack_into("<H", raw, 0, 0x41ED)
    struct.pack_into("<I", raw, 4, 1024)
    if use_extents:
        struct.pack_into("<I", raw, 32, 0x80000)
        struct.pack_into("<HHHHI", raw, 40, 0xF30A, 1, 4, 0, 0)
        struct.pack_into("<IHHI", raw, 52, 0, 1, 0, block)
    else:
        struct.pack_into("<I", raw, 40, block)
    return bytes(raw)


def build_ext4_volume(size_bytes, release="4.4.140-rockchip", label=b"rootfs", use_extents=True):
    volume = bytearray(size_bytes)
    volume[1024:2048] = ext4_superblock(label)
    desc = bytearray(32)
    struct.pack_into("<I", desc, 8, 5)     # inode table at block 5
    volume[2048:2080] = desc
    # root (inode 2) -> lib (11) -> modules (12) -> <release> (13)
    layout = {2: (20, [(2, "."), (2, ".."), (11, "lib")]),
              11: (21, [(11, "."), (2, ".."), (12, "modules")]),
              12: (22, [(12, "."), (11, ".."), (13, release)]),
              13: (23, [(13, "."), (12, "..")])}
    for inode, (block, entries) in layout.items():
        volume[5 * 1024 + (inode - 1) * 128:5 * 1024 + inode * 128] = ext_inode(block, use_extents)
        volume[block * 1024:(block + 1) * 1024] = ext_dir_block(entries)
    return bytes(volume)


def btrfs_leaf(items, nodesize=4096):
    node = bytearray(nodesize)
    struct.pack_into("<I", node, 0x60, len(items))
    node[0x64] = 0
    data_end = nodesize - 0x65
    for index, (obj, ktype, offset, data) in enumerate(items):
        data_end -= len(data)
        struct.pack_into("<QBQII", node, 0x65 + index * 25, obj, ktype, offset, data_end, len(data))
        node[0x65 + data_end:0x65 + data_end + len(data)] = data
    return bytes(node)


def btrfs_internal(children, nodesize=4096):
    """children: list of (first objectid, logical address)."""
    node = bytearray(nodesize)
    struct.pack_into("<I", node, 0x60, len(children))
    node[0x64] = 1
    for index, (obj, logical) in enumerate(children):
        struct.pack_into("<QBQQQ", node, 0x65 + index * 33, obj, 0, 0, logical, 1)
    return bytes(node)


def btrfs_dir_item(child, name):
    encoded = name.encode()
    return struct.pack("<QBQ", child, 1, 0) + struct.pack("<QHHB", 1, 0, len(encoded), 2) + encoded


def build_btrfs_volume(size_bytes, release="4.4.189-gabc1234", label=b"ROOTFS"):
    """A superblock plus just enough tree for /usr/lib/modules/<release>."""
    logical_base = 0x1000000
    physical_base = 0x20000
    volume = bytearray(size_bytes)
    sb = bytearray(4096)
    sb[0x20:0x30] = uuid.UUID(int=2).bytes
    sb[0x40:0x48] = b"_BHRfS_M"
    struct.pack_into("<QQ", sb, 0x50, logical_base + 0x1000, logical_base)
    struct.pack_into("<QQ", sb, 0x70, 1 << 30, 1 << 20)
    struct.pack_into("<II", sb, 0x90, 4096, 4096)
    chunk = struct.pack("<QQQQIIIHH", 0x80000, 3, 0x10000, 2, 4096, 4096, 4096, 1, 1) + \
        struct.pack("<QQ", 1, physical_base) + bytes(16)
    array = struct.pack("<QBQ", 256, 228, logical_base) + chunk
    struct.pack_into("<I", sb, 0xA0, len(array))
    sb[0x32B:0x32B + len(array)] = array
    sb[0x12B:0x12B + len(label)] = label
    volume[0x10000:0x10000 + len(sb)] = sb
    root_item = bytearray(239)
    struct.pack_into("<Q", root_item, 176, logical_base + 0x2000)
    nodes = [
        btrfs_leaf([]),                                       # chunk tree
        btrfs_leaf([(5, 132, 0, bytes(root_item))]),          # root tree
        btrfs_internal([(256, logical_base + 0x3000), (258, logical_base + 0x4000)]),
        btrfs_leaf([(256, 96, 2, btrfs_dir_item(257, "usr")), (257, 96, 2, btrfs_dir_item(258, "lib"))]),
        btrfs_leaf([(258, 96, 2, btrfs_dir_item(259, "modules")), (259, 96, 2, btrfs_dir_item(260, release))]),
    ]
    for index, node in enumerate(nodes):
        volume[physical_base + index * 0x1000:physical_base + (index + 1) * 0x1000] = node
    return bytes(volume)


def squashfs_superblock():
    sb = bytearray(96)
    sb[:4] = b"hsqs"
    struct.pack_into("<III", sb, 4, 7, 0, 131072)
    struct.pack_into("<H", sb, 20, 4)
    struct.pack_into("<HH", sb, 28, 4, 0)
    struct.pack_into("<Q", sb, 40, 4096)
    return bytes(sb)


def rc4_idblock():
    plain = bytearray(512)
    plain[:4] = struct.pack("<I", 0x0FF0AA55)
    plain[8:12] = struct.pack("<I", 1)
    plain[12:14] = struct.pack("<H", 4)
    plain[506:510] = struct.pack("<HH", 20, 1044)
    stream = ii._rc4(ii.RK_RC4_KEY, 512)
    return bytes(a ^ b for a, b in zip(plain, stream))


def loader_image():
    out = bytearray(4096)
    out[:8] = b"LOADER  "
    struct.pack_into("<IIIIII", out, 8, 0, 0, 0x00200000, 2048, 0xABCD, 32)
    text = b"U-Boot 2017.09-gtest (Sep 02 2026 - 00:51:59 -0400)\0"
    out[1024:1024 + len(text)] = text
    return bytes(out)


def trust_image():
    out = bytearray(1024)
    out[:4] = b"BL3X"
    struct.pack_into("<III", out, 4, 0x100, 0x33, 0x300EC)
    return bytes(out)


def mbr(entries):
    sector = bytearray(SECTOR)
    sector[440:444] = struct.pack("<I", 0xCAFEF00D)
    for index, (boot, ptype, start, count) in enumerate(entries):
        raw = bytes([boot, 0, 0, 0, ptype, 0, 0, 0]) + struct.pack("<II", start, count)
        sector[446 + index * 16:446 + (index + 1) * 16] = raw
    sector[510:512] = b"\x55\xaa"
    return bytes(sector)


def standard_files():
    return [
        (None, b"BOOT    INI", BOOT_INI, None),
        (None, b"IMAGE      ", fake_kernel(), None),
        ("rk3326-test-linux.dtb", b"RK3326~1DTB",
         struct.pack(">IIIIII", 0xD00DFEED, 256, 56, 200, 40, 17) + bytes(250), None),
        (None, b"UINITRD    ", fake_uinitrd(), None),
        (None, b"SUBDIR     ", None, [("a long inner file.txt", b"ALONGI~1TXT", b"hello\n", None)]),
    ]


def build_mbr_image(path):
    """Rockchip-like layout: loaders in reserved space, then four partitions."""
    p1, p1_n = 4096, 8400
    p2, p2_n = p1 + p1_n, 2048
    p3, p3_n = p2 + p2_n, 2048
    p4, p4_n = p3 + p3_n, 128
    total = p4 + p4_n + 2048
    with open(path, "wb") as handle:
        handle.truncate(total * SECTOR)

        def put(lba, data):
            handle.seek(lba * SECTOR)
            handle.write(data)

        put(0, mbr([(0x80, 0x0C, p1, p1_n), (0, 0x83, p2, p2_n), (0, 0x83, p3, p3_n), (0, 0x83, p4, p4_n)]))
        put(64, rc4_idblock())
        put(1024, loader_image())
        put(1536, loader_image())
        put(2048, trust_image())
        put(p1, build_fat16(standard_files()))
        put(p2, build_ext4_volume(p2_n * SECTOR))
        put(p3, build_btrfs_volume(p3_n * SECTOR))
        put(p4, squashfs_superblock())
    return p1, p2, p3, p4, total


def build_gpt_image(path):
    total = 8192
    first, last = 2048, 4095
    second_first, second_last = 4096, 6143
    entries = bytearray(128 * 128)
    type_guid = uuid.UUID("EBD0A0A2-B9E5-4433-87C0-68B6B72699C7").bytes_le
    uniq = uuid.UUID(int=7).bytes_le
    entries[0:16] = type_guid
    entries[16:32] = uniq
    struct.pack_into("<QQQ", entries, 32, first, last, 4)
    entries[56:56 + 8] = "data".encode("utf-16-le")
    entries[128:144] = uuid.UUID("0FC63DAF-8483-4772-8E79-3D69D8477DE4").bytes_le
    entries[144:160] = uuid.UUID(int=8).bytes_le
    struct.pack_into("<QQQ", entries, 128 + 32, second_first, second_last, 0)
    entries[128 + 56:128 + 56 + 12] = "rootfs".encode("utf-16-le")
    entries_crc = zlib.crc32(bytes(entries)) & 0xFFFFFFFF

    def header(current, backup, entries_lba):
        raw = bytearray(92)
        raw[:8] = b"EFI PART"
        struct.pack_into("<III", raw, 8, 0x00010000, 92, 0)
        struct.pack_into("<QQQQ", raw, 24, current, backup, 34, total - 34)
        raw[56:72] = uuid.UUID(int=9).bytes_le
        struct.pack_into("<QIII", raw, 72, entries_lba, 128, 128, entries_crc)
        struct.pack_into("<I", raw, 16, zlib.crc32(bytes(raw)) & 0xFFFFFFFF)
        return bytes(raw)

    exfat = bytearray(SECTOR)
    exfat[0:3] = b"\xeb\x76\x90"
    exfat[3:11] = b"EXFAT   "
    struct.pack_into("<Q", exfat, 72, 2048)
    exfat[108:110] = bytes([9, 3])
    exfat[510:512] = b"\x55\xaa"
    with open(path, "wb") as handle:
        handle.truncate(total * SECTOR)
        handle.seek(0)
        handle.write(mbr([(0, 0xEE, 1, total - 1)]))
        handle.seek(SECTOR)
        handle.write(header(1, total - 1, 2))
        handle.seek(2 * SECTOR)
        handle.write(bytes(entries))
        handle.seek((total - 1) * SECTOR)
        handle.write(header(total - 1, 1, total - 33))
        handle.seek(first * SECTOR)
        handle.write(bytes(exfat))
        handle.seek(second_first * SECTOR)
        handle.write(build_ext4_volume((second_last - second_first + 1) * SECTOR,
                                       release="5.10.0", label=b"gptroot", use_extents=False))


# ------------------------------------------------------------------ tests ---

class ToolCase(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = self._tmp.name
        self.in_dir = os.path.join(self.tmp, "input")
        self.out_dir = os.path.join(self.tmp, "reports")
        os.mkdir(self.in_dir)

    def tearDown(self):
        self._tmp.cleanup()

    def image(self, name="test.img"):
        return os.path.join(self.in_dir, name)

    def run_tool(self, image, *extra, out_dir=None):
        return subprocess.run(
            [sys.executable, "-I", TOOL, image, "--out-dir", out_dir or self.out_dir, *extra],
            capture_output=True, text=True, timeout=120)

    def report(self, image):
        result = self.run_tool(image)
        self.assertEqual(result.returncode, 0, result.stderr)
        name = os.path.basename(image)
        with open(os.path.join(self.out_dir, f"{name}.inspect.json"), encoding="utf-8") as handle:
            return json.load(handle)


class ShortNames(unittest.TestCase):
    def test_the_lower_case_flags(self):
        for flags, name in ((0x00, "README.TXT"), (0x08, "readme.TXT"), (0x10, "README.txt"), (0x18, "readme.txt")):
            self.assertEqual(ii._short_name(b"README  TXT" + bytes([0x20, flags]) + bytes(19)), name)


class Refusals(ToolCase):
    def assertRefused(self, path, wording="refus"):
        result = self.run_tool(path)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(wording, result.stderr)
        self.assertFalse(os.path.exists(self.out_dir), "no report may be written on refusal")

    def test_character_device_refused(self):
        self.assertRefused("/dev/null")
        self.assertRefused("/dev/zero")

    def test_block_device_refused_before_open(self):
        # No real block device is touched: stat reports one, and open must not run.
        path = self.image()
        with open(path, "wb") as handle:
            handle.write(b"x")
        fake = os.stat_result((stat.S_IFBLK | 0o600, 1, 1, 1, 0, 0, 0, 0, 0, 0))
        with mock.patch.object(ii.os, "stat", return_value=fake), \
                mock.patch.object(ii.os, "open", side_effect=AssertionError("opened")):
            with self.assertRaises(ii.Refusal):
                ii.check_image_path(path)

    def test_character_device_refused_before_open(self):
        path = self.image()
        with open(path, "wb") as handle:
            handle.write(b"x")
        fake = os.stat_result((stat.S_IFCHR | 0o600, 1, 1, 1, 0, 0, 0, 0, 0, 0))
        with mock.patch.object(ii.os, "stat", return_value=fake), \
                mock.patch.object(ii.os, "open", side_effect=AssertionError("opened")):
            with self.assertRaises(ii.Refusal):
                ii.check_image_path(path)

    def test_dev_prefix_refused_without_stat(self):
        with mock.patch.object(ii.os, "stat", side_effect=AssertionError("stat called")):
            with self.assertRaises(ii.Refusal):
                ii.check_image_path("/dev/rdisk99")

    def test_symlink_to_device_refused(self):
        link = os.path.join(self.in_dir, "link.img")
        os.symlink("/dev/null", link)
        self.assertRefused(link)

    def test_directory_refused(self):
        self.assertRefused(self.in_dir)

    def test_fifo_refused(self):
        fifo = self.image("pipe.img")
        os.mkfifo(fifo)
        self.assertRefused(fifo)

    def test_missing_refused(self):
        self.assertRefused(self.image("absent.img"), wording="cannot stat")

    def test_output_beside_input_refused(self):
        path = self.image()
        with open(path, "wb") as handle:
            handle.write(bytes(4096))
        result = self.run_tool(path, out_dir=self.in_dir)
        self.assertEqual(result.returncode, 2)
        self.assertIn("beside", result.stderr)
        self.assertEqual(os.listdir(self.in_dir), ["test.img"])

    def test_output_beside_input_via_relative_path_refused(self):
        path = self.image()
        with open(path, "wb") as handle:
            handle.write(bytes(4096))
        sneaky = os.path.join(self.in_dir, "..", "input")
        result = self.run_tool(path, out_dir=sneaky)
        self.assertEqual(result.returncode, 2)


class MbrLayout(ToolCase):
    def setUp(self):
        super().setUp()
        self.path = self.image()
        self.p1, self.p2, self.p3, self.p4, self.total = build_mbr_image(self.path)
        self.r = self.report(self.path)

    def test_image_facts(self):
        self.assertEqual(self.r["image"]["size_sectors_512"], self.total)
        with open(self.path, "rb") as handle:
            self.assertEqual(self.r["image"]["sha256"], hashlib.sha256(handle.read()).hexdigest())
        self.assertEqual(self.r["partition_scheme"], "MBR")
        self.assertEqual(self.r["mbr"]["disk_signature"], "0xCAFEF00D")

    def test_partitions_and_filesystems(self):
        parts = self.r["partitions"]
        self.assertEqual([p["start_lba"] for p in parts], [self.p1, self.p2, self.p3, self.p4])
        self.assertTrue(parts[0]["bootable"])
        self.assertEqual(parts[0]["filesystem"]["type"], "fat16")
        self.assertEqual(parts[1]["filesystem"]["type"], "ext4")
        self.assertEqual(parts[1]["filesystem"]["label"], "rootfs")
        self.assertEqual(parts[2]["filesystem"]["type"], "btrfs")
        self.assertEqual(parts[2]["filesystem"]["label"], "ROOTFS")
        self.assertEqual(parts[3]["filesystem"]["type"], "squashfs")
        self.assertEqual(parts[3]["filesystem"]["compression"], "xz")

    def test_fat_listing(self):
        fat = self.r["partitions"][0]["fat"]
        files = {f["path"]: f for f in fat["files"]}
        self.assertIn("/rk3326-test-linux.dtb", files)
        self.assertIn("/SUBDIR/a long inner file.txt", files)
        self.assertTrue(files["/SUBDIR"]["dir"])
        self.assertEqual(files["/BOOT.INI"]["sha256"], hashlib.sha256(BOOT_INI).hexdigest())
        self.assertEqual(files["/SUBDIR/a long inner file.txt"]["sha256"],
                         hashlib.sha256(b"hello\n").hexdigest())
        self.assertEqual(files["/IMAGE"]["identified"]["format"], "arm64 Linux Image (uncompressed)")
        self.assertEqual(files["/rk3326-test-linux.dtb"]["identified"]["fdt_totalsize"], 256)
        uinitrd = files["/UINITRD"]["identified"]
        self.assertEqual(uinitrd["image_type"], "ramdisk")
        self.assertEqual(uinitrd["payload"]["format"], "gzip")
        texts = {t["path"]: t["text"] for t in fat["text_files"]}
        self.assertEqual(texts["/BOOT.INI"], BOOT_INI.decode())

    def test_reserved_region(self):
        region = self.r["regions_outside_partitions"][0]
        self.assertEqual(region["start_lba"], 1)
        self.assertEqual(region["end_lba_exclusive"], self.p1)
        by_lba = {s["lba"]: s for s in region["signatures"]}
        self.assertTrue(by_lba[64]["header_rc4"])
        self.assertEqual(by_lba[64]["init_offset_sectors"], 4)
        self.assertEqual(by_lba[1024]["load_address"], "0x00200000")
        self.assertIn(1536, by_lba)
        self.assertIn("BL3X", by_lba[2048]["format"])
        spans = region["spans"]
        self.assertEqual(spans[0]["start_lba"], 64)
        self.assertTrue(all(len(s["sha256"]) == 64 for s in spans))

    def test_version_strings_with_real_offsets(self):
        uboot = self.r["strings"]["u-boot"][0]
        self.assertIn("U-Boot 2017.09-gtest", uboot["text"])
        self.assertEqual(uboot["offset"], 1024 * SECTOR + 1024)
        linux = self.r["strings"]["linux"][0]
        self.assertTrue(linux["text"].startswith("Linux version 4.4.189"))
        self.assertEqual(linux["where"], "file:/IMAGE")
        self.assertEqual(linux["offset"], 528)

    def test_module_directories(self):
        ext = self.r["partitions"][1]["module_dirs"]
        self.assertEqual(ext[0]["path"], "/lib/modules")
        self.assertEqual(ext[0]["kernel_releases"], ["4.4.140-rockchip"])
        self.assertEqual(ext[0]["git_hashes"], [])
        btrfs = self.r["partitions"][2]["module_dirs"]
        self.assertEqual(btrfs[0]["path"], "/usr/lib/modules")
        self.assertEqual(btrfs[0]["kernel_releases"], ["4.4.189-gabc1234"])
        self.assertEqual(btrfs[0]["git_hashes"], ["abc1234"])

    def test_markdown_written(self):
        with open(os.path.join(self.out_dir, "test.img.inspect.md"), encoding="utf-8") as handle:
            text = handle.read()
        self.assertIn("## Partitions", text)
        self.assertIn("LBA 64: Rockchip ID block", text)
        self.assertIn("## Not determined", text)

    def test_input_untouched_and_read_only_accepted(self):
        before = os.stat(self.path)
        os.chmod(self.path, 0o444)
        self.report(self.path)
        after = os.stat(self.path)
        self.assertEqual(before.st_size, after.st_size)
        self.assertEqual(before.st_mtime_ns, after.st_mtime_ns)
        self.assertEqual(sorted(os.listdir(self.in_dir)), ["test.img"])


class GptLayout(ToolCase):
    def test_gpt(self):
        path = self.image("gpt.img")
        build_gpt_image(path)
        report = self.report(path)
        self.assertEqual(report["partition_scheme"], "GPT (protective MBR)")
        self.assertTrue(report["gpt"]["header_crc_ok"])
        self.assertTrue(report["gpt"]["entries_crc_ok"])
        self.assertTrue(report["gpt"]["backup_header_found"])
        first, second = report["partitions"]
        self.assertEqual(first["name"], "data")
        self.assertEqual(first["start_lba"], 2048)
        self.assertEqual(first["filesystem"]["type"], "exfat")
        self.assertEqual(second["filesystem"]["label"], "gptroot")
        self.assertEqual(second["module_dirs"][0]["kernel_releases"], ["5.10.0"])
        self.assertTrue(any("exFAT file listing is not implemented" in n for n in report["not_determined"]))
        self.assertEqual(report["regions_outside_partitions"][0]["start_lba"], 34)

    def test_corrupt_gpt_crc_is_reported(self):
        path = self.image("bad.img")
        build_gpt_image(path)
        with open(path, "r+b") as handle:
            handle.seek(2 * SECTOR + 41)
            handle.write(b"\x0e")
        report = self.report(path)
        self.assertFalse(report["gpt"]["entries_crc_ok"])


class OddInput(ToolCase):
    def test_damaged_btrfs_tree_is_reported_not_fatal(self):
        path = self.image()
        _p1, _p2, p3, _p4, _total = build_mbr_image(path)
        with open(path, "r+b") as handle:
            handle.seek(p3 * SECTOR + 0x10000 + 0x50)   # root tree pointer
            handle.write(struct.pack("<Q", 0xDEAD0000))
        report = self.report(path)
        self.assertEqual(report["partitions"][2]["filesystem"]["type"], "btrfs")
        self.assertNotIn("module_dirs", report["partitions"][2])
        self.assertTrue(any("module directories" in e["section"] for e in report["errors"]))

    def test_empty(self):
        path = self.image("empty.img")
        open(path, "wb").close()
        report = self.report(path)
        self.assertTrue(any("empty" in n for n in report["not_determined"]))

    def test_shorter_than_a_sector(self):
        path = self.image("tiny.img")
        with open(path, "wb") as handle:
            handle.write(b"\x55" * 100)
        report = self.report(path)
        self.assertEqual(report["partition_scheme"], "none found")
        self.assertEqual(report["errors"], [])

    def test_random_bytes(self):
        path = self.image("random.img")
        with open(path, "wb") as handle:
            handle.write(os.urandom(2 * 1024 * 1024))
        report = self.report(path)
        self.assertEqual(report["errors"], [])
        self.assertTrue(any("No valid MBR or GPT" in n for n in report["not_determined"]))

    def test_truncated_inside_partition(self):
        path = self.image()
        p1, p2, _p3, _p4, _total = build_mbr_image(path)
        with open(path, "r+b") as handle:
            handle.truncate((p1 + 100) * SECTOR)
        report = self.report(path)
        self.assertEqual(report["errors"], [])
        self.assertTrue(report["partitions"][0]["extends_past_image_end"])
        self.assertTrue(any("past the image end" in n for n in report["notes"]))
        self.assertIsNone(report["partitions"][1]["filesystem"])

    def test_truncated_inside_reserved_area(self):
        path = self.image()
        build_mbr_image(path)
        with open(path, "r+b") as handle:
            handle.truncate(65 * SECTOR + 17)
        report = self.report(path)
        self.assertEqual(report["errors"], [])
        self.assertTrue(report["regions_outside_partitions"][0]["cut_off_by_image_end"])
        self.assertTrue(any("not a multiple of 512" in n for n in report["notes"]))

    def test_fat_chain_loop(self):
        path = self.image()
        p1, *_ = build_mbr_image(path)
        fat_off = (p1 + 4) * SECTOR
        with open(path, "r+b") as handle:
            for fat in (0, 1):
                # /IMAGE starts at cluster 3 and spans several: make cluster 4 point back.
                handle.seek(fat_off + fat * 40 * SECTOR + 4 * 2)
                handle.write(struct.pack("<H", 3))
        report = self.report(path)
        self.assertEqual(report["errors"], [])
        self.assertTrue(any("loop" in n for n in report["notes"]))

    def test_overlapping_partitions_reported(self):
        path = self.image()
        with open(path, "wb") as handle:
            handle.truncate(4096 * SECTOR)
            handle.write(mbr([(0, 0x83, 2048, 1024), (0, 0x83, 2500, 1024)]))
        report = self.report(path)
        self.assertTrue(any("overlap" in n for n in report["notes"]))

    def test_cyclic_extended_chain_terminates(self):
        path = self.image()
        with open(path, "wb") as handle:
            handle.truncate(8192 * SECTOR)
            handle.write(mbr([(0, 0x0F, 2048, 4096)]))
            ebr = bytearray(SECTOR)
            ebr[446:462] = bytes([0, 0, 0, 0, 0x83, 0, 0, 0]) + struct.pack("<II", 63, 100)
            ebr[462:478] = bytes([0, 0, 0, 0, 0x05, 0, 0, 0]) + struct.pack("<II", 1024, 100)
            ebr[510:512] = b"\x55\xaa"
            for lba in (2048, 3072):
                handle.seek(lba * SECTOR)
                if lba == 3072:
                    # Points back at itself rather than onwards.
                    ebr[462:478] = bytes([0, 0, 0, 0, 0x05, 0, 0, 0]) + struct.pack("<II", 1024, 100)
                handle.write(bytes(ebr))
        report = self.report(path)
        self.assertEqual(report["errors"], [])
        self.assertGreaterEqual(len(report["partitions"]), 2)

    def test_rockchip_update_package_flagged(self):
        path = self.image("update.img")
        with open(path, "wb") as handle:
            handle.write(b"RKFW" + bytes(4092))
        report = self.report(path)
        self.assertIn("RKFW", report["whole_file_format"]["format"])

    def test_scan_limit_is_reported(self):
        path = self.image("big.img")
        with open(path, "wb") as handle:
            handle.truncate(3 * 1024 * 1024)
            handle.seek(2 * 1024 * 1024)
            handle.write(loader_image())
        result = self.run_tool(path, "--max-scan-mb", "1", "--no-hash")
        self.assertEqual(result.returncode, 0, result.stderr)
        with open(os.path.join(self.out_dir, "big.img.inspect.json"), encoding="utf-8") as handle:
            report = json.load(handle)
        self.assertEqual(report["regions_outside_partitions"][0]["signatures"], [])
        self.assertTrue(any("only the first 1 MiB" in n for n in report["not_determined"]))
        self.assertIsNone(report["image"]["sha256"])


class ProjectImage(ToolCase):
    """The inspector on this project's own image layout, read through the real tool: BOOT and SYSTEM-A's file system
    only; SYSTEM-B is an MBR entry with no bytes in the image, and the first boot makes GAMES."""

    def find(self):
        import glob
        found = sorted(glob.glob(os.path.join(ROOT, "dist", "a10-v4-*.img")), key=os.path.getmtime)
        if found:
            return found[-1]
        self.skipTest("no image: run tools/build_image.py --device a10mini-v4")

    def test_partitions_and_filesystems(self):
        img = ii.Image(self.find())
        notes = []
        parts = ii.parse_mbr(img, notes)["partitions"]
        self.assertEqual([(p["start_lba"], p["sectors"]) for p in parts],
                         [(32768, 524288), (557056, 2097152), (2654208, 2097152)])
        kinds = [ii.probe_filesystem(img, p["start_lba"] * SECTOR) for p in parts[:2]]
        self.assertEqual(kinds[0]["type"], "fat32")
        self.assertEqual(kinds[0]["volume_label"], "BOOT")
        self.assertEqual((kinds[1]["type"], kinds[1]["label"]), ("ext4", "SYSTEM-A"))

    def test_report_says_what_is_in_the_image(self):
        path = self.find()
        result = self.run_tool(path, "--no-hash", "--max-scan-mb", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        with open(os.path.join(self.out_dir, os.path.basename(path) + ".inspect.json"), encoding="utf-8") as fh:
            parts = json.load(fh)["partitions"]
        # SYSTEM-A: a 1 GiB partition whose 512 MiB file system ends with the image; SYSTEM-B: an entry only.
        self.assertTrue(parts[1]["extends_past_image_end"])
        self.assertTrue(parts[1]["filesystem_in_image"])
        self.assertIs(parts[2]["in_image"], False)
        self.assertIsNone(parts[2]["filesystem"])

if __name__ == "__main__":
    unittest.main(verbosity=1)
