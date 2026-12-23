#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""The image builder's mke2fs (image/common.py find_mke2fs): only e2fsprogs' MKE2FS_VERSION, Homebrew's before one
on PATH, and a refusal that names what it found. Stand-in mke2fs scripts in scratch folders.

Run with: python3 -I tests/unit/test_mke2fs.py

Host only, standard library and image/.
"""

import os
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from image import common  # noqa: E402

V = common.MKE2FS_VERSION


def fake(folder, prog, lib):
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, "mke2fs")
    with open(path, "w") as fh:
        fh.write(f"#!/bin/sh\necho 'mke2fs {prog} (1-Jan-2025)' >&2\necho '\tUsing EXT2FS Library version {lib}' >&2\n")
    os.chmod(path, 0o755)
    return path


class FindMke2fs(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.brew = os.path.join(self.tmp.name, "brew")
        self.path = os.path.join(self.tmp.name, "path")

    def find(self):
        with mock.patch.object(common, "MKE2FS_DIRS", (self.brew,)), \
                mock.patch.object(common, "EXTRA_TOOL_DIRS", ()), \
                mock.patch.dict(os.environ, {"PATH": self.path}):
            return common.find_tool("mke2fs")

    def test_homebrews_comes_before_one_on_path(self):
        fake(self.path, V, V)
        brew = fake(self.brew, V, V)
        self.assertEqual(self.find(), brew)

    def test_another_version_is_passed_over(self):
        fake(self.brew, "1.47.2", "android-platform-15.0.0_r5")
        on_path = fake(self.path, V, V)
        self.assertEqual(self.find(), on_path)

    def test_only_other_versions_are_refused_by_name(self):
        fake(self.path, "1.47.2", "android-platform-15.0.0_r5")
        fake(self.brew, "1.47.5", "1.47.5")
        with self.assertRaises(common.BuildError) as cm:
            self.find()
        msg = str(cm.exception)
        self.assertIn(f"e2fsprogs {V}", msg)
        self.assertIn("brew install e2fsprogs", msg)
        self.assertIn("mke2fs 1.47.2, library android-platform-15.0.0_r5", msg)
        self.assertIn("mke2fs 1.47.5, library 1.47.5", msg)

    def test_none_at_all_is_refused(self):
        with self.assertRaisesRegex(common.BuildError, "found none"):
            self.find()


class LabelLongName(unittest.TestCase):
    """BOOT's volume label is its root directory's first entry, whichever way the mtools at hand writes it."""

    def root(self, entries):
        """remove_label_long_name on a volume (1 reserved sector, 1 FAT of 1 sector) with these root entries: the root after."""
        boot = bytearray(512)
        boot[14:16], boot[16], boot[36:40] = b"\x01\x00", 1, b"\x01\x00\x00\x00"
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "fat.img")
            with open(path, "wb") as fh:
                fh.write(bytes(boot) + bytes(512) + b"".join(entries).ljust(512, b"\0"))
            common.remove_label_long_name(path)
            with open(path, "rb") as fh:
                return fh.read()[1024:]

    def test_with_and_without_a_long_name(self):
        label = b"BOOT       \x08" + bytes(range(1, 21))
        long_name = b"\x41B\0O\0O\0T\0\0\0\x0f" + bytes(20)
        self.assertEqual(len(long_name), 32)
        want = label.ljust(512, b"\0")
        self.assertEqual(self.root([long_name, label]), want)
        self.assertEqual(self.root([label]), want)

    def test_anything_else_is_refused(self):
        label = b"BOOT       \x08" + bytes(20)
        for entries in ([], [b"OTHER      \x08" + bytes(20)], [label, b"FILE    TXT\x20" + bytes(20)]):
            with self.assertRaises(common.BuildError):
                self.root(entries)


if __name__ == "__main__":
    unittest.main()
