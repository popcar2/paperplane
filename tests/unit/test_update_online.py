#!/usr/bin/env python3
"""Host tests for the online update check and download: ppupdate online and download (packages/ppupdate), the index
from tools/make_update.py, and tools/serve_updates.py.

Run with: python3 -I tests/unit/test_update_online.py

ppupdate is built with the host-test hooks and run in the device folder of tests/unit/test_ppupdate.py (Card), with
the host's curl linked in as usr/bin/curl and an empty run/. The files are served by tools/serve_updates.py on
127.0.0.1 at a free port (a subclass that cuts responses for the resume tests), in the test server's layout
(image/release.py): the Stable index at /paperplane.index, the Beta index at /beta.index, the build's files in
/v<version>/ (the index's base). The update files and the index are made with make_update.py's own functions and a
key made here; indexes with a wrong field are written by this file's own code.

Checks: a fresh download (progress lines, done, the file, nothing left in run/), then check finds it and install
installs it; each channel reads its own index, the same signed bytes serve both, Beta offers a build Stable does not
yet have, and back on Stable an older Stable build is never offered (no downgrade); the channel word is stable or
beta only; resume after a cut connection within one run and across runs (the next request asks for the rest with
Range; the partial stays after a connect error); a partial larger than the file and other partials are removed; a
bad index signature, an untrusted key, a malformed or oversized index, a base outside UPDATE_FILES -> invalid, each
message naming the index file the channel fetched (paperplane.index or beta.index); a wrong sha256 in the index ->
invalid with the partial deleted; no space -> nospace; server down, a missing index, a missing or malformed update
URL, http on a release -> connect, without a request; the index's layout or loader not the card's -> reflash; an
index not newer, or without this device -> current; a complete file already there -> done without fetching it;
stopped by SIGTERM, the download ends and its partial stays. serve_updates.py: the file served whole and by every
range form, 416, HEAD, files one folder down, no listing, no path outside its folder, no hidden file or folder, no
link.

Skipped without a C compiler, mtools or curl. Host only, standard library only. Writes only its scratch folders
(removed afterwards); no bytecode.
"""

import hashlib
import http.client
import os
import random
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import make_update as mu  # noqa: E402
import serve_updates  # noqa: E402
import test_ppupdate as tp  # noqa: E402

CURL = shutil.which("curl") or "/usr/bin/curl"
RUNNING = "0.0.1"  # http is accepted only on a development version
NEWER = "0.0.2"
NAME = f"paperplane-{tp.DEVICE}-{NEWER}.update"
FOLDER = f"v{NEWER}"  # the build's folder under the server: its index's base
INDEXES = ("/paperplane.index", "/beta.index")


class CutHandler(serve_updates.Handler):
    """Ends each response after server.cut_after bytes while server.cuts_left > 0."""

    def send_body(self, fh, length):
        if self.server.cuts_left > 0 and length > self.server.cut_after:
            self.server.cuts_left -= 1
            self.wfile.write(fh.read(self.server.cut_after))
            self.wfile.flush()
            self.connection.shutdown(socket.SHUT_RDWR)
            self.close_connection = True
            return
        super().send_body(fh, length)


class Server:
    """serve_updates.Server on 127.0.0.1 in a thread; requests records (method, path, Range header)."""

    def __init__(self, folder, rate=0):
        server = self

        class Recording(CutHandler):
            def parse_request(self):
                ok = super().parse_request()
                if ok:
                    server.requests.append((self.command, self.path, self.headers.get("Range")))
                return ok

            def log_message(self, fmt, *args):
                pass

        self.requests = []
        self.httpd = serve_updates.Server(folder, "127.0.0.1", 0, rate, handler=Recording)
        self.httpd.handle_error = lambda request, address: None  # a cut response's closed socket
        self.httpd.cut_after, self.httpd.cuts_left = 0, 0
        self.port = self.httpd.server_address[1]
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self.thread.start()

    def url(self):
        return f"http://127.0.0.1:{self.port}"

    def urls(self):
        return tp.server_urls(self.url())

    def stop(self):
        self.httpd.shutdown()
        self.httpd.server_close()


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def index_text(seed, version, files, base, layout="1", loader="ppslot", sign=True, sig_seed=None, sequence=None,
               base_line=None) -> bytes:
    """An index written here (not by make_update.index): files is [(device, name, bytes, sha256 hex)], base the
    folder's URL; base_line replaces the base line (b"" leaves it out)."""
    sequence = mu.version_sequence(version) if sequence is None else sequence
    lines = [b"PPINDEX 2\n"] + [f"{k}={v}\n".encode() for k, v in (
        ("format", 2), ("version", version), ("sequence", sequence), ("layout", layout), ("loader", loader))]
    lines.append(f"base={base}\n".encode() if base_line is None else base_line)
    lines += [f"file={d} {n} {b} {h}\n".encode() for d, n, b, h in files]
    signed = b"".join(lines)
    if not sign:
        return signed + b"\n"
    return signed + f"sig={mu.public_key(seed).hex()} {mu.sign(sig_seed or seed, signed).hex()}\n\n".encode()


@unittest.skipUnless(os.path.exists(CURL), "no curl")
class Online(tp.Card):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        # a system that does not compress (the update file about its size), so cuts and stops fall inside it
        system = bytearray(random.Random(5).randbytes(tp.SYSTEM_BYTES))
        system[1024:2048] = cls.system[1024:2048]  # the superblock install needs
        cls.update = tp.update_file(cls.seed, bytes(system), version=NEWER)
        cls.sha = hashlib.sha256(cls.update).hexdigest()

    def setUp(self):
        super().setUp()
        os.makedirs(os.path.join(self.root, "usr/bin"))
        os.makedirs(os.path.join(self.root, "run"))
        # The CA bundle's name only (the server here is plain HTTP): curl 8.23 refuses a --cacert that is not there.
        os.makedirs(os.path.join(self.root, "etc/ssl/certs"))
        with open(os.path.join(self.root, "etc/ssl/certs/ca-certificates.crt"), "w"):
            pass
        os.symlink(CURL, os.path.join(self.root, "usr/bin/curl"))
        self.www = os.path.join(self.root, "www")
        os.makedirs(self.www)
        os.makedirs(os.path.join(self.www, FOLDER))
        self.serve_update(self.update)
        self.keys_json = os.path.join(self.root, "update-keys.json")
        with open(self.keys_json, "w") as fh:
            fh.write('{"keys": [{"name": "test", "role": "development", "public": "%s"}]}' % self.pub.hex())
        self.key = os.path.join(self.root, "test.key")
        with open(self.key, "w") as fh:
            fh.write(self.seed.hex() + "\n")
        self.start_server()
        self.update_dir = os.path.join(self.root, "mnt/games/Update")
        self.final = os.path.join(self.update_dir, NAME)
        self.partial = os.path.join(self.update_dir, ".partial-" + NAME)

    def start_server(self, rate=0):
        """The server at a new port, the release file's URLs and both channels' index (the build's own, made with
        its base at this port, as a release and the beta pointer hold it)."""
        self.server = Server(self.www, rate=rate)
        self.addCleanup(self.server.stop)
        self.release(RUNNING, urls=self.server.urls())
        made = mu.index(self.key, os.path.join(self.www, FOLDER), [os.path.join(self.www, FOLDER, NAME)], self.base(),
                        self.keys_json, self.server.urls()["UPDATE_FILES"])
        with open(made, "rb") as fh:
            self.good_index = fh.read()
        self.serve_index(self.good_index)

    def base(self):
        return f"{self.server.url()}/{FOLDER}"

    def serve_update(self, data, name=NAME):
        with open(os.path.join(self.www, FOLDER, name), "wb") as fh:
            fh.write(data)

    def serve_index(self, data: bytes, channels=("stable", "beta")):
        for channel in channels:
            with open(os.path.join(self.www, "paperplane.index" if channel == "stable" else "beta.index"), "wb") as fh:
                fh.write(data)

    def index(self, version, files, **kw):
        return index_text(self.seed, version, files, self.base(), **kw)

    def ppupdate(self, *args, env=None, wait=True):
        e = {"PATH": "/usr/bin:/bin", "PPUPDATE_ROOT": self.root}
        e.update(env or {})
        cmd = [self.tool] + list(args)
        if not wait:
            return subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=e)
        return subprocess.run(cmd, capture_output=True, text=True, env=e, timeout=120)

    def online(self, channel="stable", **kw):
        return self.ppupdate("online", "--channel", channel, **kw)

    def download(self, channel="stable", **kw):
        return self.ppupdate("download", "--channel", channel, os.path.join(self.root, "mnt/games"), **kw)

    def file_requests(self):
        return [r for r in self.server.requests if r[1] not in INDEXES]

    def index_requests(self):
        return [r[1] for r in self.server.requests if r[1] in INDEXES]

    def assert_run_empty(self):
        self.assertEqual(os.listdir(os.path.join(self.root, "run")), [], "the index's private folder stayed")

    def assert_result(self, p, line, code):
        self.assertEqual((p.stdout.splitlines()[-1] if p.stdout else "", p.returncode), (line, code), p.stderr)

    def assert_downloaded(self, p):
        self.assert_result(p, f"done {self.final}", 0)
        lines = p.stdout.splitlines()
        nums = [int(x.split()[1]) for x in lines[:-1]]
        self.assertTrue(all(x.startswith("progress ") for x in lines[:-1]), lines)
        self.assertEqual(nums[-1], 100)
        self.assertTrue(all(0 <= n <= 99 for n in nums[:-1]))
        with open(self.final, "rb") as fh:
            self.assertEqual(fh.read(), self.update)
        self.assertFalse(os.path.exists(self.partial))
        self.assert_run_empty()

    # ---- the good path

    def test_fresh_download_then_install(self):
        p = self.online()
        self.assertEqual((p.stdout, p.returncode), (f"available {NEWER} {len(self.update)}\n", 0), p.stderr)
        self.assert_run_empty()
        p = self.download()
        self.assert_downloaded(p)
        self.assertEqual(self.file_requests(), [("GET", f"/{FOLDER}/{NAME}", None)])
        self.assertEqual(self.index_requests(), ["/paperplane.index", "/paperplane.index"])
        self.assertEqual(self.check(), f"found {NEWER} {self.final}\n")
        before = self.snapshot()
        p = self.install(self.final)
        self.assertEqual(p.stdout.splitlines()[-1], "ready", p.stderr)
        rec = self.record()
        self.assertEqual((rec["good"], rec["trial"], rec["tries"]), ("2", "4", "1"))
        self.assert_unchanged_except_slot(before)

    def test_update_folder_made_when_missing(self):
        shutil.rmtree(self.update_dir)
        self.assert_downloaded(self.download())

    def test_complete_file_already_there(self):
        with open(self.final, "wb") as fh:
            fh.write(self.update)
        p = self.download()
        self.assertEqual((p.stdout, p.returncode), (f"done {self.final}\n", 0), p.stderr)
        self.assertEqual(self.file_requests(), [])

    def test_same_size_other_bytes_downloaded_again(self):
        with open(self.final, "wb") as fh:
            fh.write(bytes(len(self.update)))
        self.assert_downloaded(self.download())

    # ---- channels

    def test_each_channel_reads_its_own_index(self):
        older = (tp.DEVICE, f"paperplane-{tp.DEVICE}-{RUNNING}.update", 5, self.sha)
        self.serve_index(self.index(RUNNING, [older]), channels=("stable",))
        self.assertEqual(self.online("stable").stdout, "current\n")
        self.assertEqual(self.index_requests(), ["/paperplane.index"])
        p = self.online("beta")
        self.assertEqual((p.stdout, p.returncode), (f"available {NEWER} {len(self.update)}\n", 0), p.stderr)
        self.assertEqual(self.index_requests(), ["/paperplane.index", "/beta.index"])
        self.assertEqual(self.download("stable").stdout, "current\n")
        self.assert_downloaded(self.download("beta"))
        self.assertEqual(self.file_requests(), [("GET", f"/{FOLDER}/{NAME}", None)])

    def test_the_same_signed_index_serves_both_channels(self):
        for channel in ("stable", "beta"):
            with self.subTest(channel=channel):
                p = self.online(channel)
                self.assertEqual((p.stdout, p.returncode), (f"available {NEWER} {len(self.update)}\n", 0), p.stderr)

    def test_back_on_stable_an_older_build_is_never_offered(self):
        # installed from Beta (running NEWER); Stable still holds the build before it, then the same one
        self.release(NEWER, urls=self.server.urls())
        older = (tp.DEVICE, f"paperplane-{tp.DEVICE}-{RUNNING}.update", 5, self.sha)
        self.serve_index(self.index(RUNNING, [older]), channels=("stable",))
        for index in (self.index(RUNNING, [older]), self.good_index):
            self.serve_index(index, channels=("stable",))
            for p in (self.online("stable"), self.download("stable")):
                self.assertEqual((p.stdout, p.returncode), ("current\n", 0), p.stderr)
        self.assertEqual(self.file_requests(), [])

    def test_the_channel_is_stable_or_beta(self):
        games = os.path.join(self.root, "mnt/games")
        for args in (("online",), ("download",), ("online", games), ("online", "--channel"),
                     ("online", "--channel", "nightly"), ("online", "--channel", "Stable"),
                     ("online", "--channel", "beta "), ("online", "--channel", ""), ("online", "stable"),
                     ("online", "--channel=beta"), ("online", games, "--channel", "beta"),
                     ("download", "--channel", "alpha", games), ("download", "--channel", "beta", games, "x"),
                     ("online", "--channel", "stable", games, "x")):
            with self.subTest(args=args):
                p = self.ppupdate(*args)
                self.assertEqual((p.stdout, p.returncode), ("", 1))
                self.assertIn("usage:", p.stderr)
        self.assertEqual(self.server.requests, [])

    def test_a_missing_channel_url_is_connect(self):
        urls = self.server.urls()
        for missing, channel in (("UPDATE_STABLE", "stable"), ("UPDATE_BETA", "beta"), ("UPDATE_FILES", "stable"),
                                 ("UPDATE_FILES", "beta")):
            with self.subTest(missing=missing, channel=channel):
                self.release(RUNNING, urls={k: v for k, v in urls.items() if k != missing})
                for p in (self.online(channel), self.download(channel)):
                    self.assert_result(p, "error connect", 2)
                    self.assertIn(f"no {missing}", p.stderr)
        self.assertEqual(self.server.requests, [])

    def test_a_base_outside_update_files_is_invalid(self):
        entry = [(tp.DEVICE, NAME, len(self.update), self.sha)]
        url = self.server.url()
        other = f"http://127.0.0.1:{free_port()}"
        for base in (f"{url}/{FOLDER}/x", url, f"{other}/{FOLDER}", f"{url}/other/{FOLDER}",
                     f"https://127.0.0.1:{self.server.port}/{FOLDER}"):
            with self.subTest(base=base):
                self.serve_index(index_text(self.seed, NEWER, entry, base))
                for p in (self.online(), self.download()):
                    self.assert_result(p, "error invalid", 2)
                    self.assertIn("is not a folder of UPDATE_FILES", p.stderr)
        # under a files prefix with a path of its own: that path and one segment
        os.makedirs(os.path.join(self.www, "files"))
        os.rename(os.path.join(self.www, FOLDER), os.path.join(self.www, "files", FOLDER))
        self.release(RUNNING, urls=dict(self.server.urls(), UPDATE_FILES=f"{url}/files/"))
        for base, result in ((f"{url}/{FOLDER}", "error invalid"), (f"{url}/files", "error invalid")):
            with self.subTest(base=base):
                self.serve_index(index_text(self.seed, NEWER, entry, base))
                self.assert_result(self.online(), result, 2)
        self.assertEqual(self.file_requests(), [])
        self.serve_index(index_text(self.seed, NEWER, entry, f"{url}/files/{FOLDER}"))
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests(), [("GET", f"/files/{FOLDER}/{NAME}", None)])

    # ---- resume

    def test_resume_after_a_cut_within_one_run(self):
        self.server.httpd.cut_after, self.server.httpd.cuts_left = 100000, 1
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests(), [("GET", f"/{FOLDER}/{NAME}", None),
                                                ("GET", f"/{FOLDER}/{NAME}", "bytes=100000-")])

    def test_resume_across_runs(self):
        # every response cut: three attempts, each adding bytes, then connect; the partial stays
        self.server.httpd.cut_after, self.server.httpd.cuts_left = 50000, 1000
        p = self.download()
        self.assert_result(p, "error connect", 2)
        self.assertEqual(os.path.getsize(self.partial), 150000)
        self.assertEqual([r[2] for r in self.file_requests()], [None, "bytes=50000-", "bytes=100000-"])
        self.assertFalse(os.path.exists(self.final))
        # the server gone: connect, the partial unchanged
        self.server.stop()
        p = self.download()
        self.assert_result(p, "error connect", 2)
        self.assertEqual(os.path.getsize(self.partial), 150000)
        # back: the next run asks for the rest only
        self.start_server()
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests(), [("GET", f"/{FOLDER}/{NAME}", "bytes=150000-")])

    def test_partial_larger_than_the_file_removed(self):
        with open(self.partial, "wb") as fh:
            fh.write(bytes(len(self.update) + 10))
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests(), [("GET", f"/{FOLDER}/{NAME}", None)])

    def test_complete_partial_verified_without_a_request(self):
        with open(self.partial, "wb") as fh:
            fh.write(self.update)
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests(), [])

    def test_other_partials_removed(self):
        other = os.path.join(self.update_dir, f".partial-paperplane-{tp.DEVICE}-0.0.9.update")
        keep = os.path.join(self.update_dir, ".partial-notes.update")
        for path in (other, keep):
            with open(path, "wb") as fh:
                fh.write(b"x" * 100)
        self.assert_downloaded(self.download())
        self.assertFalse(os.path.exists(other))
        self.assertTrue(os.path.exists(keep))

    def test_stopped_by_sigterm(self):
        self.server.stop()
        self.start_server(rate=100000)
        proc = self.download(wait=False)
        deadline = time.monotonic() + 30
        while (not os.path.exists(self.partial) or os.path.getsize(self.partial) < 100000) and \
                time.monotonic() < deadline:
            time.sleep(0.05)
        proc.send_signal(signal.SIGTERM)
        out, err = proc.communicate(timeout=30)
        self.assertEqual(proc.returncode, -signal.SIGTERM, err)
        self.assertNotIn("done", out)
        size = os.path.getsize(self.partial)
        time.sleep(0.6)  # window: a download that went on would grow the file in this time
        self.assertEqual(os.path.getsize(self.partial), size, "the download went on after ppupdate ended")
        self.assertLess(size, len(self.update))
        self.server.httpd.rate = 0
        self.assert_downloaded(self.download())
        self.assertEqual(self.file_requests()[-1], ("GET", f"/{FOLDER}/{NAME}", f"bytes={size}-"))

    # ---- refusals

    def test_bad_index_signature(self):
        self.serve_index(self.good_index.replace(b"layout=1", b"layout=2"))
        for p in (self.online(), self.download()):
            self.assert_result(p, "error invalid", 2)
        self.assertEqual(self.file_requests(), [])
        self.assert_run_empty()

    def test_untrusted_key(self):
        self.serve_index(index_text(self.other_seed, NEWER, [(tp.DEVICE, NAME, len(self.update), self.sha)],
                                    self.base()))
        for p in (self.online(), self.download()):
            self.assert_result(p, "error invalid", 2)
        # the trusted key named, another key's signature
        self.serve_index(self.index(NEWER, [(tp.DEVICE, NAME, len(self.update), self.sha)],
                                    sig_seed=self.other_seed))
        self.assert_result(self.online(), "error invalid", 2)

    def test_index_and_files_signed_with_two_release_keys(self):
        # a release signed with release-2 after its files with release-1 (or the other way round): both trusted
        second = mu.public_key(self.other_seed)
        self.write("etc/paperplane-update-keys", f"{self.pub.hex()} release-1\n{second.hex()} release-2\n")
        entry = [(tp.DEVICE, NAME, len(self.update), self.sha)]
        self.serve_index(index_text(self.other_seed, NEWER, entry, self.base()))
        self.assert_downloaded(self.download())
        self.assertEqual(self.check(), f"found {NEWER} {self.final}\n")
        # the second key no longer trusted: the index is refused
        self.write("etc/paperplane-update-keys", f"{self.pub.hex()} release-1\n")
        self.assert_result(self.online(), "error invalid", 2)

    def test_malformed_indexes(self):
        entry = (tp.DEVICE, NAME, len(self.update), self.sha)
        good = self.index(NEWER, [entry])
        cases = {
            "unsigned": self.index(NEWER, [entry], sign=False),
            "no file line": self.index(NEWER, []),
            "other name": self.index(NEWER, [(tp.DEVICE, "a.update", len(self.update), self.sha)]),
            "not sorted": self.index(NEWER, [entry, ("a-dev", f"paperplane-a-dev-{NEWER}.update", 5,
                                                                self.sha)]),
            "twice": self.index(NEWER, [entry, entry]),
            "sequence": self.index(NEWER, [entry], sequence=3),
            "format 1": good.replace(b"PPINDEX 2\nformat=2", b"PPINDEX 1\nformat=1"),
            "format line": good.replace(b"format=2", b"format=1"),
            "text after": good + b"x",
            "two spaces": self.index(NEWER, [(tp.DEVICE, NAME + " ", len(self.update), self.sha)]),
            "too large": b"PPINDEX 2\n" + b"#" * 20000,
            "no base": self.index(NEWER, [entry], base_line=b""),
            "base after the files": self.index(NEWER, [entry], base_line=b"").replace(
                b"sig=", f"base={self.base()}\nsig=".encode()),
            "base twice": self.index(NEWER, [entry], base_line=f"base={self.base()}\nbase={self.base()}\n".encode()),
            "base with a trailing slash": self.index(NEWER, [entry], base_line=f"base={self.base()}/\n".encode()),
            "base empty": self.index(NEWER, [entry], base_line=b"base=\n"),
            "base not a URL": self.index(NEWER, [entry], base_line=b"base=/v0.0.2\n"),
            "base too long": self.index(NEWER, [entry], base_line=f"base={self.server.url()}/{'x' * 500}\n".encode()),
        }
        for name, data in cases.items():
            with self.subTest(name=name):
                self.serve_index(data)
                self.assert_result(self.online(), "error invalid", 2)
        self.assert_run_empty()
        self.assertEqual(self.file_requests(), [])

    def test_wrong_sha256_in_the_index(self):
        self.serve_index(self.index(NEWER, [(tp.DEVICE, NAME, len(self.update), "0" * 64)]))
        self.assert_result(self.online(), f"available {NEWER} {len(self.update)}", 0)
        p = self.download()
        self.assert_result(p, "error invalid", 2)
        self.assertFalse(os.path.exists(self.partial))
        self.assertFalse(os.path.exists(self.final))

    def test_wrong_size_in_the_index(self):
        # the server sends the whole file, shorter than the index says: invalid, the partial deleted
        self.serve_index(self.index(NEWER, [(tp.DEVICE, NAME, len(self.update) + 5, self.sha)]))
        self.assert_result(self.download(), "error invalid", 2)
        self.assertFalse(os.path.exists(self.partial))
        # longer: curl is stopped once the partial passes the size
        self.serve_index(self.index(NEWER, [(tp.DEVICE, NAME, len(self.update) - 5, self.sha)]))
        self.assert_result(self.download(), "error invalid", 2)
        self.assertFalse(os.path.exists(self.partial))
        self.assertFalse(os.path.exists(self.final))

    def test_no_space(self):
        p = self.download(env={"PPUPDATE_TEST_FREE": str(len(self.update))})  # the file, not the margin
        self.assert_result(p, "error nospace", 2)
        self.assertEqual(self.file_requests(), [])
        self.assertFalse(os.path.exists(self.partial))
        # a partial counts: only the rest and the margin are needed
        with open(self.partial, "wb") as fh:
            fh.write(self.update[:200000])
        p = self.download(env={"PPUPDATE_TEST_FREE": str(len(self.update) - 200000 + (1 << 20))})
        self.assert_downloaded(p)

    def test_server_down(self):
        self.release(RUNNING, urls=tp.server_urls(f"http://127.0.0.1:{free_port()}"))
        for p in (self.online(), self.download()):
            self.assert_result(p, "error connect", 2)
        self.assert_run_empty()

    def test_no_index_on_the_server(self):
        os.unlink(os.path.join(self.www, "paperplane.index"))
        for p in (self.online(), self.download()):
            self.assert_result(p, "error connect", 2)
        self.assertEqual(self.online("beta").stdout, f"available {NEWER} {len(self.update)}\n")

    def test_update_file_missing_on_the_server(self):
        os.unlink(os.path.join(self.www, FOLDER, NAME))
        self.assert_result(self.download(), "error connect", 2)
        self.assertFalse(os.path.exists(self.final))

    def test_http_refused_on_a_release(self):
        self.release("1.0.1", urls=self.server.urls())
        for channel in ("stable", "beta"):
            for p in (self.online(channel), self.download(channel)):
                self.assert_result(p, "error connect", 2)
                self.assertIn("http is refused on a release", p.stderr)
        # the files over http under https indexes: refused all the same
        https = {k: v.replace("http://", "https://") for k, v in self.server.urls().items()}
        self.release("1.0.1", urls=dict(https, UPDATE_FILES=self.server.urls()["UPDATE_FILES"]))
        self.assert_result(self.online(), "error connect", 2)
        self.assertEqual(self.server.requests, [])

    def test_update_url_missing_or_malformed(self):
        port = self.server.port
        bad = ["", "ftp://127.0.0.1", "http://", "http://127.0.0.1:0", "http://127.0.0.1:99999",
               f"http://127.0.0.1:{port}/", f"http://127.0.0.1:{port}/a/../b", f"http://127.0.0.1:{port}//a",
               f"http://user@127.0.0.1:{port}", f"http://127.0.0.1:{port}/a b", f"http://127.0.0.1:{port}?x",
               f"http://-127.0.0.1:{port}", f"http://127.0.0.1:{port}/a%2e", f"https://127.0.0.1:0{port}"]
        urls = self.server.urls()
        for key, channel in (("UPDATE_STABLE", "stable"), ("UPDATE_BETA", "beta"), ("UPDATE_FILES", "stable")):
            # an index URL takes the form; the files prefix the form and one "/"
            values = bad if key != "UPDATE_FILES" else \
                [u + "/" for u in bad if u] + [self.server.url(), f"{self.server.url()}//"]
            for url in values:
                with self.subTest(key=key, url=url):
                    self.release(RUNNING, urls=dict(urls, **{key: url}))
                    self.assert_result(self.online(channel), "error connect", 2)
        self.assertEqual(self.server.requests, [])

    def test_reflash(self):
        entry = [(tp.DEVICE, NAME, len(self.update), self.sha)]
        for name, data in (("layout", self.index(NEWER, entry, layout="2")),
                           ("loader", self.index(NEWER, entry, loader="ppslot,ppother"))):
            with self.subTest(name=name):
                self.serve_index(data)
                for p in (self.online(), self.download()):
                    self.assert_result(p, "error reflash", 2)
        self.assertEqual(self.file_requests(), [])

    def test_messages_name_the_fetched_index(self):
        """Each refusal of an index names the file the channel fetched: paperplane.index on Stable, beta.index on
        Beta."""
        entry = [(tp.DEVICE, NAME, len(self.update), self.sha)]
        cases = (("signature not valid", self.good_index.replace(b"layout=1", b"layout=2")),
                 ("signed with a key this system does not trust", index_text(self.other_seed, NEWER, entry,
                                                                             self.base())),
                 ("not a valid index", self.index(NEWER, entry, sign=False)),
                 ("is not a folder of UPDATE_FILES", self.index(NEWER, entry, base_line=f"base={self.base()}/x\n"
                                                                .encode())),
                 ("for another card layout", self.index(NEWER, entry, layout="2")))
        for channel, name, other in (("stable", "paperplane.index", "beta.index"),
                                     ("beta", "beta.index", "paperplane.index")):
            for words, data in cases:
                with self.subTest(channel=channel, words=words):
                    self.serve_index(data)
                    p = self.online(channel)
                    self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                    self.assertRegex(p.stderr, rf"(^|\n)ppupdate: {re.escape(name)}: [^\n]*{re.escape(words)}")
                    self.assertNotIn(other, p.stderr)

    def test_current(self):
        entry = (tp.DEVICE, f"paperplane-{tp.DEVICE}-{RUNNING}.update", 5, self.sha)
        other = ("rg34xx", f"paperplane-rg34xx-{NEWER}.update", 5, self.sha)
        for name, data in (("same version", self.index(RUNNING, [entry])),
                           ("no line for this device", self.index(NEWER, [other]))):
            with self.subTest(name=name):
                self.serve_index(data)
                for p in (self.online(), self.download()):
                    self.assertEqual((p.stdout, p.returncode), ("current\n", 0), p.stderr)
        self.assertEqual(self.file_requests(), [])

    def test_current_when_the_running_version_is_newer(self):
        self.release("0.0.5", urls=self.server.urls())
        self.assertEqual(self.online().stdout, "current\n")



class ServeUpdates(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="serve-updates-test-")
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.www = os.path.join(self.tmp, "www")
        for folder in ("sub/deeper", ".hid"):
            os.makedirs(os.path.join(self.www, folder))
        self.data = os.urandom(1000)
        for name, data in (("a.update", self.data), (".hidden", b"h"), ("sub/b", b"b"), ("sub/.c", b"c"),
                           ("sub/deeper/d", b"d"), (".hid/e", b"e")):
            with open(os.path.join(self.www, name), "wb") as fh:
                fh.write(data)
        with open(os.path.join(self.tmp, "secret"), "wb") as fh:
            fh.write(b"secret")
        os.symlink(os.path.join(self.tmp, "secret"), os.path.join(self.www, "link"))
        os.symlink(os.path.join(self.tmp, "secret"), os.path.join(self.www, "sub", "link"))
        os.symlink(os.path.join(self.www, "sub"), os.path.join(self.www, "linkdir"))
        self.server = Server(self.www)
        self.addCleanup(self.server.stop)

    def get(self, path, method="GET", range_=None):
        c = http.client.HTTPConnection("127.0.0.1", self.server.port, timeout=10)
        c.putrequest(method, path, skip_accept_encoding=True)
        if range_:
            c.putheader("Range", range_)
        c.endheaders()
        r = c.getresponse()
        body = r.read()
        c.close()
        return r.status, dict(r.getheaders()), body

    def test_whole_file(self):
        status, headers, body = self.get("/a.update")
        self.assertEqual((status, body, headers["Content-Length"], headers["Accept-Ranges"]),
                         (200, self.data, "1000", "bytes"))

    def test_head(self):
        status, headers, body = self.get("/a.update", "HEAD")
        self.assertEqual((status, body, headers["Content-Length"]), (200, b"", "1000"))

    def test_ranges(self):
        for header, start, end in (("bytes=10-19", 10, 19), ("bytes=990-", 990, 999), ("bytes=-5", 995, 999),
                                   ("bytes=0-5000", 0, 999), ("bytes=-5000", 0, 999), ("bytes=999-999", 999, 999)):
            with self.subTest(header=header):
                status, headers, body = self.get("/a.update", range_=header)
                self.assertEqual(status, 206)
                self.assertEqual(body, self.data[start:end + 1])
                self.assertEqual(headers["Content-Range"], f"bytes {start}-{end}/1000")
                self.assertEqual(headers["Content-Length"], str(end - start + 1))

    def test_unsatisfiable(self):
        for header in ("bytes=1000-", "bytes=5000-6000", "bytes=-0"):
            with self.subTest(header=header):
                status, headers, body = self.get("/a.update", range_=header)
                self.assertEqual((status, headers["Content-Range"], body), (416, "bytes */1000", b""))

    def test_other_range_forms_get_the_whole_file(self):
        for header in ("bytes=0-1,5-6", "bytes=9-3", "items=0-5", "bytes=x-"):
            with self.subTest(header=header):
                status, _, body = self.get("/a.update", range_=header)
                self.assertEqual((status, body), (200, self.data))

    def test_files_in_folders(self):
        self.assertEqual(self.get("/sub/b")[::2], (200, b"b"))
        self.assertEqual(self.get("/sub/deeper/d")[::2], (200, b"d"))
        self.assertEqual(self.get("/sub/b", range_="bytes=0-0")[::2], (206, b"b"))

    def test_nothing_else_served(self):
        for path in ("/", "/sub", "/sub/", "/sub/deeper", "/sub/deeper/", "/../secret", "/%2e%2e/secret",
                     "/sub/../a.update", "/sub/./b", "/sub//b", "/.hidden", "/sub/.c", "/.hid/e", "/link",
                     "/sub/link", "/linkdir/b", "a.update", "/a.update/", "/nothing", "/sub/nothing"):
            with self.subTest(path=path):
                self.assertEqual(self.get(path)[0], 404)
        status, _, body = self.get("/a.update?x=1")
        self.assertEqual((status, body), (200, self.data))

    def test_rate(self):
        self.server.httpd.rate = 4000
        began = time.monotonic()
        self.assertEqual(self.get("/a.update")[2], self.data)
        self.assertGreater(time.monotonic() - began, 0.15)

    def test_start_prints_the_url(self):
        p = subprocess.Popen([sys.executable, "-I", os.path.join(ROOT, "tools", "serve_updates.py"), self.www,
                              "--bind", "127.0.0.1", "--port", str(free_port())], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        try:
            first, second = p.stdout.readline(), p.stdout.readline()
        finally:
            p.terminate()
            p.communicate(timeout=10)
        self.assertTrue(first.startswith("serving "), first)
        self.assertRegex(second, r"^update URL: http://127\.0\.0\.1:\d+\n$")


if __name__ == "__main__":
    unittest.main()
