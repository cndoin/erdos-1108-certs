"""Launcher regression tests. All generated files live in temporary directories."""
import csv
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run143 as local


class ExportTest(unittest.TestCase):
    def test_original_lists(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            counts = local.export_cases(path)
            self.assertEqual(counts["canonical_open"], 24)
            with (path / "canonical50.csv").open(encoding="utf-8-sig", newline="") as f:
                rows = list(csv.reader(f))[1:]
            self.assertEqual(len(rows), 50)
            self.assertIn("(2,3,10)", {r[0] for r in rows})
            self.assertEqual(sum(int(r[3]) for r in rows), 144)
            self.assertEqual((counts["all_open"], counts["all_orders"]), (46, 285))
            self.assertEqual([r[4] for r in rows if r[0]=="(3,3,4)"], ["334 / 343"])
            orders = {r[0]: r[4] for r in rows}
            self.assertEqual(orders["(2,3,8)"], "283 / 823")
            self.assertEqual(orders["(2,2,3,6)"], "2263 / 2623 / 6223")
            self.assertEqual(orders["(2,2,2,2,2,3)"], "222223")
            self.assertEqual(sum(r[1] == "已排除" for r in rows), 26)
            for label in ("(2,2,2,3,3,3)", "(2,3,3,3,4)", "(3,3,3,4)",
                          "(2,3,3,3,3)", "(2,3,3,6)", "(2,3,9)"):
                self.assertEqual([(r[1], r[3], r[4]) for r in rows if r[0] == label], [("已排除", "0", "")])
            self.assertTrue(all((r[1] == "未排除") == bool(r[4]) for r in rows))


@unittest.skipUnless(sys.platform.startswith("linux"), "Linux replay lock")
class StageTests(unittest.TestCase):
    expected = b"header\none\ntwo\n"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cache = self.root / "cache"
        self.cache.mkdir()
        self.log = (self.root / "log").open("w", encoding="utf-8")
        self.addCleanup(self.log.close)

    def stage(self, directory, data, code=0):
        # Use a tiny unrelated byte stream to test the subprocess protocol.
        command = [sys.executable, "-c",
                   f"import sys; sys.stdout.buffer.write({data!r}); sys.exit({code})"]
        run = self.root / directory
        run.mkdir()
        with local.exclusive(self.root) as fd:
            return local.cached_stage("probe", command, self.expected, self.cache,
                                      run, fd, self.log, lambda _: None)

    def test_same_checkout_lock(self):
        with local.exclusive(self.root):
            with self.assertRaises(RuntimeError):
                with local.exclusive(self.root):
                    self.fail("duplicate lock")
        with local.exclusive(self.root):
            pass

    def test_partial_extra_corrupt_and_nonzero(self):
        for i, (data, code) in enumerate(((b"header\n", 0), (self.expected + b"x\n", 0),
                                          (b"header\nX\n", 0), (self.expected, 7))):
            with self.subTest(i=i), self.assertRaises(ValueError):
                self.stage(str(i), data, code)
            self.assertEqual((self.root / str(i) / "probe.partial").read_bytes(), data)
            self.assertFalse((self.cache / "probe").exists())
        self.assertEqual(self.stage("retry", self.expected), "computed")

    def test_cache_is_verified_before_reuse(self):
        self.assertEqual(self.stage("first", self.expected), "computed")
        self.assertEqual(self.stage("second", b"must not run", 2), "reused")
        target = self.cache / "probe"
        (target / "data").write_bytes(b"truncated")
        with self.assertRaises(ValueError):
            self.stage("broken", self.expected)
        self.assertEqual((target / "data").read_bytes(), b"truncated")
        (target / "data").write_bytes(self.expected)
        receipt = target / "done.json"
        bad = json.loads(receipt.read_text(encoding="utf-8"))
        bad["exit"] = 7
        local.save_json(receipt, bad)
        with self.assertRaises(ValueError):
            self.stage("badexit", self.expected)


if __name__ == "__main__":
    unittest.main()
