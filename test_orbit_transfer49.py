"""Report 451. Transfer, proof replay and negative controls."""
import json
import unittest

import orbit_transfer49 as tr


class Transfer(unittest.TestCase):
    def test_from_bits(self):
        for bits in ("0010", "010001101000011010"):
            self.assertEqual(tr.classify(bits), (None, None, None))
        for k, w in tr.family(49):
            self.assertEqual(tr.recognize(tr.check(k, w)), (k, w))
        with self.assertRaises(ValueError):
            tr.recognize(tr.check(2, "ab") + "0")

    def test_tree(self):
        bits = tr.check(2, "aabaa")
        _, _, proof = tr.classify(bits)
        self.assertEqual(proof, ["scan", [["scan", [["member", 8]]]]])
        for bad in (["scan", []], ["member", 0], ["action", 0],
                    ["scan", [["scan", [["member", 7]]]]]):
            with self.assertRaises(ValueError):
                tr.replay(bits, bad)

    def test_single_b(self):
        for length in range(1, 8):
            for i in range(length+1):
                j = length-i
                w = "a"*i + "b" + "a"*j
                b, n = (tr.B,), (tr.N,)
                v = b*(2*i*j) + n + b*(2*j*j)
                start = tr.entrance(2, w)
                first = tr.apply(w, start, n)
                self.assertEqual(first, b*(2*i*i) + tr.box(v) + b*(2*i*j))
                self.assertEqual(tr.apply(w, first, n),
                                 tr.box(v*i + tr.box(n, 2*i*j) + v*j, 2*i*i))
                proof = tr.solve(2, w)
                self.assertTrue(proof)
                tr.replay(tr.check(2, w), proof)

    def test_symbolic_level(self):
        v = tr.box((tr.B,), 105)
        self.assertEqual(tr.levels(v), ["member", 105])
        self.assertEqual(tr.levels(v+(tr.B,)), ["action", 103])
        self.assertIsNone(tr.levels(v+tr.box((tr.B,), 104)))
        tr.replay_levels(v+(tr.B,), ["action", 103])
        with self.assertRaises(ValueError):
            tr.replay_levels(v+(tr.B,), ["action", 104])

    def test_panels(self):
        rows = list(tr.benchmark())
        groups = {}
        for r in rows:
            groups.setdefault(r["panel"], []).append(r)
            if r["proof"]:
                tr.replay(r["blc"], json.loads(r["proof"]))
        self.assertEqual({name: (len(panel), sum(bool(r["proof"]) for r in panel))
                          for name, panel in groups.items()},
                         {"open49": (68, 0), "other49": (82, 0),
                          "grid": (331, 157), "longer": (127, 7)})
        self.assertEqual(len(tr.archive()), 179)
        self.assertEqual({(r["k"], r["word"]) for r in groups["grid"]
                          if r["reference"] == "outside" and r["proof"]},
                         {(2, w) for w in ("aaaba", "aabaa", "abaaa")})
        self.assertEqual({r["reference"] for r in groups["open49"] if r["k"]},
                         {"14", "136"})
        self.assertEqual({(r["word"], r["local"], r["height"])
                          for r in rows if r["local"]},
                         {("ba", "shape", 3), ("baa", "orbit", 24),
                          ("baaa", "shape", 81), ("baaaa", "inner-four", 192),
                          ("baaaaaa", "inner-four", 648)})
        for r in groups["longer"]:
            self.assertEqual(bool(r["proof"]), r["k"] == 2 and r["word"].count("b") == 1)


if __name__ == "__main__":
    unittest.main()
