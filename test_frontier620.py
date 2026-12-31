from unittest import TestCase

import blc
from blocks_bound import named
from frontier620 import census606, decide, proof, previous, variants
from last_loss import contract
from screen37 import beta
from symbolic import lam
import towers615


class Replay(TestCase):
    def test_partition(self):
        clock, total = previous("open37"), previous("total37")
        self.assertEqual(len(clock.keys() & total.keys()), 38)
        union = clock | total
        resolved = {b: p for b, r in union.items() if (p := proof(r))}
        self.assertEqual(len(resolved.keys() & clock.keys()), 19)
        self.assertEqual(len(resolved.keys() & total.keys()), 20)
        self.assertEqual(len(resolved), 23)
        for b, p in resolved.items():
            t = blc.parse(b)
            if p["path"] == "input":
                t = ((t, 0),)
            for _ in range(p["steps"]):
                t = beta(t)
            self.assertEqual(blc.encode(t), p["matched"])
            self.assertIn((p["note"], p["bound"]), [(n, g) for n, g, *_ in decide(t)])

    def test_aliases(self):
        ranks = {14337620, 19227993, 19230017}
        aliases = [proof(r) for r in previous("total37").values() if int(r["rank"]) in ranks]
        self.assertEqual(len(aliases), 3)
        self.assertEqual({a["matched"] for a in aliases}, {blc.encode(t) for t, k in census606.wide600.CASES.items() if k == 9528331})

    def test_guards(self):
        # The input wrapper only has one beta contraction before the real call.
        for t in (named(r"D (\a\b.b a a)"), named(r"D D")):
            vs = list(variants(t))
            self.assertLessEqual(len(vs), 26)
            for route, step, u in vs:
                if route == "input" and step == 0:
                    self.assertTrue(lam(u))
                    self.assertEqual(contract((u, 0)), (t, 0))
        for t in (named(r"\m.m m (\x.x (\a\b.b a x)) m"),
                  named(r"\m.m (\x.x x (\a\b.b a x)) m")):
            self.assertFalse(any(decide(t)))
        for t in towers615.SOURCES.values():
            self.assertTrue(any(decide(t)))
