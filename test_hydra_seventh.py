"""Regression tests for the two low positions in report 549."""
import unittest

import buchholz as b
import check_buchholz
import hydra_buchholz as h
import hydra_fourth as fourth
import hydra_seventh as seventh
import hydra_siblings as sib
import hydra_stack as hs
from hydra_projection import M, append


class LowEntry(unittest.TestCase):
    def test_return_and_reuse(self):
        for n in (5, 6):
            i = n-4
            v = append(M, M, M)
            p, items = seventh.project(n, 3, v)
            goal = b.step(seventh.row(i), 3)
            self.assertEqual(h.value(items), goal)
            for x in (2, 4, 3, 2):
                items, _ = p.step(items, i, x)
                goal = b.step(goal, x)
                self.assertEqual(h.value(items), goal)
            with self.assertRaises(ValueError):
                check_buchholz.verify(hs.apply(fourth.generator(i), v),
                                      p.tree, p.log[1:], n, 2)

    def test_waiting_siblings(self):
        for r in range(1, 7):
            with self.subTest(r=r):
                body = ()
                for _ in range(r):
                    body = (seventh.Item(2, body),)*2
                items = (seventh.Item(0, body),)*2
                p = seventh.Proof(hs.apply(sib.listing(items, 2), M), 2)
                out, kind = p.step(items, 2, 3)
                self.assertEqual(kind, "top "+str(r))
                self.assertEqual(h.value(out), b.step(h.value(items), 3))

    def test_lower_reset(self):
        items = (seventh.Item(0, (seventh.six(2, seventh.Item(1, (), 1)),)),)
        proof = seventh.Proof(hs.apply(sib.listing(items, 2), M), 2)
        out, kind = proof.step(items, 2, 3)
        self.assertEqual(kind, "carry through top")
        self.assertEqual(h.value(out), b.step(h.value(items), 3))

    def test_unsupported(self):
        for n, x in ((4, 2), (5, 1), (5, 5**5+1)):
            with self.assertRaises(ValueError):
                seventh.project(n, x)


if __name__ == "__main__":
    unittest.main()
