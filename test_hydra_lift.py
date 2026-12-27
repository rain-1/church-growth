"""Parametric replay for note 329."""
import unittest

import hydra_forcing as hf
import hydra_lift as hl
import hydra_stack as hs


class Lift(unittest.TestCase):
    def test_common_diagram(self):
        a, b = hl.check_diagram()
        self.assertEqual(a, hf.witness())
        self.assertEqual(b, hl.diagram(1))
        for j in (0, 1, 2, 10, 1000):
            final = list(hl.pair_script(hf.SCRIPT, j))[-1].after
            self.assertTrue(hf.contains(hl.diagram(j), final))

    def test_six_way_obstruction(self):
        self.assertEqual(hl.check(), hf.simultaneous(hs.initial(5, 3)))
        for j in (0, 1, 99):
            rows = hl.check(3, j)
            self.assertEqual([x[-1] for (_, x), _, c, *_ in rows if not c],
                             [1+j]*3)
            self.assertEqual([x[0] for x, _, c, *_ in rows if not c], [4, 2, 4])
            self.assertEqual([d for _, _, _, d, *_ in rows],
                             [15, 19, 21, 38, 47, 10])

    def test_wide(self):
        for m in range(4, 8):
            rows = hl.check(m, 1)
            self.assertEqual(len(rows), {4: 8, 5: 8, 6: 9, 7: 9}[m])
            self.assertTrue(all(x[-1] >= 2 for (_, x), _, *_ in rows))
            # Directly check the same inequalities at a larger offset.
            observed = set()
            j = 14
            for line in hf.WIDE.read_text().splitlines():
                for e in hl.pair_script(line, j):
                    for x, y, cost, p, q in e.edges(m):
                        observed.add((x, y, cost, len(e.path), len(p), len(q)))
            self.assertTrue(set(hl.check(m, j)) <= observed)

    def test_reject(self):
        for u, v in [(hs.leaf(1), hs.leaf(1)), (hs.leaf(0), hs.leaf(2)),
                     (hs.initial(2, 1), hs.leaf(3))]:
            with self.assertRaises(ValueError):
                hl.together(u, v)
        with self.assertRaises(ValueError):
            list(hl.pair_script("36", 0))
        for m, j in [(2, 0), (3, -1), (8, 0)]:
            with self.assertRaises(ValueError):
                hl.check(m, j)


if __name__ == "__main__":
    unittest.main()
