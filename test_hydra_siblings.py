"""Short regressions for the waiting-sibling compilers of 539, 543, 544."""
import unittest

import buchholz as b
import check_buchholz
import hydra_buchholz as h
import hydra_fifth as fifth
import hydra_fourth as fourth
import hydra_siblings as sib
import hydra_stack as hs
from hydra_projection import M, append


def row(i, depth, unit=False):
    a = ((0, ()),) if unit else ()
    for _ in range(depth):
        a = ((i, a),)
    return ((0, a),)


class Projections(unittest.TestCase):
    def test_return_and_reuse(self):
        for n in (5, 6):
            i = n-4
            v = append(M, M, M)
            for source, depth, unit in ((fourth, 4, True), (fifth, 5, False)):
                with self.subTest(n=n, depth=depth):
                    p, items = source.project(n, 3, v)
                    goal = b.step(row(i, depth, unit), 3)
                    self.assertEqual(h.value(items), goal)
                    for x in (2, 4, 3):
                        items, _ = p.step(items, i, x)
                        goal = b.step(goal, x)
                        self.assertEqual(h.value(items), goal)
                    with self.assertRaises(ValueError):
                        check_buchholz.verify(hs.apply(fourth.generator(i), v),
                                              p.tree, p.log[1:], n, 2)

    def test_launch(self):
        for zeros in (0, 7):
            p = fourth.launch(5, zeros)
            self.assertEqual(p.tree, h.chain(0, 3, append(fourth.generator(1), *((M,)*zeros))))

    def test_one_node_lower_carry(self):
        items = (fifth.Item(0, (fifth.four(2, fifth.Item(1, (), 1)),)),)
        proof = fifth.Proof(hs.apply(sib.listing(items, 2), M), 2)
        out, kind = proof.step(items, 2, 3)
        self.assertEqual(kind, "carry through top")
        self.assertEqual(h.value(out), b.step(h.value(items), 3))

    def test_unfunded(self):
        for compile_code in (fourth.project, fifth.project):
            with self.assertRaises(ValueError):
                compile_code(5, 5**5+1)


if __name__ == "__main__":
    unittest.main()
