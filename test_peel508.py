"""Independent finite reductions and inference tests for note 508."""
import unittest

import blc
from atlas import numeral
from fold499 import U
from last_loss import contract
from peel508 import CLONE, prove, search
from ranges import program
from shortlist35 import nf
from symbolic import D, I


def source(rank):
    return blc.parse(program(38, rank))


def stack(i):
    body = 0
    for _ in range(i):
        body = body, (1,)
    return (body,)


class Peel(unittest.TestCase):
    def test_stack(self):
        for i in range(1, 6):
            for j in range(1, 6):
                self.assertEqual(nf((stack(i), stack(j))), stack(j))
        a, b, c = map(source, (22235532, 30045384, 32954049))
        for t in (a, b, c):
            self.assertEqual(prove(t), "stack")
            self.assertIsNone(search(t, stacks=False))
        for n in range(1, 4):
            m = numeral(n)
            self.assertEqual(nf((b, m)), stack(n))
            self.assertEqual(nf((c, m)), (m,) if n % 2 else m)
            self.assertEqual(nf(((a, m), stack(1))), stack(1))

    def test_clone(self):
        g = CLONE
        loop = ((g, g), g)
        self.assertEqual(contract(contract(loop)), loop)
        for k in range(1, 6):
            body = 0
            for _ in range(k + 1):
                body = body, 0
            self.assertEqual(nf(((numeral(k), g), g)), (body,))
        f = source(30063474)
        self.assertEqual(prove(f), "clone")
        self.assertIsNone(search(f, stacks=False))
        # A clone exclusion need not imply divergence before further probes.
        eta = ((((f, 1), 0),),)
        self.assertEqual(prove(eta), "clone")
        self.assertEqual(len(contract((eta, numeral(4)))), 1)
        self.assertEqual(nf((f, numeral(0))), I)
        self.assertEqual(nf((f, numeral(1))), D)
        # Stop just before the tower starts evaluating. Each remaining A
        # contributes the pending arguments G and M.
        for n in range(2, 6):
            m = numeral(n)
            t = f, m
            spine = m
            for _ in range(n + 1):
                spine = spine, m
            for _ in range(n - 2):
                spine = (spine, g), m
            for _ in range(3*n + 10):
                t = contract(t)
            self.assertEqual(t, spine)
            if n == 2:
                # Each right M exponentiates its index by the left index.
                index = n
                while spine != m:
                    self.assertEqual(spine[1], m)
                    spine = spine[0]
                    index = n ** index
                self.assertEqual(index, 65536)

    def test_compiler(self):
        for rank in (22418546, 25606052, 32113302):
            f = source(rank)
            self.assertEqual(prove(f), "compiler")
            self.assertIsNone(search(f, compile_words=False))
            self.assertIsNone(search(f, budget=0))

    def test_decline(self):
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(prove((D, D)))
        self.assertIsNone(prove(U))


if __name__ == "__main__":
    unittest.main()
