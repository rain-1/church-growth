from unittest import TestCase

import blc
from blocks_bound import named
from more634 import SOURCE, J, K, OP, PARTIAL, RANK, finite, advance, prove, trap, verify
from ranges import program
from shortlist35 import nf


class Appends(TestCase):
    def test_syntax(self):
        self.assertEqual(blc.encode(SOURCE), program(37, RANK))
        for t in (J, SOURCE, (OP, (OP, J)), ((J, (0, 0)),)):
            self.assertEqual(prove(t), "below-L")
        for t in (OP, (OP, 0), named(r"(\x.x (x x)) (\a\b.a b (\c.c b))"),
                  named(r"\m.(\a\b.a b (\c.c a)) m m")):
            self.assertIsNone(prove(t))

    def test_open_identity(self):
        reverse = named(r"\a\b.b a")
        self.assertEqual(nf(((OP, 0), 1)), nf(((0, 1), (reverse, 0))))
        self.assertEqual(nf(((OP, (reverse, 0)), OP)),
                         nf(((0, (reverse, (reverse, 0))), (reverse, 0))))

    def test_trap(self):
        prefix, cycle = trap()
        self.assertEqual((len(prefix), len(cycle)), (9, 4))
        path = prefix+cycle
        self.assertEqual([advance(*x) for x in path], path[1:]+cycle[:1])

    def test_all_residues(self):
        checks = 0
        for n in [1, 3]+list(range(0, 60, 2)):
            out, count, _ = verify(n)
            checks += count
            self.assertEqual(out, [2, 1] if n%2 else [2, 1, 2])
        self.assertEqual(checks, 373118)

    def test_partial(self):
        self.assertEqual(blc.encode(PARTIAL), program(37, 18675781))
        for t in (PARTIAL, (K, K), (((K, K), (0, 0)),)):
            self.assertEqual(prove(t), "partial")
        self.assertIsNone(prove(K))
        finite()

    def test_partial_open(self):
        reverse = named(r"\a\b.b a")
        self.assertEqual(nf(((K, 0), 1)),
                         nf(((1, (0, (reverse, 1))), 0)))
        self.assertEqual(nf(((K, (reverse, 0)), 1)),
                         nf(((1, (0, 1)), (reverse, 0))))
