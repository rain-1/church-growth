"""Independent small checks of the word reduction and its ordinal estimates."""
from itertools import product
import unittest

import blc
import epsilon
import landmarks
import omega47
import polymorphic
import tromp_ladder
import word47 as w
from ait_replay import output
from atlas import numeral
from test_omega47 import normalize


def words(levels, max_length):
    return [t for d in range(1, max_length+1) for t in product(range(levels), repeat=d)]


class Reduction(unittest.TestCase):
    def test_exact(self):
        for j in range(6):
            for v in [(0,), (1, 0), (3, 1, 2)]:
                self.assertEqual(w.action(3, (j,), v), 1)
                self.assertEqual(w.action(3, (0, 0, j), v), 9)
            # X_1 z M = z^[16] M at n=2. Replace the endpoint by a rigid
            # variable and observe the actual beta normal form.
            m = numeral(2)
            observed = normalize(((((polymorphic.H, m), 0), m),))
            predicted = m
            for _ in range(w.action(2, (1, j), (0,))):
                predicted = (0, predicted)
            self.assertEqual(observed, (predicted,))
        self.assertEqual(w.action(2, (1, 0), (0, 0)), 65536)
        self.assertEqual(w.action(2, (1, 1), (0,), cap=17), 16)
        # Compare whole outputs at the few feasible boundary points.
        self.assertEqual(w.capped_index(2, 1, 10**6), 10**6)
        self.assertEqual(w.capped_index(1, 8, 999), 1)
        self.assertEqual(w.capped_index(2, 2, 123), 123)
        for args in [(0, (0,), (0,)), (1, (), (0,)), (2, (1,), (-1,))]:
            with self.assertRaises(ValueError):
                w.action(*args)

    def test_clipping(self):
        for q in range(1, 8):
            for n in range(2, 5):
                u, v = (0,)*q + (1,), (2, 0)
                for cap in (1, 9, 100):
                    self.assertEqual(w.action(n, u, v, cap=cap), min(cap, n**q))
        # A nontrivial zero block actually calls the residual word repeatedly.
        for cap in (16, 17, 100):
            self.assertEqual(w.action(2, (0, 1, 0), (0,), cap=cap), cap)
        for n in (1, 2):
            for u, v in product(words(3, 2), repeat=2):
                self.assertEqual(w.action(n, u, v, cap=7), min(7, w.action(n, u, v, cap=43)))

    def test_descent(self):
        self.assertEqual(sum(w.audit().values()), 57120)
        # Either endpoint can be the largest. The repeated prefix is free
        # only in the second word and only up to the final letter.
        for j in (0, 1, 3, 6):
            for h in (0, 2, 5):
                u, v = (0, 0, j), (h,)
                self.assertLess(w.rank(*w.transition(u, v, "iterate", 200)), w.rank(u, v))
                u = (1, j)
                for case in ("first", "second", "coefficient", "finish"):
                    child = w.transition(u, v, case, 200)
                    self.assertLess(w.rank(*child), w.rank(u, v))
                    self.assertLess(w.bound_index(*child), w.bound_index(u, v))

    def test_embedding(self):
        self.assertTrue(w.embeds((1, 2), (0, 2, 0, 3)))
        self.assertFalse(w.embeds((1, 2), (1, 2, 0)))
        family = words(3, 2)
        pairs = [(u, v) for u, v in product(family, repeat=2) if w.embeds(u, v)]
        vals = {(u, v): w.action(2, u, v, cap=64) for u, v in product(family, repeat=2)}
        for (u, a), (v, b) in product(pairs, repeat=2):
            self.assertLessEqual(vals[u, v], vals[a, b])

    def test_cut(self):
        for n in (16, 17, 35, 101):
            for j in range(2, 15):
                u = (j,)*(n+1)
                index = w.bound_index(u, (0,))
                self.assertEqual(index, (j,) + (j-1,)*(2*n) + (0,)*14)
                # F_{omega^j * 2}(2n+1) takes this first branch.
                branch = (j,) + (j-1,)*(2*n+1)
                self.assertLess(index + (0,), branch)
                self.assertLess((j, j, 0), (j+1,))


class Comparison(unittest.TestCase):
    def test_staircase(self):
        single = tromp_ladder.product_program
        double = polymorphic.program
        family = [single((0,)), double(), single((0, 0)), double((0, 0)),
                  single(((0, 0),), (0, 0)), double(((0, 0),)), epsilon.program("copy")]
        self.assertEqual([len(blc.encode(t)) for t in family], [41, 47, 45, 51, 49, 51, 77])
        for i, a in enumerate(family):
            for j, b in enumerate(family):
                if i == j == len(family)-1:
                    continue
                self.assertEqual(omega47.compare(a, b), (i > j)-(i < j))
        self.assertEqual(omega47.compare(double((0, (0, 0))), double(((0, 0), 0))), 0)
        self.assertIsNone(omega47.compare(double(), single(((0, 0),))))
        self.assertIsNone(omega47.compare(double(), epsilon.force(epsilon.program())))
        self.assertIsNone(omega47.compare(double(), (0,)))

    def test_consecutive_arguments(self):
        for factors in [(0,), (0, 0), ((0, 0),)]:
            p = omega47.recognize(omega47.program(2, factors))
            self.assertIn("G(2n-1) < index < G(2n)", p.describe())
            self.assertIsNone(p.compare_doubled_row(15, 30))
            for n in (16, 17, 41, 10**50):
                for x in (2, n, 2*n-1, 2*n, 2*n+1):
                    self.assertEqual(p.compare_doubled_row(n, x), 1 if x < 2*n else -1)
        self.assertIsNone(omega47.recognize(omega47.program(3)).compare_doubled_row(16, 30))
        for n in (16, 23, 50):
            for j in (3, 4, n-1, 500):
                for count in (1, 2*n, 1000):
                    self.assertEqual(w.audit_cut(n, j, count), 6)
        with self.assertRaises(ValueError):
            w.audit_cut(16, 2, 1)

    def test_place(self):
        for fs, sign in (((0,), -1), ((0, 0), 1), (((0, 0),), 1)):
            t = polymorphic.program(fs)
            p = landmarks.recognize(t)
            self.assertTrue(p.strict)
            self.assertEqual(p.compare("diag"), sign)
            self.assertEqual(p.compare((0,)*20 + (567,)), 1)

class MoreCopies(unittest.TestCase):
    def test_extra_descent(self):
        self.assertEqual(sum(w.audit(copies=3).values()), 72240)
        # With three or more copies the extra child exposes why the
        # coefficient two used in note 311 would be insufficient.
        parent = ((2, 0), (0,))
        child = w.transition(*parent, "extra", 100)
        self.assertGreater(w.rank(*child), w.rank(*parent))
        self.assertLess(w.rank(*child, 3), w.rank(*parent, 3))
        # Directly read the three-copy clock C_2 C_2 C_2 C_2.
        self.assertEqual(w.action(2, (1, 0), (0,), copies=3),
                         output(numeral(2), 2, 2, 2))
        self.assertEqual(w.action(2, (1, 0), (0,), copies=4, cap=70000), 70000)
        for u, v in product(words(3, 2), repeat=2):
            vals = [w.action(2, u, v, copies=c, cap=64) for c in range(2, 6)]
            self.assertEqual(vals, sorted(vals))

    def test_upper_branches(self):
        for j in range(2, 9):
            for b in (16, 23, 100):
                t = (j,)*(b+1)
                price = w.bound_index(t, (j,), 3)
                self.assertEqual(price, (j, j) + (j-1,)*(3*b) + (0,)*6)
                self.assertLess(price+(0,), (j, j) + (j-1,)*(3*b+1))
                self.assertLess(w.bound_index(t, (0,), 3), (j, j))

    def test_boundary_and_ordering(self):
        self.assertEqual(omega47.program(), polymorphic.program())
        for copies in range(2, 13):
            f = omega47.program(copies)
            self.assertEqual(len(blc.encode(f)), 35+6*copies)
            desc = omega47.recognize(f)
            self.assertEqual(desc.copies, copies)
            self.assertTrue(desc.strict)
            self.assertLess(omega47.compare(f, omega47.program(copies+1)), 0)
            self.assertLess(omega47.compare(f, tromp_ladder.product_program((0, 0))), 0)
            for fs in ((0,), (0, 0), ((0, 0),), ((0, 0), 0)):
                t = omega47.program(copies, fs)
                z = normalize((t, numeral(0)))
                self.assertIn(z, ((0,), numeral(0)))
                self.assertEqual(omega47.recognize(t).strict, z == numeral(0))
                self.assertEqual(normalize((t, numeral(1))), numeral(1))
                self.assertEqual(landmarks.recognize(t).compare("diag", eventual=True),
                                 -1 if fs == (0,) else 1)
        miss = omega47.program(3, ((0, 0),))
        self.assertIsNone(omega47.compare(miss, polymorphic.program()))
        self.assertIsNone(landmarks.recognize(miss).compare("diag"))
        with self.assertRaises(ValueError):
            omega47.program(1)
        with self.assertRaises(ValueError):
            omega47.program(3, ())
