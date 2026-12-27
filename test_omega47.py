import csv
from collections import Counter
from itertools import product
from math import comb
import unittest

from ait_replay import output
from atlas import numeral
import blc
import epsilon
import gamma_steps
from last_loss import contract
import neighbors47 as nb
import omega47 as om
import polymorphic
import tromp_ladder


def normalize(t):
    for _ in range(5000):
        v = contract(t)
        if v is None:
            return t
        t = v
    raise TimeoutError("small test reduction exceeded budget")


def veblen(a):
    """Translate a Cantor form into the independent notation of note 222."""
    return tuple((veblen(e),) for e in a)


class Bounds(unittest.TestCase):
    def test_programs(self):
        for factors in [(0,), (0, 0), ((0, 0),), (((0, 0), 0), (0, 0)), (0, 0, 0)]:
            p = polymorphic.program(factors)
            proof = om.recognize(blc.parse(blc.encode(p)))
            self.assertEqual(proof.clock.leaves, sum((len(blc.encode(q))+2)//4 for q in factors))
            for n in range(2):
                self.assertEqual(normalize((p, numeral(n))), numeral(n))
        for t in (tromp_ladder.program(), epsilon.program(), polymorphic.H,
                  polymorphic.program(()), ((polymorphic.program()[0], 0),)):
            self.assertIsNone(om.recognize(t))

    def test_stack_comparisons(self):
        p = om.recognize(polymorphic.program())
        q = om.recognize(polymorphic.program((0, 0)))
        self.assertIsNone(p.below_epsilon_program(epsilon.program("copy")))
        self.assertIsNone(p.below_epsilon_program(epsilon.program("original", ((0, 0),))))
        self.assertIsNone(p.below_epsilon_program(epsilon.force(epsilon.program("copy", (0, 0)))))
        for family in epsilon.FAMILIES:
            other = epsilon.program(family, (0, 0))
            self.assertTrue(p.below_epsilon_program(other))
            self.assertIsNone(q.below_epsilon_program(other))
        self.assertTrue(q.below_epsilon_program(epsilon.program("copy", ((0, 0),))))

    def test_clocks(self):
        # Check the feedback clock n^v first, then expose all 16 repetitions
        # for X_1 at n=2 by using a rigid step variable.
        for n, m in [(2, 2), (2, 3), (3, 2)]:
            v = n**m
            self.assertEqual(output(numeral(m), n, n), n**v)
        m = numeral(2)
        x1 = polymorphic.H, m
        # X_1 f M = (M M M) f M reduces under lambda f to f^[16] M.
        t = m
        for _ in range(16):
            t = (0, t)
        self.assertEqual(normalize((((x1, 0), m),)), (t,))
        # Compare two small projections with the corresponding open words.
        for p in (2, 3):
            y = numeral(p)
            self.assertEqual(output(y, 2, 2), 2**(2**p))
            projected = 0
            for _ in range(p):
                projected = (0, projected)
            self.assertEqual(normalize((((y, 0), 0),)), (projected,))


class Degrees(unittest.TestCase):
    def test_notation(self):
        self.assertEqual(om.add(om.ONE, om.tower(1)), om.tower(1))
        self.assertEqual(om.add(om.tower(1), om.ONE), (om.ONE, om.ZERO))
        self.assertEqual(om.price((), om.ONE), om.tower(1) + om.ONE * 5)
        self.assertEqual(om.price((), om.tower(2)), om.tower(2) + om.ONE * 5)
        for i in range(1, 7):
            a, b = om.atom(i), om.tower(i)
            self.assertEqual(gamma_steps.compare(veblen(a), veblen(b)), -1)
            self.assertEqual(gamma_steps.step(gamma_steps.theta(1), i+1), veblen(om.tower(i+1)))
        self.assertEqual(om.audit(50), 100)
        for a, b in [(-1, -1), (2, 0), (0, 1)]:
            with self.assertRaises(ValueError):
                om.ceiling(a, b)

    def test_mixed_words(self):
        for j in range(1, 6):
            for prefix in product(range(j+1), repeat=4):
                letters = (*prefix, j)
                eta = om.word(letters)
                self.assertLess(eta, om.atom(j+1))
                for h in range(j+1):
                    degree, cost = om.action(j+2, eta, h+1, om.atom(h))
                    self.assertLess(cost, om.tower(j+2, om.atom(j+1)))
                    self.assertEqual(cost, om.action(h+1, degree, 0)[1])

    def test_cost_of_the_three_projections(self):
        sample = (om.ZERO, om.ONE, om.tower(1), om.atom(3), om.tower(6))
        for i in range(1, 6):
            h = i-1
            r = i+3
            # Several occurrences at the largest lower degree.
            eta = om.word([h]*6) if h else om.ZERO
            for s in range(1, r):
                for d in range(s):
                    for beta, gamma in product(sample, sample if d else (om.ZERO,)):
                        sigma, _ = om.action(r, om.atom(i), s, beta)
                        final, theta = om.action(s, sigma, d, gamma)
                        smaller, cost = om.action(r, eta, s, beta)
                        self.assertLess(smaller, sigma)
                        self.assertLess(cost, theta)
                        actual, cost = om.action(s, smaller, d, gamma)
                        self.assertLess(cost, theta)
                        self.assertLessEqual(actual, final)
                        if d > i:
                            _, cost = om.action(d, gamma, i, om.atom(h))
                            self.assertLess(cost, theta)
                        elif d:
                            self.assertLess(om.tower(d, gamma), theta)


def independent_count(bits, p):
    # With L leaves the length is 10+4p+4L+sum(indices).
    total = 0
    for length in range(3, 10):
        shapes = comb(2*(length-1), length-1) // length
        for tail in product(range(3), repeat=length-1):
            if 1 in tail and 2 in tail and 10+4*p+4*length+sum(tail) <= bits:
                total += shapes
    return total


class Neighborhood(unittest.TestCase):
    def test_sizes(self):
        counts = Counter(p for f, p in nb.family())
        self.assertEqual(counts, {p: independent_count(49, p) for p in (2, 3)})
        self.assertEqual(counts, {2: 11654, 3: 1604})
        for f, p in nb.family(41):
            if p == 2:
                self.assertEqual([nb.read(f, n) for n in (0, 1, 2, 5)], ["shape"]*4)

    def test_recognizer(self):
        for f in [polymorphic.program(), epsilon.program(), numeral(0), numeral(1),
                  epsilon.term(r"\m.m (\g\a\y.g a y) m m"),
                  epsilon.term(r"\m.m (\g\a\y.y g a (\x.x)) m m m")]:
            self.assertEqual(nb.classify(f), "")
        for f in [tromp_ladder.program(),
                  epsilon.term(r"\m.m (\g\a\y.y (g (a y) y)) m m m"),
                  epsilon.term(r"\m.m (\g\a\y.(g a y) g a y) m m m")]:
            self.assertEqual(nb.classify(f), "map")
            self.assertEqual([output(f, n) for n in range(2)], [0, 1])

    def test_archive(self):
        with nb.OUT.open() as f:
            data = list(csv.DictReader(f))
        self.assertEqual([r["program"] for r in data], [blc.encode(t) for t, p in nb.family() if p == 3])
        self.assertEqual(Counter(r["n2"] for r in data), {"shape": 923, "cycle": 7, "32+": 35, "?": 639})
        self.assertEqual(Counter(r["n2"] for r in data if r["theorem"]), {"?": 209, "32+": 18})
        for r in data:
            self.assertEqual(nb.classify(blc.parse(r["program"])), r["theorem"])
        for r in data[::37]:
            self.assertEqual(nb.read(blc.parse(r["program"]), 2), r["n2"])
        self.assertEqual(nb.read(polymorphic.program(), 2, budget=3), "?")
        self.assertEqual(nb.read(numeral(0), 3), "shape")
