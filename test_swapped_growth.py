import csv
from collections import Counter
from functools import cmp_to_key
from math import comb
from unittest import TestCase

import blc
import feedback_ladder
import landmarks
import mutual41
import ranges
import swapped_growth as sg
import tromp_ladder
from ait_replay import output
from atlas import numeral
from last_loss import contract
from symbolic import D, I
from test_ait import trees


def normal(t):
    for _ in range(5000):
        v = contract(t)
        if v is None:
            return t
        t = v
    raise AssertionError("unexpectedly long reduction")


def repeat(f, n, seed):
    for _ in range(n):
        seed = f, seed
    return seed


class Swapped(TestCase):
    def test_source(self):
        bits = ranges.program(41, sg.RANK)
        self.assertEqual(bits, "00010001101000010110110000101110100110110")
        self.assertEqual(sg.SOURCE, blc.parse(bits))
        self.assertEqual(sg.program(), sg.SOURCE)
        with open("results/strict41-finish.csv") as f:
            row, = [r for r in csv.DictReader(f) if r["program"] == bits]
        self.assertEqual((row["strict"], row["rule"]), ("yes", "swapped-application"))
        self.assertTrue(sg.certificate())

    def test_clocks(self):
        for size in range(1, 7):
            for q in trees(size):
                t = sg.program(q)
                self.assertEqual(blc.parse(blc.encode(t)), t)
                self.assertEqual(len(blc.encode(t)), 41 + 5*(size - 1))
                if normal(((q,), numeral(0))) == I:
                    self.assertIsNone(sg.recognize(t))
                    continue
                self.assertEqual(sg.recognize(t).leaves, size)
                self.assertEqual([output(t, x, limit=500_000) for x in (0, 1)], [0, 1])
                self.assertEqual(landmarks.recognize(t).family, "swapped")

    def test_controls(self):
        self.assertFalse(sg.valid_diagonal(lambda i, j: 1 if i == 5 else mutual41.step(i, j)))
        self.assertIsNone(sg.recognize(I))
        self.assertIsNone(sg.recognize((D, D)))
        self.assertIsNone(sg.recognize(((D, (((0, 0), sg.SWAP),)),)))
        self.assertIsNone(sg.recognize(((D, (((0, 1), ((1, 0),)),)),)))
        self.assertIsNone(sg.compare(sg.SOURCE, sg.program((0, 0))))
        self.assertIsNone(sg.compare(tromp_ladder.program((0, 0)), sg.SOURCE))
        with self.assertRaises(ValueError):
            sg.program((0, I))

    def test_clock_order(self):
        # All accepted trees with up to seven leaves. Compare every pair
        # against the positions obtained by sorting and grouping neighbors.
        programs = [sg.program(q) for size in range(1, 8) for q in trees(size)]
        accepted = [p for p in programs if sg.recognize(p)]
        self.assertEqual((len(programs), len(accepted)), (197, 60))
        accepted.sort(key=cmp_to_key(lambda a, b: sg.compare(a, b).even))
        positions = [0]
        for a, b in zip(accepted, accepted[1:]):
            positions.append(positions[-1] + int(sg.compare(a, b).even != 0))
        self.assertEqual(Counter(Counter(positions).values()), {1: 14, 2: 11, 3: 4, 4: 3})
        for i, a in enumerate(accepted):
            for j, b in enumerate(accepted):
                sign = (positions[i] > positions[j]) - (positions[i] < positions[j])
                race = sg.compare(a, b)
                self.assertEqual((race.even, race.odd), (sign, sign))

    def test_diagonal_and_clocks(self):
        # T is held rigid inside F. This isolates both clock derivations
        # without attempting the ensuing astronomical arithmetic.
        t = -1
        for m in (2, 3):
            M = numeral(m)
            f = (((0, M), (t, 0)),)
            self.assertEqual(normal((f, f)), normal(repeat((t, M), m**m, (t, f))))
            for u in (2, 3):
                N = numeral(u)
                self.assertEqual(normal(((f, N), (N, f))),
                                 normal(repeat((t, N), m**u, (N, f))))
                T = (sg.SWAP,)
                self.assertEqual(normal(((T, N), -2)), repeat(-2, u+1, N))
                self.assertEqual(normal(((T, N), (N, -2))), repeat(-2, u*(u+1), N))
                self.assertEqual(output(T, m, 1), m)
        self.assertEqual(output((sg.SWAP,), 2, 2), 256)

    def test_even_returns(self):
        # Independent check well past the cutoff of the hand proof.
        for h in range(1, 3001):
            step = lambda j: mutual41.step(h, j)
            self.assertEqual(step(step(0)), 0)
            self.assertIn(0, (step(h), step(step(h))))
            self.assertEqual(sg.row_window(2*h), (2*h*(2*h+1)+1, 2*h*(2*h+1)+5))

    def test_budget_polynomials(self):
        self.assertTrue(sg.budgets())
        for key in sg.margins(6):
            coeff = list(sg.newton([sg.margins(x)[key] for x in range(6, 13)]))
            for x in (6, 7, 17, 100, 10**40):
                self.assertEqual(sum(a * comb(x-6, j) for j, a in enumerate(coeff)),
                                 sg.margins(x)[key])
        for u in range(3, 202, 2):
            lo, hi = sg.triple_window(u)
            self.assertIn(u*(u+1) - 3*lo, (0, 2))
            self.assertGreaterEqual(lo, u+1)
            self.assertLess(hi, u**3)
        with self.assertRaises(ValueError):
            sg.row_window(3)
        with self.assertRaises(ValueError):
            sg.triple_window(2)

    def test_windows(self):
        for n in range(2, 100, 2):
            self.assertEqual(sg.window(n), sg.Window("omega+1", n+1, n+2, n))
            self.assertEqual(sg.window(n), sg.window(n+1))
            self.assertEqual(sg.window(n+1, record=False), sg.Window("7", n+2, n+3, n+1))
        with self.assertRaises(ValueError):
            sg.window(1, record=False)
        b = landmarks.recognize(sg.SOURCE)
        self.assertIn("record index", b.interval())
        self.assertEqual([b.compare(k) for k in ((0, 1), (1, 1), (2, 1), "diag")],
                         [1, 1, -1, -1])

    def test_races(self):
        s = sg.SOURCE
        h = feedback_ladder.program(1)
        r = tromp_ladder.program()
        self.assertEqual(ranges.rank(blc.encode(r)), 212276627)
        for t, signs in [(h, [0, 0, 1, -1, 1, -1, 1]), (r, [0, 0, 1, -1, -1, -1, -1])]:
            race = sg.compare(s, t)
            self.assertEqual(sg.compare(t, s), race.reverse())
            self.assertEqual([race.sign_at(i) for i in range(len(signs))], signs)
        large = sg.program(((0, 0), 0))
        self.assertEqual(sg.compare(large, s), sg.Race(1, 1))
        self.assertEqual(sg.compare(s, s), sg.Race(0, 0, 2))
        for t in (s, large):
            for k, sign in ((0, 1), (2, -1), (5, -1)):
                self.assertEqual(sg.compare(t, feedback_ladder.program(k)).sign_at(6), sign)
        other = feedback_ladder.program(1, (0, (0, 0)))
        self.assertEqual(sg.compare(s, other), sg.Race(1, -1, 6))
        self.assertEqual(sg.compare(large, other), sg.Race(1, 1, 6))
        self.assertIsNone(sg.compare(s, other).sign_at(4))
