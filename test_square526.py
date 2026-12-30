"""Independent finite reductions for both application grammars."""
import unittest

import blc
import slot527
import square526
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import D, I, replace


def source(rank):
    return blc.parse(program(38, rank))


def wrap(k, t):
    for _ in range(k):
        t = (t,)
    return t


def projection(k):
    return (wrap(k, k),)


def iterate(f, p, a):
    for _ in range(p):
        a = (f, a)
    return a


def clock(p, q, s):
    tail = (iterate(1, q, wrap(s, s)),)
    return (iterate(0, p, tail),)


class Square(unittest.TestCase):
    def test_exact(self):
        f = clock(2, 1, 1)
        b = source(24667229)
        self.assertEqual(b, ((D, (0, f)),))
        self.assertTrue(square526.prove(b))
        self.assertIsNone(square526.prove(b, clocks=False))
        self.assertEqual(nf((b, numeral(0))), I)
        for n in range(1, 5):
            self.assertEqual(nf((b, numeral(n))), wrap(n + 1, projection(n + 1)))
        a = I
        for d in range(1, 7):
            for _ in range(2*d-1):
                a = nf((f, a))
            self.assertEqual(a, projection(d))

    def test_return(self):
        for p, q, s in ((1, 1, 3), (2, 1, 1), (1, 2, 1), (2, 2, 0)):
            f = clock(p, q, s)
            self.assertTrue(square526.prove(((D, (0, f)),)))
            for d in range(1, 5):
                self.assertEqual(nf((f, projection(d))), wrap(p*d, projection(q*d+s)))
                self.assertEqual(nf((f, wrap(d, I))), wrap(d-1, I))
            for j in (1, 2):
                k = q*j - s
                term = iterate(f, j*q, wrap(s, s))
                expected = wrap(-k, -k) if k <= 0 else iterate(f, k, 0)
                self.assertEqual(nf(term), nf(expected))

    def test_slot(self):
        for k, body in ((24668424, "a m a K"), (24669290, "a m K a"),
                        (24669349, "a K m a")):
            b = source(k)
            self.assertEqual(b, named(r"\m.D (m (\a." + body + "))"))
            self.assertTrue(slot527.prove(b))
            self.assertEqual(nf((b, numeral(0))), I)
            v = replace(b[0][1][1], numeral(1))
            self.assertEqual(nf((b, numeral(1))), (v,) if k == 24669349 else v)
        m = numeral(2)
        self.assertEqual(nf((source(24668424), m)), wrap(9, m))
        b = source(24669290)
        f = replace(b[0][1][1], m)
        self.assertEqual(nf((b, m)), nf(wrap(2, (numeral(4), f))))

    def test_safety(self):
        for rule in (square526.prove, slot527.prove):
            self.assertIsNone(rule(U))
            with self.assertRaises(ValueError):
                rule(0)
            # Scores are bounded even for a forced loop or a discarded loop.
            self.assertTrue(rule((D, D)))
            self.assertTrue(rule(named(r"\m.K m (D D)")))
        self.assertIsNone(slot527.prove(named(r"\m.D (m (\a.a a m a))")))
        self.assertIsNone(square526.prove(named(r"\m.D (m (\a.a (\b.a (b b))))")))

    def test_return_word(self):
        # G x = x K M x. First multiply Q_i by K, then supply M and Q_i.
        # Track the exact wrapper height on M. The exponent is never expanded.
        for n in range(2, 201):
            def height(i):
                if n % 3 == 1:
                    i = 2 + (i - 2) % ((n + 2) // 3)
                else:
                    i = min(i, n + 4)
                d = 0
                for _ in range(i - 2):
                    d = (n - 1 if not d else d if d < 3 else d - 3)
                return d

            i = n
            d = None
            for _ in range(n):
                if d is not None:
                    d = (n - 1 if not d else d if d < 3 else d - 3)
                elif (v := height(i)) < 2:
                    i *= n if v else n**n
                else:
                    d = v - 2
            if n in (2, 4) or n % 3 == 2:
                self.assertIsNone(d)
                self.assertEqual(i, {2: 16, 4: 4**17}.get(n, n**(n+1)))
            else:
                self.assertEqual(d, 1 if n % 3 else 2)

    def test_isolated_failures(self):
        b = source(24669293)
        self.assertEqual(b, named(r"\m.D (m (\a.m a K a))"))
        self.assertTrue(slot527.prove(b))
        self.assertEqual(nf((b, numeral(0))), I)
        for n in range(1, 11):
            m = numeral(n)
            f = replace(b[0][1][1], m)
            cycle, v = [], nf(named("K"))
            while v not in cycle:
                cycle.append(v)
                self.assertLessEqual(len(cycle), n + 4)
                v = nf((f, v))
            self.assertEqual(v, cycle[0])
            self.assertEqual(len(cycle), (n+1)//2 if n % 2 else n//2 + 2)
            v = cycle[(n*n) % len(cycle)]
            if n == 1:
                self.assertEqual(nf((b, m)), (nf(f),))
            elif n <= 3:
                answer = nf((v, (m, f)))
                for _ in range(n-1):
                    answer = nf((f, answer))
                self.assertEqual(nf((b, m)), answer)
            elif n == 4:
                self.assertEqual(v, cycle[0])
        hits = []
        for n in range(2, 501):
            seen, d = [], 0
            while d not in seen:
                seen.append(d)
                d = n - 1 if d == 0 else 2 if d == 1 else d - 2
            self.assertEqual(d, 0)
            if seen[n*n % len(seen)] == 0:
                hits.append(n)
        self.assertEqual(hits, [4, 12, 28])

    def test_two_clocks(self):
        from symbolic import K
        self.assertIsNone(slot527.finite_failures(source(24669290)))
        for k in range(1, 5):
            for s in range(1, 6):
                f = (((iterate(1, s, 0), K), 0),)
                term = ((D, iterate(0, k, f)),)
                if k == s == 1:
                    self.assertEqual(term, source(24669293))
                ds = slot527.finite_failures(term)
                self.assertIsNotNone(ds)
                expected = []
                for n in range(2, 4097):
                    p = n**s
                    period = (p+1)//2 if p % 2 else p//2 + 2
                    if p * n**k % period == 0:
                        expected.append(n)
                self.assertEqual(list(ds), expected)
