from unittest import TestCase

import blc
from square644 import SOURCE, Table, bare, check, source


def many(f, p, a):
    for _ in range(p):
        a = f, a
    return a


def beta(f, a):
    # All arguments substituted below are closed.
    return blc.subst(f[0], a)


class Square(TestCase):
    def test_source(self):
        self.assertEqual(blc.encode(source()), SOURCE)
        self.assertEqual(len(SOURCE), 37)

    def test_power_rule(self):
        m = ((many(1, 10, 0),),)
        _, g = beta(source(), m)
        w = [g]
        for _ in range(5):
            w.append(beta(g, w[-1]))
        for i in range(2, 6):
            for j in range(1, 5):
                p = 10
                q = (many(w[j], p, 0),)
                a, b = beta(w[i], q)
                self.assertEqual(a, q)
                c, d = b
                self.assertEqual(c, (q, m))
                self.assertEqual(d, w[i-1])
                self.assertEqual(beta(a, (beta(q, m), d)),
                                 many(w[j], p, (many(w[j], p, m), w[i-1])))

    def test_gap(self):
        for n in range(10, 52, 2):
            w = n**(n+1)
            for s in range(8):
                v = w*n**s
                if s:
                    self.assertLess((2*w-2*v)*(n-1)+n*v, 0)
                    self.assertGreaterEqual(2*w+(n-3)*v-2, 8)
                else:
                    self.assertGreaterEqual((n-1)*n-2, 8)
                for q in (n, n**2, w, v):
                    for z in (n*q, n*n*q):
                        drops = z-q-3
                        self.assertGreaterEqual(n+3*(q-2)+drops, z)
                        self.assertEqual((z-q-2) % 2, 0)

    def test_periods(self):
        for n in range(10, 52, 2):
            for e in range(1, 21):
                p = n**e
                self.assertEqual(p % 3 == 0, n % 3 == 0)
                for f in range(1, 21):
                    t = n**f
                    if p % 3 == 0:
                        self.assertEqual((t+p-1) % 3, 2)
                        self.assertEqual((t+p-1) % 2, 1)
                        self.assertNotEqual((t-1) % 2, 0)
                        self.assertNotEqual((p-1) % 2, 0)

    def test_bare(self):
        t = check()
        self.assertEqual(t.collisions,
                         {(1, 1), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 3)})
        self.assertEqual([[bare(i, j) for j in range(1, 5)] for i in (1, 3)],
                         [[None, 0, 2, 3], [None, 0, None, 3]])

    def test_first_missing_case(self):
        t = Table()
        for d in range(2, 6):
            t.extend(d)
        with self.assertRaises(AssertionError):
            t.repeat(1, 4)
        with self.assertRaises(AssertionError):
            bare(1, 5)

    def test_no_circular_lookup(self):
        t = Table()
        t.extend(2)
        t.cells.remove((2, 2))
        with self.assertRaises(AssertionError):
            t.extend(3)
