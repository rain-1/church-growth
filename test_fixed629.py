"""Residue certificates and finite checks of the inductive tables in 629."""
import unittest

from fixed629 import check, odd_loop, products


class Fixed629(unittest.TestCase):
    def test_sources(self):
        check()

    def test_loops(self):
        self.assertEqual([odd_loop(i) for i in range(1, 12, 2)], [2, 6, 6, 4, 3, 3])

    def test_even_tables(self):
        for residue in range(0, 12, 2):
            m, r, mul = products(residue)

            def tower(x):
                values = [x]
                for _ in range(12):
                    values.append(("H", values[-1], 1))
                return values

            def long(v):
                a, b, q = v
                self.assertGreaterEqual(q, 12)
                self.assertEqual(q % 2, 0)
                return a, b

            y, z = tower(m), tower(r(r(m)))
            n = mul(m, m)
            b = mul(m, r(m))
            for i, u in enumerate(z):
                self.assertEqual(mul(u, r(m)), n)
                self.assertEqual(mul(u, b), n)
                for v in z:
                    self.assertEqual(mul(u, v), n)
                for v in y[2:]:
                    self.assertEqual(long(mul(u, v)), long(b))
                for a in (m, n):
                    if i == 0 or residue % 3 == 0:
                        self.assertEqual(long(mul(u, a)), long(b))
                    elif i == 1 and a == m and residue % 3 == 2:
                        self.assertEqual(long(mul(u, a)), long(mul(m, z[0])))
                    else:
                        self.assertEqual(mul(u, a), n)
                    self.assertEqual(mul(mul(m, u), a), n)
            for u in y[1:]:
                self.assertEqual(long(mul(u, r(m))), long(b))
                self.assertEqual(long(mul(u, b)), long(b))
                for v in y:
                    self.assertEqual(mul(u, v), n)


if __name__ == "__main__":
    unittest.main()
