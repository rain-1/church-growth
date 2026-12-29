"""Confirm report 460's two contextual reductions using literal paths."""
import unittest

from descent68 import BITS, M, T, app, check, head, inner, opening, out, r, w, z
from relay49 import contract, lam, spine


def inside(t, path, n):
    for _ in range(n):
        sub = t
        for i in path:
            sub = sub[i]
        h, *args = spine(sub)
        if not lam(h) or not args:
            raise ValueError("missing head redex")
        t = contract(t, path + (0,)*(len(args)-1))
    return t


class Descent(unittest.TestCase):
    def test_bits(self):
        check()
        with self.assertRaises(ValueError):
            opening(BITS[:-1])

    def test_copy(self):
        for b in (1, M, T):
            for i in (1, 2):
                h = w(i), b
                t = inside(r(h), (), 10)
                self.assertEqual(t, out(h, inner(h)))
                t = inside(t, (0, 1), 22 if i == 1 else 11)
                if i == 1:
                    self.assertEqual(t, out(h, app(r(b), b, M, M, b, M)))
                else:
                    self.assertEqual(t, out(h, app(r(h), b, M)))

    def test_descent(self):
        for i in range(1, 11):
            self.assertEqual(head(z(i+1, 1), 5), z(i, (w(i), 1)))


if __name__ == "__main__":
    unittest.main()
