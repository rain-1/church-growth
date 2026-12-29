"""Independent order checks, bounded discovery and mutation controls."""
import unittest
from itertools import product

from ladder49 import candidates, le, source
from remaining49 import reverse_check
from reset49 import Forest, Shape, discover, nested, replay


class ResetTests(unittest.TestCase):
    def test_syntax(self):
        source()
        reverse_check()
        for m in (4, 6, 8):
            nested(m, 3)

    def test_order(self):
        f = Forest()

        def intern(t):
            return f.cons(intern(t[0]), intern(t[1:])) if t else 0

        trees = list(candidates(5))
        for t in trees:
            for n in range(7):
                xs = tuple(t if j%2 == 0 else () for j in range(n))
                self.assertEqual(f.alt(n, intern(t)), intern(xs))
            for u in trees:
                self.assertEqual(f.le(intern(t), intern(u)), le(t, u))

    def test_discovery(self):
        found = list(discover((2, 4, 8)))
        self.assertEqual(found, [Shape(i, j) for i, j in product((2, 3), range(1, 5))])
        for k in (1, 16, 64):
            self.assertEqual(replay(k), k*(2*k+3))

    def test_reject(self):
        for shape in (Shape(3, 5), Shape(4, 4), Shape(1, 4)):
            with self.assertRaisesRegex(ValueError, "nonrepeatable"):
                replay(16, shape)
        for k in (2, 4, 8, 16):
            with self.assertRaisesRegex(ValueError, f"nonrepeatable at i={2*k+5} j=1"):
                replay(k, extra=2)
        for k, shape in ((0, Shape()), (2**24, Shape()), (4, Shape(3, 0))):
            with self.assertRaises(ValueError):
                replay(k, shape)


if __name__ == "__main__":
    unittest.main()
