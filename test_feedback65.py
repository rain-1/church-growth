"""Independently normalize the first few payloads under their binders."""
import unittest

from feedback65 import BITS, Y, block, check, launch, normal, source
from relay49 import contract, lam, pair, power
from verify_61 import closed, encode


def first(t):
    if pair(t) and lam(t[0]):
        return ()
    if isinstance(t, tuple):
        for i, sub in enumerate(t):
            path = first(sub)
            if path is not None:
                return (i,) + path
    return None


class Nesting(unittest.TestCase):
    def test_literal(self):
        check()
        for j in range(1, 20):
            self.assertEqual(len(encode(source(j))), 57 + 4*j)
        with self.assertRaises(ValueError):
            launch(BITS[1])
        with self.assertRaises(ValueError):
            source(0)

    def test_append(self):
        for n in (1, 2, 3, 5):
            term = power(Y, n, 1),
            self.assertTrue(closed(term))
            self.assertFalse(normal(term))
            for _ in range(200):
                path = first(term)
                if path is None:
                    break
                term = contract(term, path)
            self.assertEqual(term, block(n))
            self.assertIsNone(first(term))


if __name__ == "__main__":
    unittest.main()
