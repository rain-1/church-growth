"""Small independent checks for report 593."""
import unittest

from atlas import numeral
from self593 import D, I, SWAP, ZERO, decide, growth, replay
from shortlist35 import nf


def padded(s, j):
    slot = s - j
    result = (slot, (slot, 0))
    for _ in range(s):
        result = (result,)
    return result


class SelfTests(unittest.TestCase):
    def test_archive(self):
        replay()

    def test_padding(self):
        for s in range(3, 10):
            for j in range(1, s - 1):
                a = padded(s, j)
                b = padded(3*s-4, s-1) if j == 1 else padded(s-1, j-1)
                self.assertEqual(nf((a, a)), b)
                self.assertEqual(growth((((0, D), a),)), ("-", "-"))
        self.assertIsNone(growth((((0, D), padded(2, 1)),)))

    def test_swaps(self):
        for i in range(1, 7):
            for a in (numeral(i), (numeral(i),)):
                self.assertEqual(nf((SWAP, (SWAP, a))), a)
        # One leading binder does not suffice.
        self.assertNotEqual(nf((SWAP, (SWAP, I))), I)

    def test_weak_head(self):
        self.assertEqual(decide(((D, D),)), "diverge")
        self.assertEqual(decide(((0, (D, D)),)), "full")
        self.assertNotEqual(decide(((D, ZERO),)), "diverge")
        self.assertNotEqual(decide(((D, I),)), "diverge")
