from unittest import TestCase

from even642 import BASES, countdown, products, prove


class EvenReversals(TestCase):
    def test_syntax(self):
        for t in BASES:
            self.assertEqual(prove(t), "below-L")
            self.assertEqual(prove(((t, (0, 0)),)), "below-L")
            # An extra operand can consume a nonnumerical result.
            self.assertIsNone(prove((((t, 0), 0),)))
            self.assertIsNone(prove(((t, (0,)),)))

    def test_countdown(self):
        self.assertEqual(countdown(10, 10**10+12), 10**10+12-831)
        with self.assertRaises(AssertionError):
            countdown(12, 72)
        with self.assertRaises(AssertionError):
            countdown(15, 16**16)

    def test_long_left(self):
        cap, mul = products()
        for i in range(1, 21):
            x = (8,)*i + (40,)
            for j in range(21):
                y = (10,)*(j+1)
                z = mul(x, y)
                self.assertGreaterEqual(z[-1], min(cap, x[-1]+y[-1]))
                if i % 2:
                    self.assertIn(len(z), (1, i))
                else:
                    self.assertEqual(len(z), i if j % 2 else 1)

    def test_balanced(self):
        cap, mul = products()
        for i in range(2, 21):
            x = (8,) + tuple(min(cap, 8*k) for k in range(1, i+1))
            for j in range(2, min(2*i, 20)+1):
                y = (10,) + tuple(min(cap, 10*k) for k in range(1, j+1))
                if i <= 2*j:
                    self.assertEqual(len(mul(x, y)), i if (i+j) % 2 else 1)
        # Without the count premise A_2 can run out of appends.
        self.assertEqual(len(mul((8,)*3, (8,)*13)), 5)
