from unittest import TestCase

from square635 import check, countdown, product


class Square(TestCase):
    def test_examples(self):
        check()

    def test_reset(self):
        for q in range(4, 40, 2):
            for r in range(q+8, q+40, 2):
                h = r-3
                for _ in range(q-2):
                    h = product(2, h, 4)
                self.assertEqual(h, countdown(2, q, r))
                self.assertGreater(h, 2)

    def test_three(self):
        for i in range(3, 32):
            for r in range(40, 60, 2):
                h = r+i%2
                for d in (1, 3):
                    self.assertEqual(product(i, h-d, 4), 0)
                    self.assertEqual(countdown(i, 4, r), i-1)

    def test_refuse(self):
        with self.assertRaises(AssertionError):
            countdown(2, 8, 8)
        with self.assertRaises(AssertionError):
            countdown(3, 5, 16)
