from unittest import TestCase

from swap649 import beta_floor, check_colour, pure, w2


class Swap(TestCase):
    def test_colours(self):
        check_colour()
        for a in range(40):
            for b in range(40):
                c = pure(a, b, 12)
                self.assertEqual(c % 2, (a % 2)*(1-b % 2))

    def test_short_count(self):
        self.assertEqual(pure(12, 2, 4), 8)
        self.assertEqual(pure(12, 2, 24), 0)

    def test_countdown(self):
        for n in range(4, 14, 2):
            for t in (n, n+2):
                for b in (beta_floor(n), beta_floor(n)+2):
                    state = ("N", 0)
                    for i in range(n*t*t//2+5):
                        self.assertEqual(w2(n, t, i, b), state)
                        tag, h = state
                        if tag == "N":
                            state = "L", n*t*t
                        elif tag in ("L", "L+"):
                            state = ("L+", h-2) if h > 2 else ("Y+", 2*b-1)
                        elif tag == "Y+":
                            state = ("Y+", h-2) if h > 1 else ("W+", 0)
                    end = n*t*t//2+b
                    self.assertEqual(w2(n, t, end, b), ("Y+", 1))
                    self.assertEqual(w2(n, t, end+1, b), ("W+", 0))

    def test_refusal(self):
        self.assertEqual(w2(4, 4, 32), ("L+", 2))
        for args in ((4, 4, 33), (4, 4, 33, 2), (4, 4, 33, 3), (5, 6, 3), (6, 4, 2)):
            with self.assertRaises(ValueError):
                w2(*args)
