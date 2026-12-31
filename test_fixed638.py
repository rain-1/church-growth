from unittest import TestCase

from blocks_bound import named
from fixed638 import BIG, K, SOURCE, Loop, engine, even, odd, prove


class Reversals(TestCase):
    def test_syntax(self):
        for base in (SOURCE, (K, K)):
            self.assertEqual(prove(base), "below-L")
            self.assertEqual(prove((((base, (0, 0)), 0),)), "below-L")
            self.assertIsNone(prove(((base, named("D")),)))
            self.assertIsNone(prove((base,)))
        self.assertIsNone(prove(named(r"D (\a\b.b (a (\z.z a)) a)")))

    def test_even(self):
        data = [even(r) for r in range(0, 12, 2)]
        self.assertEqual([x[0] for x in data], [6, 6, 5, 6, 7, 5])
        self.assertEqual(sum(x[1] for x in data), 229)
        self.assertEqual(data[4][2], {((4, 20, 0, d), 4) for d in (0, 2, 3)})

    def test_marked_bounds(self):
        _, _, t, _ = engine(8, cap=BIG)
        for i in (-1, 400, BIG-31, BIG+1):
            with self.assertRaises(AssertionError):
                t(i)

    def test_odd(self):
        for r in range(1, 12, 2):
            c = odd(r)
            m, f, t, mul = engine(r)
            # Direct finite cross-checks beyond the induction bases.
            for j in range(20, 43):
                self.assertEqual(mul(mul(m, t(2)), t(j)), mul(m, t(1)))
            with self.assertRaises(Loop):
                mul(f[7], t(14+c))
            if r % 3 == 1:
                self.assertEqual(mul(f[7], t(27)), mul(m, f[6]))
                self.assertEqual(mul(f[7], t(30)), mul(m, t(28)))
            else:
                self.assertEqual(mul(f[7], t(17+c)), m)
