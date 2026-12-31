from unittest import TestCase

from blocks_bound import named
import more630 as m


class More630(TestCase):
    def test_examples(self):
        for k, t in m.SOURCE.items():
            self.assertEqual(m.prove(t), "below-L")
            self.assertEqual(m.blc.encode(t), m.program(37, k))

    def test_families(self):
        for text, expected in [
            (r"\m.m (m (\a.a (a (\b\c.m (a (m (c b))))))) (m m) m", "probe"),
            (r"\m.m (\a.a (\b\c.a (b c))) m m", None),
            (r"\m.m (\a.a (\b\c.m (c b))) m m", None),
            (r"\m.m (\a.a (\b\c.a (c b))) m", None),
            (r"\m.(\x.x x) (\a\b.a b (\c.c a) b) (m m) m", "period"),
            (r"\m.(\x.x x) (\a\b.a b (\c.c a) b) (\x.x) m", None),
        ]:
            self.assertEqual(m.family(named(text)), expected, text)

    def test_periods(self):
        splits, proofs = m.discover()
        self.assertEqual(splits, {(1, 4): 5, (3, 4): 5, (17, 20): 3})
        self.assertEqual(len(proofs), 14)
        for n in range(60):
            (proof,) = [p for (r, d), p in proofs.items() if n % d == r]
            self.assertEqual(m.certify(n, 60), proof)

    def test_incomplete(self):
        with self.assertRaises(m.Unknown):
            m.certify(17, 60, limit=5)
