"""Replay the guard synthesis examples and optional finite stress test."""
import unittest

import blc
import guard503 as g
from atlas import numeral


class Guards(unittest.TestCase):
    def test_tables(self):
        for size, total in ((3, 8362), (4, 34604)):
            _, _, need, tables = g._pack(size)
            self.assertEqual(len(tables), total)
            for i, t in enumerate(tables):
                for a in range(1, size):
                    b = t[0][a]
                    if b < size:
                        self.assertTrue(g._stable(t[a], t[b]))
                        if need[b] & (1 << i):
                            self.assertTrue(need[a] & (1 << i))

    def test_examples(self):
        examples = (
            ('00011001011000010110100001101000001110', 'guard012003111'),
            ('00011001010110000001011100110101101010', 'guard0123111101012121'),
        )
        for bits, answer in examples:
            self.assertEqual(g.prove(blc.parse(bits)), answer)
        for k in range(1, 7):
            self.assertFalse(g.prove((numeral(k),)))
        self.assertFalse(g.prove((0,)))  # Returns the input.
        with self.assertRaises(ValueError):
            g.prove(0)

    def test_noneraser_gate(self):
        # λz.(λw.λy.z y)(z z) returns one, despite a protected occurrence.
        t = (((((2, 0),),), (0, 0)),)
        self.assertTrue(g._obstruction(t[0], 1, True))
        self.assertFalse(g._nonerasing(t))
        self.assertFalse(g.prove((t,)))
        self.assertFalse(g._sealed((1, 0), 1))  # z y, where y is younger
        self.assertTrue(g._sealed((1, 2), 1))   # z w, where w is older


def small_replay():
    from last_loss import contract
    from shortlist35 import literal
    from symbolic import small

    total = complete = positive = 0
    for bits in range(4, 21):
        for f in blc.generate('bits', bits):
            label = g.prove(f)
            for n in (3, 4):
                total += 1
                t = f, numeral(n)
                for _ in range(96):
                    if not small(t, 384):
                        break
                    u = contract(t)
                    if u is None:
                        complete += 1
                        if literal(t):
                            positive += 1
                            assert not label, (blc.encode(f), n, label)
                        break
                    t = u
    print(complete, 'complete,', positive, 'positive,', total - complete, 'skipped')


if __name__ == '__main__':
    small_replay()
