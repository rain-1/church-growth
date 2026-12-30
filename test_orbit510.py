"""Finite controls for report 510. No timeouts are proof evidence."""
from itertools import product
import unittest

import blc
from ait_replay import output
from atlas import numeral
from orbit510 import D, I, INF, N, R, analyze, prove, reload, wrap
from transport504 import join
from ranges import program
from shortlist35 import nf


def source(k):
    return blc.parse(program(38, k))


def repeat(f, n, x):
    for _ in range(n):
        x = f, x
    return x


class Orbits(unittest.TestCase):
    def test_reload(self):
        for n in range(1, 5):
            self.assertEqual(nf((source(24668042), numeral(n))),
                             wrap((6*n-4) % 5, numeral(n)))
        for p in (1, 2):
            for d in (1, 2, 3):
                size = p + d + 1
                for letters in product((I, N), repeat=p):
                    op = (join(0, (*letters, wrap(d, d))),)
                    for i in range(size):
                        for r in range(size):
                            # Follow individual macro steps. For a reloading
                            # cycle, the pending count must increase.
                            n = 4*size + r
                            j, v, pending = i, None, n
                            for _ in range(2*n):
                                if not pending:
                                    break
                                pending -= 1
                                if j == p and v is None:
                                    pending += n
                                elif j < p and v is None:
                                    u = letters[j]
                                    wrappers = 0
                                    for _ in range(n):
                                        wrappers = (wrappers + d) % size
                                    for _ in range(j+1, p):
                                        wrappers = max(0, wrappers-1)
                                    if wrappers:
                                        j, v = wrappers-1, u
                                        continue
                                j = (j+d) % size
                            if pending:
                                self.assertGreater(pending, n)
                                expected = INF
                            else:
                                expected = wrap(j, v or (N, op))
                            self.assertEqual(reload(op, wrap(i, (N,op)), r, size), expected)

    def test_original_wheel(self):
        b = source(24668042)
        for n in (1, 2, 3, 4, 6, 7, 8, 9):
            if n % 5 == 4:
                self.assertEqual(output(b, n, limit=50000), n)
            else:
                with self.assertRaises(ValueError):
                    output(b, n, limit=50000)

    def test_matches(self):
        for j in range(1,8):
            self.assertEqual(nf((repeat(R,j,0),repeat(R,j,1))), (0,1))
        for n in range(17):
            self.assertEqual(output(source(32500439),n), n)
        for k in (29433634,29517019,29517448):
            for n in (2,3,4):
                self.assertEqual(output(source(k), n, limit=500000), n)

    def test_large(self):
        for k in (27338993,27526958):
            self.assertEqual(output(source(k),3),27)
            self.assertEqual(analyze(source(k)),[(0,1,"bottom")])
        self.assertEqual(output(source(28028225),2),16)
        self.assertEqual(output(source(32092097),4),256)
        self.assertEqual(output(source(32953951),3),19683)
        self.assertTrue(prove(source(33136999)))
        with self.assertRaises(ValueError):
            prove(0)
        self.assertEqual(prove(((D,D),)),"orbit")
        self.assertEqual(analyze((numeral(1),)),[(0,1,"1")])


if __name__ == "__main__":
    unittest.main()
