import unittest
from multiprocessing import Pool

import atlas
import blc
import coupled40 as law
import dag38
import history40
import tier35
from arithmetic import I, M, Z, diagonal, it
from continue40 import check, out, rows

RECORD = "000101010110100001110000111001101101010"
HISTORY = "000101011001100000011100110001110001010"


def replay(row):
    _rank, j, b, t, name, k, _ = row
    assert check(tier35.simplify(blc.parse(b)), t, name, int(k)), (j, b)


class Continue40(unittest.TestCase):
    def test_round(self):
        for size, count in ((39, 36), (40, 76)):
            root = out(size)
            cases = list(rows(root / "round2.csv"))[1:]
            self.assertEqual(len(cases), count)
            self.assertEqual(len({r[2] for r in cases}), count)
            ledger = {r[2]: r for r in list(rows(root / "resolutions.csv"))[1:]}
            for r in cases:
                self.assertEqual(r, ledger[r[2]])
            with Pool(5) as pool:
                pool.map(replay, cases, chunksize=2)

    def test_history(self):
        op = diagonal((1, (0, (2,))))
        self.assertEqual(blc.parse(HISTORY), ((it((M, op), I), M),))
        # Vary history length independently of the final argument.
        x = I
        for h in range(1, 13):
            x = op, x
            for n in (2, 3, 5):
                self.assertEqual(dag38.classify(((x, M),), n, 64), "+" if h != 2 else "-")
        for n in range(8):
            self.assertEqual(dag38.classify(blc.parse(HISTORY), n, 64), "+")

    def test_history_cost(self):
        for i in range(1, 33):
            steps, state = history40.direct(i)
            self.assertEqual(state, ("X", 1) if i == 1 else ("S", 0))
            self.assertEqual(steps, history40.count(i))
        for i in range(6, 1000):
            self.assertEqual(
                history40.count(i), 8 + history40.count(i - 2) + 2 * history40.count(i - 4)
            )
        self.assertEqual(len(str(history40.count(100**2 - 1))), 1506)

    def test_order(self):
        new = blc.parse(RECORD)
        self.assertEqual(new, law.coupled((0, 0)))
        winner = blc.parse("0100011001101000000101011011001101010")
        self.assertEqual(law.compare(new, winner), -1)
        self.assertEqual(law.compare(winner, new), 1)
        self.assertEqual(law.compare(winner, winner), 0)
        self.assertIsNone(law.compare(law.coupled(0), winner))
        self.assertEqual(law.compare(new, law.tree((0, 0))), 1)
        self.assertEqual(law.compare(new, law.tree((0, (0, 0)))), -1)
        self.assertIsNone(law.compare(new, law.coupled(0)))
        self.assertIsNone(law.compare(new, Z))
        left = right = 0
        previous = None
        for m in range(1, 10):
            for q, ok in ((left, m % 2 == 0), (right, m >= 2)):
                f = law.coupled(q)
                self.assertEqual(law.extract(f).clock.accepts_zero, ok)
                self.assertEqual(atlas.point(f, 0, 5000), 6 if ok else 4)
                self.assertEqual(atlas.point(f, 1, 5000), 11)
                if ok:
                    self.assertEqual(law.compare(f, law.tree(q)), 1)
                    self.assertEqual(law.compare(law.tree(q), f), -1)
                    self.assertEqual(law.compare(f, f), 0)
            if previous:
                self.assertEqual(law.compare(law.tree(right), previous), 1)
            if m >= 2:
                previous = law.coupled(right)
            left, right = (left, 0), (0, right)
