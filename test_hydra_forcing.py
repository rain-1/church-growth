"""Direct traces, negative controls and finite certificates for notes 322–323."""
from collections import Counter
import random
import unittest

import hydra_forcing as hf
import hydra_frontier as frontier
import hydra_phase as hp
import hydra_stack as hs
import hydra_unit as unit


def direct(t, n=1, d=3, c=2, limit=5000):
    """Enumerate a short complete real run. A limit hit fails the test."""
    for _ in range(limit):
        if not t[1]:
            return
        v, _ = hs.raw_step(t, d, c, n)
        yield hf.Event(t, v, hs.head(t))
        t = v
    raise AssertionError("expected a short trace")


def fits(event, real):
    return (len(event.path) == len(real.path)
            and hf.contains(event.before, real.before)
            and hs.at(event.before, event.path) == hs.at(real.before, real.path)
            and hf.contains(event.after, real.after))


class Observations(unittest.TestCase):
    def test_wait(self):
        # Wait through reductions under the chosen label and through later
        # siblings. In the zero-only example a repeated parent has spare copies.
        for t, n, script, copies in [
            (hs.initial(4, 3), 1, "33 41 30", 1),
            (hs.initial(0, 3), 3, "30 20 1:1 20 10", 2),
        ]:
            actual = iter(list(direct(t, n)))
            for event in hf.replay(t, script, copies):
                self.assertTrue(any(fits(event, real) for real in actual))

    def test_all_pending(self):
        tree = unit.barrier(3)
        real = list(direct(tree))
        for event in hf.pending(tree):
            self.assertTrue(any(fits(event, step) for step in real))

    def test_matching(self):
        a, b = hs.leaf(1), hs.leaf(2)
        self.assertTrue(hf.contains((0, (a, b)), (0, (b, a, a, b))))
        self.assertFalse(hf.contains((0, (b, a)), (0, (a, b))))
        self.assertFalse(hf.contains((0, (a, a)), (0, (a,))))
        self.assertFalse(hf.contains(a, b))
        self.assertFalse(hf.contains((0, (b,)), hs.initial(2, 2)))

    def test_reject(self):
        t = hs.initial(5, 3)
        for script in ("36", "40", "1:2", "3:0", "3"):
            with self.assertRaises(ValueError):
                list(hf.replay(t, script))
        with self.assertRaises(ValueError):
            hf.snapshot(t, "35 50")
        with self.assertRaises(ValueError):
            hf.snapshot(hs.initial(4, 3))
        with self.assertRaises(ValueError):
            list(hf.fire(t, 3, 5).edges(2))

    def test_simultaneous(self):
        start = hs.initial(5, 3)
        events = list(hf.replay(start, hf.SCRIPT))
        self.assertEqual(len(events), 33)
        small = hf.snapshot(start)
        self.assertEqual(len(list(hp.windows(small))), 60)
        proof = hf.simultaneous(start)
        self.assertEqual([r[3] for r in proof], [15, 19, 21, 38, 47, 10])
        self.assertEqual(sum(r[2] for r in proof), 3)
        self.assertEqual(len(hf.cycle(hf.pending(small), 3)), 6)
        # Compare observed obligations with the independent window solver.
        states = hp.close_windows(frontier.starts(5))
        self.assertTrue({row[:3] for row in proof} <= set(hp.constraints(states)))
        # Erase the first waiting spur. The original exact tree cannot
        # be recovered by treating its remaining children as unordered.
        path = hs.head(small)[:7] + (0,)
        cut = hs.splice(small, path, ())
        self.assertFalse(hf.contains(small, cut))
        self.assertIsNone(hf.cycle(hf.pending(cut), 3))

    def test_control(self):
        # Real event coordinates for the six edges, with unit seeds.
        real = list(direct(hf.witness()))
        self.assertEqual(len(real), 2963)
        self.assertEqual(unit.unit_steps(hf.witness()), len(real))
        proof = hf.simultaneous(hs.initial(5, 3))
        for row, move in zip(proof, (2318, 1581, 1568, 112, 1, 2446)):
            event = real[move-1]
            self.assertEqual(len(event.path), row[3])
            self.assertIn(row[:3], {edge[:3] for edge in event.edges()})

    def test_programs(self):
        expected = hf.simultaneous(hs.initial(5, 3))
        for term in frontier.frontier():
            for n in (5, 6, 12):
                self.assertEqual(hf.simultaneous(frontier.core(term, n)), expected)

    def test_longer_history(self):
        start = hs.initial(5, 3)
        for k in range(3, 8):
            rows = hf.wider(start, k)
            self.assertTrue(rows)
            self.assertEqual([x[1] for x in rows], [x[0] for x in rows[1:]+rows[:1]])
            self.assertGreater(sum(x[2] for x in rows), 0)
        self.assertEqual((len(rows), sum(x[2] for x in rows)), (9, 5))
        lines = hf.WIDE.read_text().splitlines()
        self.assertEqual(len(lines), len(rows))
        for line, row in zip(lines, rows):
            last = list(hf.replay(start, line))[-1]
            self.assertIn(row[:3], {edge[:3] for edge in last.edges(7)})
        self.assertIsNone(hf.wider(start, 8))  # This certificate alone.


class One(unittest.TestCase):
    def test_cost(self):
        rng = random.Random(323)
        for d in (1, 2, 3, 4):
            for c in (1, 2, 3):
                for _ in range(10):
                    t = (rng.randrange(3), tuple(hs.leaf(rng.randrange(2))
                                               for _ in range(rng.randrange(3))))
                    for _ in range(d):
                        t = hs.apply(t, hs.leaf(0))
                    self.assertEqual(unit.unit_steps(t, d, c),
                                     sum(1 for _ in direct(t, 1, d, c)))
        self.assertEqual(unit.unit_steps(hs.initial(10, 3)), 1163011945104)
        with self.assertRaises(ValueError):
            unit.unit_steps(hs.initial(1, 2))

    def test_blocks(self):
        for j in range(5):
            for p in (0, 1):
                t = unit.block(j)
                for a in (p, 0, 0, 0):
                    t = a, (t,)
                moves = 0
                while len(hs.head(t)) >= 4 and moves < 2000:
                    t = hs.raw_step(t, 3, 2, 1)[0]
                    moves += 1
                self.assertEqual(moves, (25*3**j-13+6*p)//2)
                self.assertEqual(t, hs.initial(p, 3))

    def test_every_width(self):
        for k in (3, 6, 12, 24, 50):
            rows = unit.obstruction(k)
            self.assertEqual(Counter(x[0][0] for x in rows if x[2]), Counter(range(5)))
            if k <= 12:
                real = list(direct(unit.barrier(k)))
                self.assertEqual(len(real), unit.unit_steps(unit.barrier(k)))
                it = iter(real)
                for prefix in unit.prefix_events(k):
                    self.assertTrue(any(prefix == event for event in it))


if __name__ == "__main__":
    unittest.main()
