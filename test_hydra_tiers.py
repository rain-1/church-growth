import unittest

from hydra_tiers import compare, summary, sweeps, tier


class TierTests(unittest.TestCase):
    def test_histogram(self):
        self.assertEqual(summary(), {2:76, 3:25, 4:8, 5:4})

    def test_same_cycle_type(self):
        for d in range(4, 14):
            previous = None
            for s in range(2, d):
                order = list(range(1, d))
                order[0], order[s-1] = order[s-1], order[0]
                self.assertEqual(tier(order), s)
                if previous:
                    self.assertEqual(compare(previous, order), -1)
                previous = order
        self.assertIsNone(compare((1, 3, 2), (2, 1, 3)))
        self.assertIsNone(compare((2, 1, 3), (3, 1, 2)))

    def test_fixed(self):
        self.assertEqual(sweeps((4, 2, 3, 1), 3, 2), (1, 3, 4095))
        self.assertEqual(sweeps((3, 2, 1), 5, 2), (3, 63))
        self.assertEqual(sweeps((3, 2, 1), 2, 2), (0, 0))
        with self.assertRaises(OverflowError):
            sweeps((3, 2, 1), 10**80, 2)

    def test_rotating(self):
        # Orbit of 2 has length three. At base 2, rotations 2,6,8
        # leave just one of the first three frames eligible.
        self.assertEqual(sweeps((3, 5, 1, 2, 4), 5, 2), (3, 3))
        self.assertEqual(sweeps((3, 5, 1, 2, 4), 3, 2), (1, 0))

    def test_rotations_against_explicit_pops(self):
        # Slots 1,2,3 lie in disjoint cycles of lengths 2,3,3.
        order = (4, 6, 8, 1, 2, 5, 3, 7)
        for h in range(2, 8):
            b = 2**((h-1)//2)-1
            events = [2*((j & -j).bit_length()) for j in range(b, 0, -1)]
            counts = [b]
            for length, q in ((3, 4), (3, 16)):
                # Store snapshots of the rest of the sweep on physical stacks.
                stacks = [[] for _ in range(length)]

                def run(suffix, pos):
                    for j, move in enumerate(suffix):
                        stacks[pos].extend([(move, suffix[j+1:])] * (q-1))
                        pos = (pos+move) % length
                    return pos

                active = run(events, 0)
                events = []
                while stacks[active]:
                    move, tail = stacks[active].pop()
                    self.assertEqual(run(tail, (active+move) % length), active)
                    events.append(move+sum(tail))
                counts.append(len(events))
            self.assertEqual(sweeps(order, h, 2), tuple(counts))


if __name__ == "__main__":
    unittest.main()
