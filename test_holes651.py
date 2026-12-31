from itertools import islice, product
from unittest import TestCase

from holes651 import check, records, replay, stages


class Holes(TestCase):
    def test_schedules(self):
        self.assertEqual(check(), 2048)

    def test_late_payment(self):
        paid, _ = replay([120], lambda d, j: False, 6)
        self.assertEqual(paid[1], 240)
        self.assertTrue(all(v == 240 for v in list(records(paid))[1:]))
        missed, _ = replay([None], lambda d, j: False, 6)
        self.assertIsNone(missed[1])
        self.assertEqual(list(records(missed))[2::2], list(range(2, 14, 2)))

    def test_cancel_suffix_then_reissue_true_candidate(self):
        out, seen = replay([3, None], lambda d, j: False, 8)
        self.assertEqual(out[1], 6)
        self.assertEqual(out[3], 6)
        self.assertEqual(out[5], 6)
        self.assertIsNone(out[7])
        self.assertEqual(seen[:5], [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)])

    def test_infinite_stream_of_temporary_markers(self):
        # No permanent markers. At every clean stage the next surviving
        # candidate will take longer to cancel than the last.
        stream = stages(lambda p, s: s >= 3*p+5, lambda d, j: False)
        trace = list(islice(stream, 250))
        paid = {}
        for s, (_, _, score, slots) in enumerate(trace):
            paid[2*s] = score
            for i in slots:
                self.assertNotIn(i, paid)
                paid[i] = 2*s
        # Each dirty stage is covered by the oldest active marker.
        # The next clean stage certifies cancellation by that time.
        clean = [s for s, (d, *_) in enumerate(trace) if d == 0]
        self.assertGreater(len(clean), 4)
        high = list(records([paid.get(i) for i in range(2*clean[-1]+1)]))
        for s in range(clean[-1]):
            self.assertEqual(high[2*s] == 2*s, s in clean)

    def test_upper_chain(self):
        # With d holes, J_i is vacuous for i<d. From d onwards
        # it is decreasing. Vary where it first becomes false.
        for k in range(10):
            for d, j in product(range(k+1), range(k+2)):
                if j < d:
                    continue
                chain = [0 < j]
                for i in range(1, k+1):
                    chain.extend((i <= d, i <= d and i < j))
                self.assertEqual(chain, sorted(chain, reverse=True))
                self.assertEqual(sum(chain) % 2, int(d < j))
