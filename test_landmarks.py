import unittest

import blc
import feedback_ladder as feedback
import landmarks
import last_loss
import tromp_ladder as ladder
from ait_replay import output
from arithmetic import D, diagonal
from atlas import numeral
from first_failure import delayed
from test_ait import trees


class OrdinalBounds(unittest.TestCase):
    def test_examples(self):
        programs = list(landmarks.examples())
        self.assertEqual([len(blc.encode(t)) for t in programs],
                         [33, 37, 41, 45, 49])
        bounds = [landmarks.recognize(t) for t in programs]
        for target, signs in [
            ((500,), [1, 1, 1, None, 1]),
            ((0, 1), [1, 1, 1, None, 1]),
            ((1, 1), [-1, 1, 1, None, 1]),
            ((2, 1), [-1, -1, 1, None, 1]),
            ((0, 2), [-1, -1, 1, None, 1]),
            ((0, 0, 1), [-1, -1, 1, None, 1]),
            ((0,) * 100 + (7,), [-1, -1, 1, None, 1]),
            ("diag", [-1, -1, -1, None, 1]),
        ]:
            self.assertEqual([b.compare(target) for b in bounds], signs)
        self.assertEqual(bounds[3].compare("diag", eventual=True), 1)
        self.assertIsNone(landmarks.recognize((0,)))
        self.assertIsNone(landmarks.recognize((D, D)))
        with self.assertRaises(ValueError):
            bounds[0].compare((0, -1))

    def test_families(self):
        cases = [t for m in range(1, 5) for t in trees(m)]
        for q in cases:
            b = D, diagonal((((q, 1), 0), 0))
            bound = landmarks.recognize(b)
            self.assertEqual(bound.strict, output(b, 0) == 0)
            self.assertEqual(output(b, 1), 1)
            for c in cases:
                p = ladder.program(q, c)
                bound = landmarks.recognize(blc.parse(blc.encode(p)))
                self.assertEqual(bound.strict, output(p, 0) == 0)
                self.assertEqual(output(p, 1), 1)
                self.assertEqual(bound.compare("diag", eventual=True), -1 if q == 0 else 1)
        for k in (0, 1, 2, 5, 100):
            bound = landmarks.recognize(feedback.program(k))
            self.assertEqual(bound.compare((k, 1)), 1)
            self.assertEqual(bound.compare((k + 1, 1)), -1)


class Races(unittest.TestCase):
    def losses(self, program, strict=False, through=64):
        rows = list(last_loss.race(program, through, strict=strict))
        for (_, k, a, b), (t, j, x, y) in zip(rows, rows[1:]):
            self.assertTrue(x > a and y > b)
            self.assertEqual(abs(x - y), 1)
            self.assertEqual(y, 3 * t + 1)
            self.assertEqual(j - k, int(x < y))
        return [t for t, _, a, b in rows if a < b]

    def test_boundaries(self):
        identity = (0,)
        self.assertEqual(self.losses(identity, True, 8), list(range(1, 9)))
        self.assertFalse(self.losses((D, D)))
        self.assertEqual(self.losses((identity,), True), [])
        self.assertEqual(len(self.losses((identity,))), 64)
        self.assertEqual(len(self.losses(blc.parse("000101100001100001101010"))), 2)
        for m in range(7):
            self.assertEqual(len(self.losses(delayed(numeral(m)))), m + 2)

    def test_under_lambda(self):
        omega = D, D
        self.assertFalse(self.losses(((omega,),)))
        self.assertEqual(last_loss.contract((((1,), 0),)), (0,))
        self.assertEqual(last_loss.contract((0, ((0,), 1))), (0, 1))
        self.assertTrue(last_loss.success((0,), 0, 1, True))
        self.assertFalse(last_loss.success((0,), 0, 0, True))
