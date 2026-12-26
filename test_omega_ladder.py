import unittest

import blc
import omega_ladder as ladder
import tromp_ladder
from ait_replay import output
from atlas import numeral
from last_loss import contract
from test_ait import trees


class TowerTests(unittest.TestCase):
    def test_examples(self):
        for m, size in enumerate([33, 45, 58, 72, 87, 103], 1):
            t = ladder.winner(m)
            bits = blc.encode(t)
            p = ladder.recognize(blc.parse(bits))
            self.assertEqual(p.height, m)
            self.assertTrue(p.strict)
            self.assertEqual(len(bits), size)
            self.assertEqual(p.bits, size)
            self.assertEqual(p.compare(m), 1)
            self.assertEqual(p.compare(1), 1)
            self.assertEqual(p.compare(m+1), -1)
        self.assertEqual(ladder.operator(2), tromp_ladder.H)
        self.assertEqual(ladder.winner(2), tromp_ladder.product_program((0, 0)))
        self.assertEqual(blc.encode(ladder.winner(3)),
                         "0001010101010110100000000001010101101111011101101010101010")
        near = ladder.program(3, seed=(0, 0))
        self.assertEqual(blc.encode(near),
                         "0001010101011000000000010101011011110111011010101001101010")
        self.assertEqual(ladder.recognize(near).compare(3), -1)

    def test_parity(self):
        cases = [q for i in range(1, 4) for q in trees(i)]
        for m in range(1, 9):
            for a in cases:
                for b in [(), (0,), ((0, 0),)]:
                    for c in cases:
                        f = ladder.program(m, (a, *b), c)
                        p = ladder.recognize(f)
                        self.assertEqual(p.bits, len(blc.encode(f)))
                        self.assertEqual(output(f, 0), 0 if p.strict else "I")
                        self.assertEqual(output(f, 1), 1)
                        if not p.strict:
                            self.assertIsNone(p.compare(m))
                        sign = 1 if b or a != 0 or m == 1 else -1
                        self.assertEqual(p.compare(m, eventual=True), sign)

    def test_literal(self):
        for m in range(1, 17):
            for f in (ladder.program(m), ladder.winner(m)):
                for n in (0, 1):
                    t = f, numeral(n)
                    for _ in range(500):
                        u = contract(t)
                        if u is None:
                            break
                        t = u
                    else:
                        self.fail("long reduction")
                    expected = numeral(n) if n or ladder.recognize(f).strict else (0,)
                    self.assertEqual(t, expected)

    def test_ordinary_input(self):
        for m in range(1, 10):
            # Reduce an applied operator with all slots set to C1
            # except its last slot. The result is a short literal numeral.
            t = ladder.operator(m)
            for _ in range(m):
                t = t, numeral(1)
            for n in range(2, 6):
                self.assertEqual(output(t, n), n)

    def test_controls(self):
        for t in ((0,), ((0, 0),), ladder.operator(3),
                  (((ladder.operator(2), 0), 0),)):
            self.assertIsNone(ladder.recognize(t))
        for m in (False, 0, -1):
            with self.assertRaises(ValueError):
                ladder.operator(m)
        for factors in ((), ((0,),), (1,)):
            with self.assertRaises(ValueError):
                ladder.program(2, factors)
        bad = ladder.program(3)
        self.assertIsNone(ladder.recognize(bad).compare(3))
        self.assertEqual(ladder.recognize(bad).compare(3, eventual=True), -1)
        self.assertIsNone(ladder.recognize((bad[0][0],)))
