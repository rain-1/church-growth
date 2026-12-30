"""Controls for the protected-argument grammar in report 520."""
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from seal520 import prove
from shortlist35 import nf
from symbolic import I


class Transfer(unittest.TestCase):
    def test_family(self):
        for r in ("a m", "a m m", "a (m m)", "a (a m)"):
            b = named(r"\m.D (m (\a\b." + r + " b a))")
            if r == "a m":
                self.assertEqual(b, blc.parse(program(38, 24666856)))
            self.assertEqual(prove(b), "seal1")
            self.assertIsNone(prove(b, transfer=False))
            self.assertEqual(nf((b, numeral(0))), I)

    def test_refusals(self):
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)
        # Younger binders cannot be treated as closed operands.
        for b in (I, named(r"\m\x\y.m x y"), named(r"\m\x\y.x y"),
                  named(r"\m\x.(\w\y.x y) (x x)")):
            self.assertIsNone(prove(b))

    def test_small(self):
        checked = 0
        for bits in range(4, 21):
            for b in blc.generate("bits", bits):
                tag = prove(b)
                if tag:
                    checked += 1
                    start = int(tag[-1])
                    for n in (start, start + 1, start + 4):
                        try:
                            ans = output(b, n, limit=500)
                        except (TimeoutError, RecursionError, ValueError):
                            continue
                        self.assertIsNot(type(ans), int, (b, n, ans))
        self.assertGreater(checked, 10)
