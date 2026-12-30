"""Finite controls for report 516. No timeout is a divergence proof."""
import unittest

import blc
from alternate516 import prove, search
from ait_replay import output
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import D, I


def source(k, n=38):
    return blc.parse(program(n, k))


class Alternate(unittest.TestCase):
    def test_return(self):
        for k in (22418887, 22421516):
            self.assertEqual(prove(source(k)), "cycle")
        for k in (22510852, 22510853):
            self.assertEqual(prove(source(k)), "lift")
            self.assertIsNone(prove(source(k), lifting=False))
        self.assertEqual(prove(source(24639935)), "probe")
        self.assertIsNone(prove(source(24639935), probes=False))
        self.assertEqual(prove(source(29350203)), "trim")
        self.assertIsNone(prove(source(29350203), trim=False))

    def test_positive_induction(self):
        for k, size in ((47630650, 39), (77813894, 40)):
            b = source(k, size)
            self.assertEqual(prove(b), "bound")
            self.assertIsNone(prove(b, numeric=False))
            for p in (0, 1):
                self.assertEqual(search(b,p), "numeral")
        b = source(35194016)
        self.assertEqual(prove(b), "lift")
        for opt in ("numeric", "lifting"):
            self.assertIsNone(prove(b, **{opt:False}))

    def test_parity(self):
        for k, body in ((25747462, "a (m a)"), (25789625, "m a a")):
            b = source(k)
            self.assertEqual(b, named(r"\m.(\a." + body + r") (\a.a (\b.b m a))"))
            self.assertEqual(search(b,0), "cycle")
            self.assertEqual(search(b,1), "numeral")
            self.assertEqual(output(b,1,limit=50000),1)
        # Work with a rigid variable at the captured index in place of M.
        a = ((((0, 2), 1),),)
        f, g = (a, 0), (a, 1)
        self.assertEqual(nf((f,g)), nf((((0,0),1),0)))

    def test_controls(self):
        self.assertIsNone(prove(U))
        self.assertIsNone(prove(I, fuel=0))
        with self.assertRaises(ValueError):
            prove(0)
        # A non-normalizing argument can be discarded. The raw cyclic
        # proof must fail in this example in both parity branches.
        b = (((1,), (D, D)),)
        for p in (0, 1):
            self.assertIsNone(search(b,p))
        self.assertEqual(prove(b), "bound")

    def test_small(self):
        successes = 0
        for size in range(4, 21):
            for b in blc.generate("bits",size):
                for p in (0, 1):
                    result = search(b,p)
                    if result not in ("numeral", "cycle", "lift", "probe"):
                        continue
                    try:
                        ans = output(b,18+p,limit=500)
                    except (TimeoutError, RecursionError):
                        continue
                    except ValueError:
                        self.assertNotEqual(result,"numeral")
                        continue
                    if result == "numeral":
                        self.assertIs(type(ans), int)
                        self.assertGreaterEqual(ans,16)
                        self.assertEqual(ans % 2, p)
                        successes += 1
                    elif type(ans) == int:
                        self.assertEqual(ans,0)
        self.assertGreater(successes,10)
