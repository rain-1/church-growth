"""Report 452. Test induction, first failures and the entire small panel."""
from collections import Counter
import json
import unittest

from focus49 import DELTA, IDENTITY, OMEGA, redex
from iteration49 import (classify, induction, no_form, normal, panel, prove, replay,
                         universe)
from polar49 import compare, discover, reader, verify
from tick_census import contexts
from verify_61 import encode, parse


class Iteration(unittest.TestCase):
    def test_arrow(self):
        for d in (IDENTITY, DELTA, 1, (4, 1)):
            bits = encode(reader(d))
            verify(bits, discover(bits))
        for bad in ("A", "H", ("L", "?"), "V", None):
            with self.assertRaises(ValueError):
                verify(encode(reader(DELTA)), bad)
        self.assertEqual(compare(), {(False, -1): 11, (False, 0): 1475,
                                     (False, 1): 99, (False, 2): 40,
                                     (True, 0): 172})

    def test_induction(self):
        for bits, mode in (("000001011010011100010", "I"),
                           ("000001011011001110110", "P"),
                           ("0000010110001001110110", "IP"),
                           ("00000110010111000111010", "K"),
                           ("00000101100011001110110", "A")):
            term = parse(bits)
            witness = prove(term)
            self.assertEqual(witness[1], mode)
            replay(term, json.loads(json.dumps(witness)))
        both = parse("0000010110001001110110")
        for missing in ("I", "P"):
            self.assertFalse(induction(both, missing))
            with self.assertRaises(ValueError):
                replay(both, ("tests", missing))

    def test_failures(self):
        failures = {"00000101101001110110": "head-loop",
                    "00000101110110011010": "operand-loop",
                    "00000101100111000111010": "constant-loop"}
        for bits, label in failures.items():
            term = parse(bits)
            self.assertEqual(classify(term), (2, 0, label))
            with self.assertRaises(ValueError):
                replay(term, ("outside", "wrong-loop"))
            with self.assertRaises(ValueError):
                replay(IDENTITY, ("outside", label))
        self.assertTrue(no_form(OMEGA))
        self.assertFalse(no_form((IDENTITY, OMEGA)))
        self.assertFalse(no_form((DELTA, IDENTITY)))
        self.assertEqual(classify((IDENTITY, DELTA), fuel=0)[0], None)
        self.assertEqual(classify(((IDENTITY,), OMEGA))[0], 0)

    def test_panel(self):
        self.assertEqual(panel(23), {"arrow": 2922, "recursive": 2, "I": 1,
                         "P": 1, "IP": 1, "K": 1, "A": 1, "head-loop": 1,
                         "operand-loop": 1, "constant-loop": 1})
        for n in range(4, 24):
            self.assertEqual(set(normal(n)),
                             {t for t in contexts(n, 0, 0) if redex(t) is None})
        rows = list(universe())
        self.assertEqual(len(set(bits for bits, _ in rows)), 10474)
        self.assertEqual(Counter(row[0] for _, row in rows),
                         {0: 10462, 1: 9, 2: 3})


if __name__ == "__main__":
    unittest.main()
