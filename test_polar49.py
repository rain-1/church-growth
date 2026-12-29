"""Reports 449–450. Synthesis, replay, and scope controls."""
import json
import unittest

from focus49 import DELTA, OMEGA, redex
from phase_search49 import boundary
from polar49 import census, cuts, derive, normal, reader, replay, split
from verify_61 import encode


class Readers(unittest.TestCase):
    def test_separator(self):
        bits, other, paths = boundary()
        self.assertEqual(len(paths), 5)
        self.assertEqual(encode(reader(DELTA)), bits)
        proof = derive(bits)
        self.assertEqual(proof, ("lam", ("app", "S", "B", "B")))
        replay(bits, json.loads(json.dumps(proof)))
        self.assertIsNone(derive(other))
        for bad in (("lam", ("app", "B", "S", "B")),
                    ("lam", ("app", "R", "B", "B")), "R", None):
            with self.assertRaises(ValueError):
                replay(bits, bad)

    def test_scope(self):
        for d in (1, 4, (4, 1), DELTA):
            bits = encode(reader(d))
            replay(bits, derive(bits))
        for d in (2, 3, (4, 2), OMEGA, (1, 1)):
            bits = encode(reader(d))
            self.assertIsNone(derive(bits))
            with self.assertRaises(ValueError):
                replay(bits, "S")
        self.assertIsNone(derive("0010"))
        with self.assertRaises(ValueError):
            derive("00100")

    def test_normal(self):
        for n in range(2, 23):
            row = normal(n)
            self.assertEqual(len(set(row)), len(row))
            self.assertTrue(all(redex(t) is None for t in row))
        self.assertEqual(census(), (1797, 172))

    def test_transport(self):
        for p in range(3, 65):
            main, aux, conflicts = split(p)
            self.assertEqual(main, "HHLO" + "HR"*(p-2))
            self.assertEqual(aux, "HR"*p)
            self.assertEqual(conflicts, [2, 3])
            self.assertEqual(cuts(main), ("H", "L", "O", "R"))
        with self.assertRaises(ValueError):
            split(2)


if __name__ == "__main__":
    unittest.main()
