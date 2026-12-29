"""Source, discovery, replay and negative controls for reports 441–442."""
from itertools import product
import unittest

from focus49 import (IDENTITY, DELTA, certify, infer, peel, search,
                     separator, support, trace)
from ladder49 import source
from relay49 import power
from verify_61 import app, encode, parse


class FocusedTests(unittest.TestCase):
    def test_source(self):
        source()

    def test_witness(self):
        total, bits, paths = search(25)
        self.assertEqual(total, 53)
        self.assertEqual(bits, "0000010110100111000011010")
        y = parse(bits)
        self.assertEqual(y, ((app(1, 1, (2, DELTA)),),))
        certify(bits, paths)
        with self.assertRaisesRegex(ValueError, "missing Omega"):
            certify(bits, paths[:-1])
        self.assertIsNone(trace(power(IDENTITY, 2, 1)))
        with self.assertRaisesRegex(ValueError, "erasure"):
            support((IDENTITY,))
        self.assertEqual([peel(m, y) for m in range(1, 7)], [1, 6, 17, 40, 87, 182])

    def test_separator(self):
        self.assertEqual(len(separator()), 6)

    def test_inference(self):
        def probe(k):
            return app(1, 2, ((3, (1, k)),))

        def seal(*args):
            return encode(((app(2, *args),),))

        atoms = (1, (1, 2), probe(IDENTITY), probe((3, DELTA)))
        for args in product(atoms, repeat=3):
            self.assertEqual(len(infer(seal(*args))), 3)
        for k in (1, 2, DELTA, (3, 1), (3, (2,)), (3, (IDENTITY, 3))):
            self.assertIsNone(infer(seal(probe(k))))
        self.assertIsNone(infer(seal((1, 1))))
        self.assertIsNone(infer(encode(IDENTITY)))


if __name__ == "__main__":
    unittest.main()
