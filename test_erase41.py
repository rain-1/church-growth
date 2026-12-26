import unittest

from blc import parse
from blocks_bound import named
from erase41 import prove, safe


class TestErase41(unittest.TestCase):
    def test_erasure(self):
        t = parse("01000110100001100001110000001111100111010")
        self.assertEqual(prove(t), ("no", "erased-step-no-projection"))
        self.assertIsNone(prove(t, steps=2))
        self.assertIsNone(prove(t, budget=1))

    def test_projections_and_rigids(self):
        self.assertFalse(safe((-1, 0)))
        self.assertFalse(safe(named(r"\x.\y.x")))
        self.assertIsNone(prove(named(r"\m.Z")))
        self.assertIsNone(prove(named(r"\m.m")))
        self.assertIsNone(prove(named(r"\m.\f.\x.f x")))
        self.assertIsNone(prove(named(r"\m.\f.m")))


if __name__ == "__main__":
    unittest.main()
