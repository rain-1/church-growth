import unittest

from direct38 import check, sufficient


class OneWay(unittest.TestCase):
    def test_sufficient(self):
        self.assertTrue(sufficient((0,), (0,)))
        self.assertTrue(sufficient((0,), (2,4)))
        self.assertTrue(sufficient((2,), (4,)))
        self.assertTrue(sufficient((0,2), (4,)))
        self.assertFalse(sufficient((2,), (0,)))
        self.assertFalse(sufficient((0,), (0,2)))
        self.assertFalse(sufficient((), (0,)))
        self.assertFalse(sufficient((0,), ()))

    def test_ledger(self):
        for bit in (0,1):
            self.assertIsNone(check(180,bit))
