"""Finite checks for the universal fold in report 496."""
import unittest

import universal496 as u


class Fold(unittest.TestCase):
    def test_program(self):
        u.controls()

    def test_jot_selector(self):
        u.bootstrap()

    def test_addresses(self):
        u.compiler()


if __name__ == "__main__":
    unittest.main()
