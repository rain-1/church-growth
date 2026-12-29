"""Source and finite-prefix checks for report 455, independent of Lean."""
from pathlib import Path
import re
import unittest
from unittest.mock import patch

from bb_leap import LITERAL, ROWS, WIKI, check, source
from verify_61 import encode


class Leap(unittest.TestCase):
    def test_exact_launches(self):
        launches = {
            88: ("H", 27, 29), 94: ("H", 16, 45),
            89: ("P", 2, 3), 95: ("H", 27, 29),
            93: ("P", 4, 9), 96: ("P", 2, 3),
            97: ("P", 16, 45), 100: ("P", 4, 9),
        }
        self.assertEqual({row[0]: check(*row) for row in ROWS}, launches)

    def test_reject_wrong_copy_count(self):
        with patch.dict(LITERAL, {89: LITERAL[96]}):
            with self.assertRaises(ValueError):
                check(89, 2, 2, 1, True)
        with patch.dict(WIKI, {96: WIKI[96].replace("1444321", "144321")}):
            with self.assertRaises(ValueError):
                check(96, 3, 2, 1, True)

    def test_source_costs_without_expanding_clocks(self):
        for j in range(20):
            small = source(2, 2, j+2, True)[0]
            big = source(3, 2, j+1, True)[0]
            self.assertEqual(len(encode(small)), 93 + 4*j)
            self.assertEqual(len(encode(big)), 96 + 4*j)

    def test_literal_agreement(self):
        root = Path(__file__).parent
        for path in ("OrdinalBridge/Bridge/Leap.lean", "reports/455-leap.md"):
            literals = re.findall(r"[01]{80,}", (root / path).read_text())
            self.assertCountEqual(literals, LITERAL.values(), path)


if __name__ == "__main__":
    unittest.main()
