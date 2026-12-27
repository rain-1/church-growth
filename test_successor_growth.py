from pathlib import Path
import re
import unittest

import blc
import epsilon
import omega47
import omega_ladder as ladder
import successor_growth as s
from atlas import numeral
from symbolic import I
from test_epsilon import nf


class Successors(unittest.TestCase):
    def test_report_codes(self):
        report = Path(__file__).with_name("reports") / "318-restart.md"
        codes = re.findall(r"^[01]{40,}$", report.read_text(), re.MULTILINE)
        self.assertEqual(codes, [blc.encode(t) for t in list(s.examples())[-3:]])

    def test_examples(self):
        programs = list(s.examples())
        rows = [s.recognize(t) for t in programs]
        self.assertEqual([len(blc.encode(t)) for t in programs], [51,55,55,64,68,68,87,91,91])
        self.assertEqual([p.sign for p in rows], [-1, 1, 1]*3)
        for i, t in enumerate(programs):
            self.assertEqual(nf((t, numeral(0))), I if i == 5 else numeral(0))
            self.assertEqual(nf((t, numeral(1))), numeral(1))
            for j, other in enumerate(programs):
                self.assertEqual(s.compare(t, other, eventual=True), (i > j)-(i < j))
                if i == 5 or j == 5:
                    self.assertIsNone(s.compare(t, other))

    def test_spine(self):
        r = ladder.program(2)
        p = s.wrap(r)
        self.assertGreater(s.compare(p, omega47.program(4, (0,0))), 0)
        self.assertGreater(s.compare(p, ladder.winner(2)), 0)
        self.assertLess(s.compare(p, ladder.program(3, seed=(0,0))), 0)
        fast = s.wrap(ladder.winner(2))
        self.assertGreater(s.compare(fast, p), 0)
        self.assertLess(s.compare(fast, s.wrap(r, (0,0))), 0)
        self.assertEqual(s.compare(s.wrap(r, ((0,0),0)), s.wrap(r, (0,(0,0)))), 0)
        self.assertGreater(s.compare(s.wrap(fast), s.wrap(p)), 0)
        self.assertIsNone(s.compare(p, s.wrap(omega47.program())))
        self.assertIsNone(s.recognize(epsilon.force(epsilon.program("copy"))))
        self.assertIsNone(s.compare(I, p))
        with self.assertRaises(ValueError):
            s.wrap(r, ())
        with self.assertRaises(ValueError):
            s.wrap((1,))
        with self.assertRaises(ValueError):
            s.wrap(r, (1,))

    def test_epsilon(self):
        f = epsilon.program("copy")
        p = s.wrap(f)
        for name in epsilon.FAMILIES:
            for factors in [(0,), (0,0), ((0,0),), (((0,0),0),0,0)]:
                self.assertEqual(s.compare(p, epsilon.program(name, factors), eventual=True), 1)
        exact = s.wrap(epsilon.program())
        self.assertEqual(s.recognize(exact).sign, 0)
        self.assertEqual(s.compare(p, exact), -1)
        self.assertEqual(s.compare(s.wrap(f, (0,0)), exact), 1)
        self.assertGreater(s.compare(s.wrap(p), s.wrap(f, (0,0))), 0)
        self.assertEqual(nf((exact, numeral(1))), numeral(2))

    def test_real_iteration(self):
        # Expose an arbitrary closed function as a rigid variable instead
        # of trying to normalize a giant answer. Use a fresh outer binder.
        f = ladder.program(2)
        for n in (2, 3):
            for factors, count in [((0,), n), ((0,0), n*n), (((0,0),), n**n)]:
                prog = s.wrap(f, factors)

                def abstract(t):
                    if t == f:
                        return 1
                    return t if type(t) is int else tuple(map(abstract, t))

                open_program = abstract(prog)
                expected = numeral(n)
                for _ in range(count):
                    expected = 0, expected
                self.assertEqual(nf(((open_program, numeral(n)),)), (expected,))


if __name__ == "__main__":
    unittest.main()
