"""Cross-check the new selectors from their published BLC and open steps."""
import re
import unittest
from pathlib import Path

import blc
import branch578 as extra
import root575 as original
import selector576 as flat
import shrink577
import stream579
import vertex573
from tree570 import D, I, K, S, app, lam, nf, lc

REPORTS = Path(__file__).parent / "reports"


class Selection(unittest.TestCase):
    def test_published_sources(self):
        for report, sources in {
            "575-root": [vertex573.SOURCE],
            "576-selector": [flat.SELF, flat.POWER, flat.TRANSPOSE],
            "578-branch": [extra.SOURCE],
        }.items():
            text = (REPORTS / (report + ".md")).read_text()
            rows = re.findall(r"^[01]{70,}$", text, re.M)
            self.assertEqual([blc.parse(row) for row in rows], sources)
            self.assertEqual(rows, [lc.blc(t) for t in sources])

    def test_root_flow(self):
        original.checks()
        stream579.checks()

    def test_extra_argument(self):
        extra.checks()
        # Verify the internal vertex observation on an arbitrary target.
        for h in range(1, 6):
            seed = "p"
            for _ in range(4*h):
                seed = K, seed
            for n in (1, 3):
                self.assertEqual(nf(app(lc.church(h), extra.STEP,
                                        lc.church(n), seed)), "p")

    def test_open_input_two(self):
        n = lc.church(2)
        d = D, n
        w = lam(1, app(0, d, d))
        f = lam(1, (0, (0, (1,))))
        self.assertEqual(nf((n, (D, d))), nf(w))
        # Keep d and the higher-order variable inert at successive cuts.
        v = lam(1, app(0, "d", "d"))
        self.assertEqual(nf((f, v)), app(*(["d"] * 5)))
        self.assertEqual(nf((d, d)), lc.church(4))
        self.assertEqual(nf((f, "X")), nf(("X", ("X", (K, "X")))))
        self.assertEqual(nf((d, (K, "X"))), "X")

    def test_stream(self):
        j = extra.J
        self.assertEqual(lc.subst(j[0], j), ((j, j),))
        # Cut the dangerous self-application at a fresh variable.
        p = stream579.P
        w = extra.left(p, 2)
        block = nf(app(extra.left((D, j)), "w"))
        self.assertEqual(block, ("w", "w"))
        for n in (15, 35):
            num = lc.church(n)
            start = app((num, I), (num, (D, w)), block)
            self.assertEqual(nf(start), nf(stream579.row(block, (S, S), n)))

    def test_other_selectors(self):
        flat.check_syntax()
        v = flat.values()
        flat.check_table(v)
        self.assertEqual(flat.discover(v), 204)
        flat.check_windows(v)
        flat.check_root(v)
        flat.check_power()
        shrink577.examples()
        shrink577.census()


if __name__ == "__main__":
    unittest.main()
