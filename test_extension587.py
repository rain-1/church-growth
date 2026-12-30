"""Independent cuts through the arithmetic-progression theorems."""
import re
import unittest
from pathlib import Path

import blc
import duet591
import extend587
import relay583
import reverse584
import short586
from test_relay583 import expand, parse_prefix
from tree570 import D, I, K, Z, app, flow, lam, lc, nf, sk, walk

NOTES = Path(__file__).parent / "reports"


class Progressions(unittest.TestCase):
    def test_published(self):
        for note, t in [
            ("584-reverse-stack", reverse584.SOURCE),
            ("586-shortfold", short586.SOURCE),
            ("587-extension", relay583.BASE),
            ("590-dictionary", relay583.BASE),
        ]:
            text = (NOTES / (note + ".md")).read_text()
            words = re.findall(r"^[01]{70,}$", text, re.M)
            self.assertEqual(words, [blc.encode(t)])
            self.assertEqual(blc.parse(words[0]), t)

    def test_four(self):
        num = lc.church(4)
        prefix = app(num, *(walk(format(i, "04b"), num) for i in range(12)))
        self.assertEqual(flow(prefix, 3), 766)

    def test_under_binders(self):
        # Independent SK parsing and beta normalization of the transition.
        for mode in short586.MODES:
            r = short586.controller(("S", "K"), mode)
            tree = parse_prefix(sk.emit(relay583.as_sk(r)))
            self.assertEqual(nf(expand(tree)), nf(expand(r)))

    def test_dispatch(self):
        duet591.checks()

    def test_modulus(self):
        # Include even moduli with more than n factors of two.
        for mod in (1, 2, 5, 15, 23, 35, 7*2**12, 2**15):
            n = 9
            bits = extend587.extend(n, "S", mod)
            self.assertEqual((int(bits, 2)-n) % mod, 0)
            self.assertEqual(int(bits[:-n], 2) % 5, 0)
            self.assertEqual(int(bits[-n:], 2), n)

    def test_next_block(self):
        # In a copy followed by a fresh block, its first three leaves suffice
        # even for Church zero. Distinguish the rest by fresh names.
        for n in (9, 14, 19):
            for hit in (Z, I, lc.church(1), lc.church(5)):
                length = 11
                depth = length + 2*n - (8 if hit == Z else 4)
                y = lam(2, app(0, lc.church(n), lam(depth, "out")))
                self.assertEqual(nf(walk("0", y)), lc.church(n))
                args = [walk(format(i, f"0{n}b"), (D, y)) for i in range(3)]
                self.assertEqual(nf(app(hit, *args, *"abcdefgh", "more")),
                                 ("out", "more"))


if __name__ == "__main__":
    unittest.main()
