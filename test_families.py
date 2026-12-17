import unittest
from collections import Counter

import atlas
import blc
import domains
import families
import gaps
import positive


class Families(unittest.TestCase):
    def test_frontier(self):
        found = Counter()
        for f in blc.generate("bits", 25):
            if positive.search(f, policies=positive.POLICIES + positive.EXTRA):
                continue
            if domains.nowhere(f):
                continue
            p = positive.search(f)
            if p:
                self.assertTrue(positive.validate(f, p))
                found[p["rule"]] += 1
            else:
                found[domains.cutoff(f)[1]] += 1
        self.assertEqual(sum(found.values()), 19)
        self.assertEqual(found["collision"], 6)
        self.assertEqual(found["lists"], 1)

    def test_growth(self):
        from study import list_score
        f = atlas.diagonal(families.PUSH)
        for n in (0, 1):
            self.assertEqual(list_score(n), str(atlas.point(f, n)))
        self.assertEqual(list_score(2), "5*tower(2, 5)+6")
        self.assertEqual(list_score(4), "5*H^2(4)+6")

    def test_rejections(self):
        self.assertFalse(families.positive_diverges(atlas.I))
        self.assertFalse(families.positive_diverges(((0, atlas.DUP),)))
        self.assertIsNone(gaps.recognize(atlas.append_dup(atlas.I)))
        self.assertFalse(gaps.recovery(((0, (1,)),)))
        self.assertFalse(gaps.recovery((((0, (1,)), 0),)))

    def test_recovery(self):
        f = blc.parse("0001011000110010001101000011010")
        self.assertTrue(gaps.recovery(f))
        self.assertEqual(atlas.classify(f)[4:], ["D", 11, 16, 21, 26])
        for n in range(5):
            self.assertEqual(atlas.point(f, n), atlas.classify(f)[4+n])

    def test_alternating(self):
        self.assertEqual(blc.encode(gaps.alternating(0)), "000101100001011000001100001101010")
        for b in range(7):
            f = gaps.alternating(b)
            self.assertEqual(gaps.recognize(f), b)
            for n in range(b+8):
                self.assertEqual(gaps.size(b, n), atlas.point(f, n, 30000))
            self.assertEqual(gaps.size(b, b+3), "D")
            self.assertEqual(gaps.size(b, b+4), 7)
