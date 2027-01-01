"""Finite checks for the 33-bit search. Run in the repository root."""
import csv
from collections import Counter
import unittest

import atlas
import blc
from blocks_bound import named
import demand517
import feedback_ladder
import questions680
import quote679
import race681
import size678
from symbolic import I, replace
from test_feedback_ladder import normal
import word_budget33 as words


def table(name):
    with (size678.OUT / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


class Census(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pending = table("pending")
        cls.final = table("comparison")

    def source(self, i):
        return blc.parse(self.pending[i-1]["program"])

    def test_accounting(self):
        counts = Counter()
        for r in table("methods"):
            counts[r["result"]] += int(r["count"])
        self.assertEqual(sum(counts.values()), blc.count("bits",33))
        self.assertEqual(counts, {"primitive":1755440, "omega-twice":534, "open":5933})
        frontier, ledger = table("frontier"), table("ledger")
        self.assertEqual(len({r["program"] for r in frontier}), 6467)
        self.assertEqual([r["program"] for r in frontier], [r["program"] for r in ledger])
        self.assertTrue(all(len(r["program"]) == 33 for r in frontier))
        self.assertEqual(Counter(r["result"] for r in ledger),
                         {"excluded":5129, "below-two":703, "primitive":268, "open":367})
        pending = [r["program"] for r in ledger if r["result"] == "open"]
        for rows in (self.pending, table("automatic"), self.final):
            self.assertEqual(pending, [r["program"] for r in rows])
        self.assertEqual(Counter(r["result"] for r in self.final),
                         {"primitive":180,"below-two":41,"excluded":131,"open":14,"witness":1})
        self.assertEqual(table("rivals"), [r for r in self.final if r["result"] == "open"])
        self.assertFalse(any(r["result"] == "excluded" and p["strict"] == "yes"
                             for r,p in zip(self.final,self.pending)))

    def test_witness(self):
        H = self.source(361)
        V = named(r"\t\a.a t a a")
        self.assertEqual(H, (named(r"\b.b (b b)"), V))
        self.assertEqual(H, feedback_ladder.program(1, 0))
        self.assertEqual(blc.encode(H), race681.H1)
        self.assertEqual(normal((H, atlas.numeral(0))), I)
        self.assertEqual(normal((H, atlas.numeral(1))), atlas.numeral(1))
        # Verify the application skeleton on a free m with H0 a second free variable.
        self.assertEqual(replace(replace(V[0],1)[0], 0), (((0,1),0),0))

    def test_quote(self):
        self.assertTrue(quote679.prove(self.source(3),6,forget=True))
        self.assertFalse(quote679.prove(self.source(361),6,forget=True))
        # No rigid head may hide a divergent operand.
        self.assertFalse(quote679.prove(named(r"\m\b.b ((\x.x x) (\x.x x))"),6))
        self.assertFalse(quote679.prove(I,6,budget=0))
        with self.assertRaises(ValueError):
            quote679.prove(I,6,6,4)

    def test_cycles_and_maps(self):
        self.assertTrue(demand517.search(self.source(1),0,3500,0,full=True))
        self.assertFalse(demand517.search(named(r"\m\x.x x"),0,3500,0,full=True))
        self.assertIsNone(words.bounded_size(self.source(309)))
        self.assertEqual(words.fixed_map_size(self.source(309)), "marked")
        self.assertIsNone(words.fixed_map_size(self.source(361)))

    def test_questions(self):
        self.assertEqual(questions680.prove(self.source(35)), ("exact",2))
        self.assertEqual(questions680.prove(self.source(21)), ("exact",3))
        self.assertIsNone(questions680.prove(self.source(49)))
        self.assertIsNone(questions680.prove(self.source(361)))

    def test_extra_binder(self):
        f = self.source(242)
        self.assertEqual(f, named(r"\m.m (\a.a (\b\c.b a c)) m"))
        for p in range(2,7):
            v = atlas.numeral(p)
            t = replace(f[0][0][1][0],v)[1]
            body = 1
            for _ in range(p):
                body = body, v
            self.assertEqual(normal((v,t)), (((body,0),),))
        # Verify the count of p² copies, using a modest abstract
        # payload instead of constructing a tower of numeral applications.
        for p in range(2,9):
            b = 1
            for _ in range(p):
                b = b, 2
            u = (((b,0),),)
            a = 0
            for _ in range(p*p):
                a = a, 0
            self.assertEqual(normal(((atlas.numeral(p),u),0)), (((replace(a,None,shift=1),0),)))

    def test_finite_cross_check(self):
        # Search only for contradictions. A limit hit has no verdict.
        for i,r in enumerate(self.final,1):
            t, k = self.source(i), r["result"]
            if k not in ("primitive","below-two","excluded"):
                continue
            method = r["method"]
            for n in (6,7,10,11,12):
                if method.startswith("679-cycle") and (n<10 or n%2 != int(method[-1])):
                    continue
                if method.startswith("679-quote") and n<int(method.split("-")[2]):
                    continue
                if (i==279 and not n%2) or (i==121 and n%3):
                    continue
                value = atlas.point(t,n,8000)
                if k == "excluded":
                    self.assertNotIsInstance(value,int,(i,n))
                else:
                    self.assertNotEqual(value,"D",(i,n))


if __name__ == "__main__":
    unittest.main()
