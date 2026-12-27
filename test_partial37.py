"""Archive, residue, inference, and adversarial tests for reports 302 and 307."""
import itertools
import unittest

import actions37 as action
from atlas import numeral
import blc
from blocks_bound import named
import census37 as census
from frontier37 import contract
import indices
from negative42 import observe
import probes37
import reset37
import witness37
from screen37 import simplify
from symbolic import D


class Rules(unittest.TestCase):
    def test_intersection(self):
        # A two-cycle exchanges N and A. Branches may not borrow one
        # another's conclusions when the input parity isn't fixed.
        row = (15, 2, 8, 4, 0)
        self.assertEqual(action.tail(row, 4, 0, 2), 4)
        self.assertEqual(action.tail(row, 4, 1, 2), 8)
        self.assertEqual(action.tail(row, 4, 0, 1), 0)
        for row in itertools.product((0, 2, 4, 6), repeat=5):
            for m in (0, 2, 4, 6):
                observed = [15]*6
                x = m
                for i in range(50):
                    if i >= 16:
                        observed[i % 6] &= x
                    x = action.union(row, x)
                self.assertEqual(observed, [action.tail(row, m, r, 6) for r in range(6)])

    def test_refusals(self):
        self.assertEqual(len(census.MODELS), 60)
        self.assertTrue(action.prove(((D, D),), census.MODELS))
        for b in list(census.LEADERS) + [reset37.D]:
            self.assertIsNone(action.prove(blc.parse(b), census.MODELS))
        for f in [(0,), ((0, 0),), (numeral(2),), named(r"\m.m D m")]:
            self.assertIsNone(action.prove(f, census.MODELS))
        with self.assertRaises(ValueError):
            action.Model([0, 0])

    def test_probes(self):
        results = {name: observe(g, 2, 20000)
                   for name, g, grow in probes37.contexts((numeral(2),))}
        self.assertEqual(results, dict(outer=4, square=256, self=4, two=4, feedback=16,
                                       erase=2, unit=2, zero=2, trap=2, sandwich=4, **{'pass': 2}))

    def test_contraction(self):
        # Fold powers of a constant function under binders without
        # confusing a new bound variable with the program input.
        self.assertEqual(contract(named(r"\m\a.m (\b.a)")), named(r"\m\a\b.a"))
        self.assertEqual(contract(named(r"\m.m m I")), named(r"\m.I"))
        for t in (r"\m\a.a I", r"\m\a.a (\b.m)", r"\m.m (\a.a m)", r"\m.m"):
            self.assertEqual(contract(named(t)), named(t))
        self.assertEqual(contract(((D, D),)), ((D, D),))

    def test_shared_dag(self):
        x = 'n'
        for _ in range(80):
            x = ('^', x, x)
        self.assertEqual(indices.lower(x, 2), 6)
        self.assertTrue(indices.contains('n', x))
        self.assertFalse(indices.contains('z', x))
        self.assertEqual(indices.lower(('-', x, 3), 2), 3)


class Ledgers(unittest.TestCase):
    def test_prior(self):
        old = census.read("prior")
        self.assertEqual(old, [{k: str(v) for k, v in r.items()} for r in census.prior()])
        self.assertEqual(sorted(int(r["record"]) for r in old), [-1, 0, 0, 1, 4])

    def test_complete(self):
        final = census.read("frontier")
        self.assertEqual(census.next35(final), census.read("next35"))
        self.assertEqual(census.read("open"), [r for r in final if r["bound"] == "?"])
        self.assertEqual(census.read("total"),
                         [r for r in final if r["bound"] in ("?", "wide") and not r["exclusion"]])
        self.assertEqual({r["program"] for r in final if r["bound"] in census.LEADERS.values()},
                         set(census.LEADERS))
        for row in census.read("summary"):
            s = {k: int(v) for k, v in row.items()}
            n = s["bits"]
            a = census.verify(n)
            rs = [r for r in final if int(r["bits"]) == n]
            self.assertEqual([r["program"] for r in a], [r["program"] for r in rs])
            self.assertEqual(len(rs), s["extra"])
            self.assertEqual(s["below_L"] + s["wide"] + s["open"] + s["resets"], s["total"])
            self.assertEqual(s["total"], blc.count("bits", n))
            self.assertEqual(s["below_L"], s["total"]-s["extra"]+s["action"]+s["probe"]-s["both"])
            self.assertEqual(s["open_without_witness"], sum(
                r["bound"] == "?" and not r["exclusion"] for r in rs))
            self.assertEqual(s["total_vs_B"], sum(
                r["bound"] in ("?", "wide") and not r["exclusion"] for r in rs))
            self.assertEqual(s["open"], sum(r["bound"] == "?" for r in rs))
            self.assertEqual(s["action"], sum(bool(r["action"]) for r in rs))
            self.assertEqual(s["probe"], sum(r["probe"] not in ("", "resource") for r in rs))
            for r in census.read(f"screen{n}"):
                self.assertEqual(blc.encode(simplify(blc.parse(r["program"]))), r["rep"])

    def test_replay(self):
        for r in census.read("frontier"):
            f = blc.parse(r["program"])
            if r["exclusion"].startswith(("large-", "late-", "pump-200")):
                self.assertTrue(witness37.replay(r["program"], r["exclusion"]), r)
            if r["action"]:
                self.assertEqual(r["action"], action.prove(f, census.MODELS))
            if r["probe"] not in ("", "resource"):
                self.assertEqual(r["probe"], probes37.prove(f))
            if r["bound"] not in ("low", "wide"):
                self.assertEqual(reset37.signs(r["program"], reset37.D), r["vs_D"])
                self.assertEqual(reset37.signs(r["program"], reset37.CLOCK), r["vs_clock"])
