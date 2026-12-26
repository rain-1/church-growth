import unittest

import blc
import epsilon as ep
import goodstein as gs
from ait_replay import output
from atlas import numeral
from epsilon_cost import Cost, measure
from last_loss import contract
from omega_ladder import operator
from symbolic import D, I
from test_ait import trees


def nf(t, limit=4000):
    for _ in range(limit):
        result = contract(t)
        if result is None:
            return t
        t = result
    raise TimeoutError("large beta reduction")


def layer(i, *, copy=False, raw=False):
    """Independently construct the expected normal forms with de Bruijn indices."""
    t = (i + 1, 0) if raw else (0, 0) if copy else 0
    for j in reversed(range(i + 1)):
        t = (t, j)
    for _ in range(i + 1 + raw):
        t = (t,)
    return t


class Epsilon(unittest.TestCase):
    def test_strict(self):
        programs = list(ep.examples())
        self.assertEqual([len(blc.encode(t)) for t in programs], [77, 79, 79, 81, 81, 87, 117])
        for sign, t in zip([-1, -1, -1, 1, 1, -1, 0], programs, strict=True):
            proof = ep.recognize(blc.parse(blc.encode(t)))
            self.assertTrue(proof.strict)
            self.assertEqual(proof.sign, sign)
            self.assertEqual(nf((t, numeral(0))), numeral(0))
            self.assertEqual(nf((t, numeral(1))), numeral(2 if sign == 0 else 1))
        self.assertEqual(output(ep.program("original"), 2), 256)
        self.assertNotEqual(ep.START, ep.ZERO)

    def test_clocks(self):
        factors = [q for i in range(1, 4) for q in trees(i)]
        for family in ep.FAMILIES:
            for a in factors:
                for tail in [(), (0,), ((0, 0),)]:
                    t = ep.program(family, (a, *tail))
                    proof = ep.recognize(t)
                    z = nf((t, numeral(0)))
                    self.assertIn(z, (I, ep.ZERO, numeral(1)))
                    self.assertEqual(proof.strict, z != I)
                    self.assertEqual(output(t, 1), 2 if family == "exact" else 1)
                    if proof.clock.leaves > 1:
                        self.assertEqual(proof.sign, 1 if proof.strict else None)
                    wrapped = ep.recognize(ep.force(t))
                    self.assertEqual(wrapped is not None, proof.strict)
                    if wrapped:
                        self.assertTrue(wrapped.forced)

    def test_stack(self):
        # Put a rigid continuation at the top. This exposes *all* layers
        # without asking the highest one to run the lower ones.
        for n in range(13):
            for op, seed, start in [(ep.COPY, ep.START, 0), (ep.TROMP, ep.START, 0),
                                    (ep.TROMP, ep.NEXT, 1)]:
                t = (((numeral(n), op), 0), seed)
                expected = (0, layer(n + start, raw=True))
                for i in reversed(range(start, n + start)):
                    w = layer(i, copy=(op == ep.COPY))
                    if op == ep.TROMP:
                        self.assertEqual(w, operator(i) if i else D)
                    expected = expected, w
                self.assertEqual(nf((t,)), (expected,))
                if start:
                    self.assertEqual(nf((ep.FINISH, layer(n + 1, raw=True))), operator(n + 1))

    def test_controls(self):
        for factors in ((), ((0,),), (1,)):
            with self.assertRaises(ValueError):
                ep.program("copy", factors)
        bad = ep.program("original", ((0, 0),))
        self.assertIsNone(ep.recognize(bad).sign)
        self.assertEqual(nf((bad, ep.ZERO)), I)
        self.assertIsNone(ep.recognize(ep.force(bad)))
        for t in [ep.COPY, I, (D, D), (ep.program()[0][0],), ((ep.program()[0], I),)]:
            self.assertIsNone(ep.recognize(t))


class CostTests(unittest.TestCase):
    def test_exact_costs(self):
        for n, expected in enumerate([Cost(7, 0), Cost(14, 1), Cost(996, 256)]):
            m = ep.program("original"), numeral(n)
            self.assertEqual(measure(m), expected)
            result = blc.run(((m, I), numeral(n)), limit=2000, nodes=200000)
            self.assertEqual((result.status, result.steps), ("halt", expected.forced))
        for n in range(17):
            for t in [numeral(n), (I, numeral(n)), ((ep.ZERO, (D, D)), numeral(n))]:
                self.assertEqual(measure(t).copies, n)
                self.assertEqual(measure(t).forced, blc.run(((t, I), ep.ZERO)).steps)
        with self.assertRaises(TimeoutError):
            measure((D, D), limit=50)
        with self.assertRaises(ValueError):
            measure(((1,),))

    def test_forced_identity(self):
        for f in ep.examples():
            for n in range(2):
                call = ep.force(f), numeral(n)
                self.assertEqual(nf(call), numeral(n))
                self.assertEqual(blc.run(call, limit=10000, nodes=200000).steps,
                                 measure((f, numeral(n))).forced)


class Goodstein(unittest.TestCase):
    def test_borrow(self):
        for b in range(2, 8):
            for v in range(1, 81):
                t = gs.hereditary(v, b)
                self.assertEqual(gs.read(t, b), v)
                c = b + 1
                rebased = gs.read(t, c)
                self.assertEqual(gs.hereditary(rebased, c), t)
                self.assertEqual(gs.pred(t, c), gs.hereditary(rebased - 1, c))

    def test_diagonal(self):
        for b in range(2, 7):
            v = 1
            for i in range(3):
                self.assertEqual(gs.hereditary(v, b), gs.tower(i))
                v = b ** v
        self.assertEqual([gs.length(k) for k in range(4)], [0, 1, 3, 5])
        self.assertEqual(gs.length(3, limit=5), 5)
        self.assertEqual(gs.hereditary(65536, 2), gs.tower(4))
        for r in range(32):
            self.assertEqual(gs.hereditary(65536 + r, 2), gs.tower(4) + gs.hereditary(r, 2))
        with self.assertRaises(ValueError):
            gs.length(0, limit=-1)
        with self.assertRaises(TimeoutError):
            gs.length(4)
        with self.assertRaises(OverflowError):
            gs.read(gs.tower(5), 2)

    def test_ordinal_fold(self):
        p = ep.term(r"\n.n (\a\s\l.a (\p\z.l (\i.i p z)) (\q\z.l (\i.q i z)) s)"
                    r" (\s\l.s) (\f\x.x f x) (\g\x.g x x) (\m\f\x.f (m f x)) n")
        self.assertEqual(len(blc.encode(p)), 148)
        for n in (0, 1):
            self.assertEqual(nf((p, numeral(n))), nf((ep.program(), numeral(n))))
