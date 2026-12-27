"""Cross-check return families and giant-wave formulas against raw steps."""
from collections import Counter
import random
import unittest

import hydra_frames as fr
import hydra_stack as hs
import hydra_wave as wave


def direct(frames, phase, indices, limit, guard=False):
    """No recursion on frame formulas. Run the literal tree until return."""
    t = frames[-1]
    for v in reversed(frames[:-1]):
        t = hs.apply(t, v)
    for i in range(limit+1):
        p = hs.head(t)
        if len(p) == 3 and hs.at(t, p) == hs.leaf(0):
            for j in (0, 1):
                a, f = hs.at(t, p[:j])
                if (a, f[:-1]) != frames[j]:
                    raise ArithmeticError("older frame changed")
            a, f = hs.at(t, p[:2])
            return fr.Return((a, f[:-1]), i)
        if i == limit:
            raise fr.BudgetExceeded
        r = (phase+len(p)-3) % 5
        if guard and r == 1 and indices[r] > 1 and hs.at(t, p) == hs.leaf(0):
            a, f = hs.at(t, p[:-1])
            if not fr.pure((a, f[:-1])):
                raise fr.ImpureCopy
        t = hs.raw_step(t, 3, 2, indices[r])[0]


def outcome(fn):
    try:
        return fn()
    except (fr.BudgetExceeded, fr.ImpureCopy) as exc:
        return type(exc)


class Families(unittest.TestCase):
    def test_compare(self):
        rng = random.Random(325)
        for rule, indices in [
                (None, (2, 2, 2, 2, 2)),
                (fr.Rule("sparse", (0, 3)), (3, 1, 2, 2, 1)),
                (fr.Rule("sparse", (0, 3), 2), (2, 1, 3, 1, 2)),
                (fr.Rule("ladder", (0,)), (2, 1, 2, 2, 2)),
                (fr.Rule("guarded", (0,)), (2,)*5)]:
            guard = rule is not None and rule.name == "guarded"
            audit, results = Counter(), Counter()

            def make(p, fuel=2):
                ladder = rule is not None and rule.name != "sparse"
                b = rng.randrange(6-p if ladder else 7)
                if ladder and p == 4:
                    return b, (hs.leaf(0),)*rng.randrange(2)
                if not fuel or rule and (p+1) % 5 in rule.boundaries:
                    return hs.leaf(b)
                return b, tuple(make((p+1) % 5, fuel-1)
                                for _ in range(rng.randrange(2)))

            for i in range(150):
                r = i % 5
                q = rule.phase(r) if rule else r
                frames = tuple(make((q-3+j) % 5) for j in range(4))
                machine = fr.Machine(indices, rule, limit=32)
                result = outcome(lambda: machine.first_zero(frames, r))
                self.assertEqual(result, outcome(lambda: direct(frames, r, indices, 32, guard)))
                results[type(result) if isinstance(result, fr.Return) else result] += 1
                audit.update(machine.audit)
            self.assertGreater(results[fr.Return], 0)
            if rule:
                self.assertTrue(all(audit["charged", i] for i in range(5)))
            if guard:
                self.assertGreater(results[fr.ImpureCopy], 0)

    def test_classification(self):
        self.assertEqual(fr.census(5), {"sparse": 21, "ladder": 3, "unknown": 8})
        self.assertEqual(fr.certify(50, (7, 1, 3, 8, 1)).name, "sparse")
        self.assertEqual(fr.certify(5, (5, 1, 5, 5, 5)).name, "ladder")
        self.assertIsNone(fr.certify(5, (5,)*5))
        self.assertIsNone(fr.certify(6, (5, 1, 5, 5, 5)))
        with self.assertRaises(ValueError):
            fr.certify(5, (0, 1, 2, 3, 4))
        with self.assertRaises(ValueError):
            fr.Machine((5,)*5, fr.Rule("ladder", (0,)))
        with self.assertRaises(ValueError):
            fr.Machine((2, 1, 2, 2, 2), fr.Rule("ladder", (0,))).first_zero(
                (hs.leaf(0),)*3 + (hs.leaf(2),), 4)

    def test_return_is_ordered(self):
        frames = (hs.leaf(0),)*3 + (hs.leaf(1),)
        actual = fr.Machine((5,)*5, fr.Rule("guarded", (0,))).first_zero(frames, 0)
        self.assertEqual(actual.steps, 7)
        self.assertEqual(actual.parent[1], tuple((0, (hs.leaf(0),)*i)
                                                for i in reversed(range(5))
                                                for _ in range(4)))

    def test_discount(self):
        rule = fr.Rule("sparse", (0, 3))
        self.assertEqual(rule.weight(tuple(map(hs.leaf, (0, 1, 1, 4))), 2),
                         ((4,), (1,), (0,)))
        # Every zero descendant contributes to the order of its pending family.
        self.assertGreater(fr.zero_order((hs.initial(0, 2),)),
                           fr.zero_order((hs.initial(0, 1),)*100))

    def test_guard(self):
        rule = fr.Rule("guarded", (0,))
        t = hs.initial(5, 3)
        seen = []
        for i in range(32):
            p = hs.head(t)
            if (len(p)-3) % 5 == 1 and hs.at(t, p) == hs.leaf(0):
                seen.append(i+1)
                a, f = hs.at(t, p[:-1])
                self.assertTrue(fr.pure((a, f[:-1])))
            t = hs.raw_step(t, 3, 2, 5)[0]
        self.assertEqual(seen, [32])
        for bad in (hs.leaf(1), hs.initial(1, 1)):
            with self.assertRaises(fr.ImpureCopy):
                fr.Machine((5,)*5, rule).first_zero(
                    (hs.leaf(0),)*3 + (hs.apply(hs.leaf(0), bad),), 0)


class Wave(unittest.TestCase):
    def test_first(self):
        a = wave.replay_first()
        self.assertEqual((30+a.first, a.ones, a.zeros), (19577, 62500, 20))
        self.assertEqual(a.copies, 12500*5**3125)
        self.assertEqual(len(str(30+a.full)), 2188)

    def test_transfer(self):
        for n in (5, 6, 8, 12):
            self.assertEqual(wave.prefix(n), wave.start(n))

    def test_full(self):
        for width in range(2, 8):
            a = wave.counts(2, width)
            t = wave.start(width)
            for i in range(a.full):
                p = hs.head(t)
                if i == a.first:
                    self.assertEqual(p, (0, 0, a.ones+a.zeros))
                    self.assertEqual(hs.at(t, p), hs.leaf(0))
                if i > a.first:
                    self.assertFalse(len(p) == 4 and hs.at(t, p)[0])
                t = hs.raw_step(t, 3, 2, 2)[0]
            p = hs.head(t)
            self.assertEqual((len(p), p[1], hs.at(t, p)), (4, a.copies, hs.leaf(1)))
            self.assertTrue(all(v[0] == 2 for v in hs.at(t, (0,))[1]))


if __name__ == "__main__":
    unittest.main()
