"""Independent finite replays of the hydra and syntax proofs, notes 315–317."""
from collections import Counter
import csv
import re
import tempfile
from pathlib import Path
import unittest

import blc
from atlas import numeral
from epsilon import term
from last_loss import literal
import hydra_stack as hs
import hydra_programs as hp
from test_epsilon import nf


def named_operator(d, c):
    args = [f"a{i}" for i in range(d-1, 0, -1)] + ["y"]
    return term("".join("\\"+v for v in ["g"]+args) + "." +
                " ".join(["y"]+["g"]*c+args))


def read_tree(t, d, c, n):
    """Expand the atoms back to genuine lambda terms."""
    root, children = t
    result = numeral(n)
    for _ in range(root):
        result = named_operator(d, c), result
    for op in children:
        result = read_tree(op, d, c, n), result
    return result


def rig(t):
    """Keep the operators rigid when comparing the positive-head rule."""
    b, children = t
    result = b
    for op in children:
        result = rig(op), result
    return result


class Moves(unittest.TestCase):
    def test_report_codes(self):
        report = Path(__file__).with_name("reports") / "315-hydras.md"
        codes = re.findall(r"^[0-9]+ ([01]{40,})$", report.read_text(), re.MULTILINE)
        self.assertEqual(codes, [blc.encode(hp.program(3, 3, k)) for k in ("linear", "power")])

    def test_compiler(self):
        counts = hs.audit(300)
        for key in ["nest", "prune", "contract", "lower", "zero",
                    "base", "near", "equal", "far"]:
            self.assertGreater(counts[key], 0)
        t = hs.initial(2, 3)
        for k in range(60):
            actions = hs.certificate(t, 3, 3, 2)
            v, _ = hs.raw_step(t, 3, 3, 2)
            self.assertEqual(hs.replay(hs.paint(t, 3), actions), hs.paint(v, 3))
            t = v

    def test_illegal(self):
        t = 2, (hs.leaf(1),)
        for action in [("contract", (), 0), ("lower", (), 2),
                       ("nest", (0,), 1), ("zero", (0,), 1)]:
            with self.assertRaises(ValueError):
                hs.move(t, action)
        # 0(0(0(2(0(0(1)))))) has a new head paint too large for this proof.
        t = hs.leaf(1)
        for i in (0, 0, 2, 0, 0, 0):
            t = hs.apply(t, hs.leaf(i))
        p = hs.head(t)
        v, _ = hs.raw_step(t, 3, 2, 2)
        self.assertEqual(hs.at(hs.paint(t, 3), p)[0], 1)
        self.assertEqual(hs.at(hs.paint(v, 3), p)[0], 2)
        with self.assertRaises(ValueError):
            hs.certificate(t, 3, 2, 2)

    def test_positive_step_against_beta(self):
        # A head X_2 unfolds once, leaving X_1 and X_0 as free variables.
        for d in range(1, 6):
            for c in range(max(1, d-1), d+2):
                old = (named_operator(d, c), 1)
                raw = hs.leaf(2)
                for i in range(d):
                    arg = (0, i % 2)
                    old = old, arg
                    raw = hs.apply(raw, hs.apply(hs.leaf(0), hs.leaf(i % 2)))
                result, inc = hs.raw_step(raw, d, c, 2)
                self.assertEqual(inc, 0)
                self.assertEqual(nf(((old,),)), ((rig(result),),))

    def test_zero_counter(self):
        for d, c in [(1, 1), (2, 2), (3, 3), (3, 4), (4, 5)]:
            for j in (0, 1, 2):
                t = hs.initial(j, d)
                self.assertEqual(nf(read_tree(t, d, c, 1)), numeral(1))
                count = 0
                for _ in range(1000):
                    if not t[1]:
                        break
                    t, inc = hs.raw_step(t, d, c, 1)
                    count += inc
                self.assertEqual((t, count), (hs.leaf(0), 1))
        t = hs.initial(0, 3)
        count = 0
        while t[1]:
            t, inc = hs.raw_step(t, 3, 3, 2)
            count += inc
        self.assertEqual(count, 4)
        self.assertEqual(2**(2**count), 65536)

    def test_projection(self):
        # Use a nontrivial Y with two children. Marks occur only at the
        # root and its immediate children. Lower fresh copies back to zero.
        y = 7, (hs.leaf(0), hs.leaf(4))

        def mark(t):
            return 7, y[1] + tuple((7, y[1]+u[1]) for u in t[1])

        for n, j, steps in [(1, 2, 500), (2, 0, 100), (2, 1, 120), (2, 2, 120)]:
            raw = hs.initial(j, 3)
            current = mark(raw)
            pops = 0
            for _ in range(steps):
                if not raw[1]:
                    break
                path = hs.head(raw)
                nxt, inc = hs.raw_step(raw, 3, 3, n)
                if inc:
                    self.assertEqual(current[1][-1], y)
                    current = current[0], current[1][:-1]
                    pops += 1
                else:
                    active = hs.head(current)
                    out, _ = hs.raw_step(current, 3, 3, n)
                    if hs.at(raw, path)[0]:
                        branch = hs.at(out, active)
                        target = hs.at(nxt, path)

                        def embeds(s, t):
                            # In a copy the additional children are a prefix.
                            return (s[0] <= t[0] and len(s[1]) <= len(t[1]) and
                                    all(embeds(i, k) for i, k in
                                        zip(reversed(s[1]), reversed(t[1]))))

                        self.assertTrue(embeds(target, branch))
                        out = hs.splice(out, active, (target,))
                    current = out
                self.assertEqual(current, mark(nxt))
                raw = nxt
            if j == 0 or n == 1:
                self.assertEqual(current, y)
                self.assertEqual(pops, n**n)


class Sources(unittest.TestCase):
    def test_examples(self):
        for d in range(1, 6):
            for c in range(1, 6):
                self.assertEqual(hp.operator(d, c), named_operator(d, c))
                for clock in ("linear", "square", "power"):
                    t = hp.program(d, c, clock)
                    p = hp.recognize(t)
                    self.assertEqual((p.depth, p.copies), (d, c))
                    self.assertEqual(nf((t, numeral(0))), numeral(0) if p.state[1] == "Z" else (0,))
                    self.assertEqual(nf((t, numeral(1))), numeral(1))
        self.assertIsNone(hp.recognize((0,)))
        self.assertIsNone(hp.recognize(((hp.operator(3, 3), hp.operator(3, 3)),)))
        for c, clock, bits, answer, lower in [
                (1, "linear", 54, "I_at_zero", ""),
                (2, "linear", 61, "I_at_zero", "above_small_veblen"),
                (3, "linear", 68, "I_at_zero", "above_58_minus"),
                (3, "square", 72, "I_at_zero", "above_third_diagonal"),
                (3, "power", 72, "strict", "above_third_diagonal"),
                (4, "power", 79, "I_at_zero", "above_third_diagonal")]:
            t = hp.program(3, c, clock)
            proof = hp.recognize(t)
            self.assertEqual((len(blc.encode(t)), proof.result, proof.lower), (bits, answer, lower))

    def test_small_trees(self):
        for d, c in ((3, 1), (3, 2), (3, 3), (4, 2), (4, 3)):
            h = hp.operator(d, c)
            for m, (size, counts) in enumerate(hp.census(d, c, len(blc.encode(h))+26)):
                observed = Counter()
                for body in hp.trees(m, h):
                    t = body,
                    p = hp.recognize(t)
                    observed[p.result] += 1
                    self.assertEqual(len(blc.encode(t)), size)
                    self.assertEqual(literal(nf((t, numeral(1)))), p.result != "shape")
                    if p.result != "shape":
                        self.assertEqual(nf((t, numeral(0))), numeral(0) if p.state[1] == "Z" else (0,))
                self.assertEqual(observed, Counter({k: counts[k] for k in hp.COLUMNS[:5]}))

    def test_archive(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d)/"out.csv"
            hp.save(100, f)
            self.assertEqual(f.read_bytes(), hp.OUT.read_bytes())
        totals = Counter()
        with hp.OUT.open() as f:
            for row in csv.DictReader(f):
                totals.update({k: int(row[k]) for k in hp.COLUMNS})
        self.assertEqual(sum(totals[k] for k in hp.COLUMNS[:5]), 938793689)
        self.assertEqual(totals["strict"], 110375825)
        self.assertEqual(totals["I_at_zero"], 218038424)
        self.assertEqual(totals["fails_zero_tail_open"], 76909)
        self.assertEqual(totals["open"], 49214)
        self.assertEqual(hp.audit(72)["strict_above_third_diagonal"], 1)


if __name__ == "__main__":
    unittest.main()
