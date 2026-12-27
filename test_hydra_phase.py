import csv
from dataclasses import replace
from pathlib import Path
import random
import re
import tempfile
import unittest

import blc
import hydra_frontier as hf
import hydra_phase as hp
import hydra_programs as src
import hydra_stack as hs
from atlas import numeral
from epsilon import term
from test_epsilon import nf

ROOT = Path(__file__).parent
CSV = ROOT / "results/hydra-window4.csv"


class Frontier(unittest.TestCase):
    def test_examples(self):
        actual = list(hf.frontier())
        op = r"(\g\a\b\y.y g g a b y)"
        bodies = [
            "m H m m m m", "m (m H m m m) m", "m H m m (m m) m",
            "m (m H m) m m m", "m H (m m) m m m", "m H m m m m m",
        ]
        expected = [term(r"\m." + body.replace("H", op)) for body in bodies]
        self.assertEqual(expected, actual)
        self.assertEqual([len(blc.encode(t)) for t in actual], [61]+[65]*5)
        self.assertEqual([hf.doubled_seed(t) for t in actual], [False]*4+[True, False])
        for i, t in enumerate(actual):
            self.assertEqual(nf((t, numeral(0))), (0,) if i == 0 else numeral(0))
            self.assertEqual(nf((t, numeral(1))), numeral(1))
            self.assertEqual(hf.prefix(t), hf.MAX_HEIGHT)
            for n in range(1, 6):
                p = hf.certificate(n)
                raw = hf.core(t, n)
                self.assertEqual(p.annotated(raw)[0], 0)
                for _ in range(12):
                    if not raw[1]:
                        break
                    p.step(raw, n)
                    raw = hs.raw_step(raw, 3, 2, n)[0]

    def test_printed_terms(self):
        note = (ROOT / "reports/321-domains.md").read_text()
        self.assertEqual(re.findall(r"^[01]{60,}$", note, re.MULTILINE),
                         [blc.encode(t) for t in hf.frontier()])

    def test_first_run(self):
        self.assertEqual(hf.prefix(src.program(3, 2, "square")), hf.MAX_HEIGHT)
        self.assertIsNone(hf.prefix(src.program(3, 3)))
        self.assertIsNone(hf.prefix((0,)))
        for m in range(5, 8):
            got = hf.Counter()
            for body in src.trees(m, src.operator(3, 2)):
                t = (body,)
                p = src.recognize(t)
                if p.state[0] == 4 and p.state[2]:
                    self.assertIs(p.numerical_tail, True)
                    k = hf.first_run(t)
                    got[k] += 1
                    self.assertEqual(min(k, 2), p.state[2])
            bits = 41+4*m
            self.assertEqual(got, hf.counts(bits)-hf.counts(bits-4))
        with (ROOT / 'results/hydra-programs-317.csv').open() as f:
            total = sum(int(r['open'])+int(r['fails_zero_tail_open'])
                        for r in csv.DictReader(f) if (r['depth'], r['copies']) == ('3','2'))
        self.assertEqual(sum(hf.counts().values()), total)
        self.assertEqual(total, 6082374)

    def test_comparison(self):
        for n in range(2, 9):
            cover = hf.cover(n)
            for t in hf.frontier():
                s = hf.core(t, n)
                self.assertTrue(hf.embeds(hs.initial(n, 3), s))
                if hf.doubled_seed(t):
                    self.assertTrue(hf.seed_step(n))
                else:
                    self.assertTrue(hf.embeds(s, cover))
            self.assertFalse(hf.embeds(cover, hs.initial(n+1, 3)))


class Certificates(unittest.TestCase):
    def test_phase(self):
        for d in range(3, 8):
            self.assertTrue(hp.infer(d, 1, [(d, 15)]).valid())
            for c in range(2, d):
                h = 3 if c == 2 else 2
                p = hp.infer(d, c, [(d, h)])
                self.assertTrue(p.valid())
                self.assertIsNone(hp.infer(d, c, [(d, h+1)]))
                t = hs.initial(h, d)
                for _ in range(15):
                    p.step(t, 3)
                    t = hs.raw_step(t, d, c, 3)[0]
                    if not t[1]:
                        break
        self.assertIsNone(hp.infer(3, 2, [(3,4)]))

    def test_archive(self):
        self.assertTrue(hp.check_csv(CSV, hf.starts(4)))
        self.assertFalse(hp.check_csv(CSV, hf.starts(5)))
        with tempfile.TemporaryDirectory() as d:
            f = Path(d)/"cert.csv"
            hf.save(f)
            self.assertEqual(f.read_bytes(), CSV.read_bytes())
        p = hf.certificate(4)
        self.assertEqual((len(p.states), len(p.ranks), max(p.ranks.values())), (139,67,15))
        self.assertFalse(replace(p, ranks=dict.fromkeys(p.ranks, 1)).valid())
        self.assertFalse(replace(p, states=frozenset()).valid())
        _, strict, weak, raises = hp.implications(p.states)
        self.assertEqual((len(strict), len(weak), len(raises)), (96,108,510))
        self.assertEqual(sum(p.ranks[a] < p.ranks[b] for _,a,b in raises), 44)
        # Disallowing raises altogether already fails at four.
        self.assertIsNone(hp.solve(p.ranks, list(hp.constraints(p.states)) +
                                    [(a,b,0) for _,a,b in raises]))

    def test_five_obstruction(self):
        self.assertIsNone(hp.infer_windows(hf.starts(5)))
        self.assertTrue(hf.certificate(5).valid())
        cycle = [(4,(0,0,0,1)), (4,(2,0,0,1)), (1,(0,0,0,2)),
                 (2,(0,0,1,1)), (2,(1,0,1,1)), (4,(1,0,0,1))]
        edges = set(hp.constraints(hp.close_windows(hf.starts(5))))
        for e in zip(cycle, cycle[1:] + cycle[:1], (0,1,1,0,1,0)):
            self.assertIn(e, edges)

    def test_raising(self):
        t = 0, (hs.leaf(1), hs.initial(2, 2))
        for _ in range(5):
            t = hs.apply(t, hs.leaf(0))
        p = hf.certificate(4)
        first = p.step(t, 4)[0]
        self.assertEqual(first[0], "raise_nest")
        _, path, (k, changes) = first
        self.assertEqual(changes, (((0,), 4),))
        before = p.annotated(t)
        for q, x in [((0,), 6), ((0,), 1), ((0,0), 4), ((1,), 4)]:
            with self.assertRaises(ValueError):
                hs.move(before, ("raise_nest", path, (k, ((q, x),))))
        with self.assertRaises(ValueError):
            hp.ordered_replay((0, (hs.leaf(1),hs.leaf(1))), [("nest", (0,), 1)])

    def test_window_moves(self):
        rng = random.Random(320)
        p = hf.certificate(4)
        by_prefix = {}
        for r, u in p.states:
            by_prefix.setdefault((r,u[:-1]), []).append(u[-1])
        def grow(level, prefix, fuel):
            opts = by_prefix.get((level % 5, prefix), [])
            if not opts:
                return None
            b = rng.choice(sorted(opts)) if level >= 3 else 0
            f = []
            if fuel:
                for _ in range(rng.randrange(1 if level < 3 else 0, 4)):
                    child = grow(level+1, prefix[1:]+(b,), fuel-1)
                    if child is not None:
                        f.append(child)
            return b, tuple(f)
        for _ in range(120):
            t = grow(0, (0,0,0), 6)
            p.step(t, rng.randint(1, 4))


if __name__ == "__main__":
    unittest.main()
