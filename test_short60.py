"""Fast fixture and rule checks. The two exhaustive replays are in reports 464 and 467."""
from collections import Counter
import csv
from pathlib import Path
import unittest

from ladder51 import H
from literal49 import shown
from short60 import abstract, compare, decoration, shapes, small_spine, word
from tick_census import normalize
from verify_61 import M, T, app, encode, parse, step

ROOT = Path(__file__).resolve().parent


def read(name):
    with (ROOT / 'results' / name).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def erase(t, d=0):
    if t == H:
        return d+1
    if isinstance(t, int):
        return t
    return tuple(erase(child, d+(len(t)==1)) for child in t)


class Short60(unittest.TestCase):
    def test_orders(self):
        rules = list(shapes())
        self.assertEqual(len(set(rules)), 120)
        self.assertIn(encode(T), [s.replace('@', encode(M)) for s in rules])
        rows = read('orders60.tsv')
        self.assertEqual(len(set(row['source'] for row in rows)), 352)
        self.assertEqual(Counter(int(r['bits']) for r in rows),
                         {57: 30, 58: 44, 59: 107, 60: 171})
        for row in rows:
            src = row['source']
            self.assertEqual(int(row['bits']), len(src))
            t = parse(src)
            self.assertEqual(shown(t), row['term'])
            self.assertIn(encode(M), src)
            pre, post = rules[int(row['rule'])].split('@')
            # An arbitrary filler separates the two fixed segments.
            self.assertIn(post, src.split(pre, 1)[1])

    def test_expansions(self):
        trees = {}
        wins = {}
        for row in read('trees60.tsv'):
            src = row['source']
            self.assertEqual(int(row['bits']), len(src))
            t = parse(src)
            probe = (erase(t),)
            self.assertEqual(probe, abstract(src.replace(encode(H), '@')))
            x, = normalize(probe)
            self.assertEqual(word(x), row['tree'])
            self.assertNotIn(x, trees)
            trees[x] = len(src)
            if int(row['record']):
                wins[len(src)] = x
        self.assertEqual(len(trees), 72)
        self.assertEqual(sorted(wins), [33, 43, 47, 51, 55, 57, 59])
        self.assertEqual(wins[57], app(*([app(1, 1, 1)]*3)))
        for x, n in trees.items():
            w = wins[max(k for k in wins if k <= n)]
            self.assertEqual(compare(x, w), '=' if w == x else '<')
            if w != x:
                self.assertEqual(compare(w, x), '?')

    def test_decorations(self):
        # lambda f x. f (lambda z. x z) and the captured impostor
        one = (((2, ((2, 1),)),),)
        bad = (((2, ((1, 1),)),),)
        self.assertEqual(decoration(one), 1)
        self.assertIsNone(decoration(bad))
        self.assertIsNone(decoration(((1,),)))  # zero
        self.assertIsNone(decoration(H))
        self.assertEqual(decoration(normalize((one, M))), 2)
        self.assertEqual(small_spine((M, M)), 0)

    def test_swapped(self):
        L = (app(1, H, 1, 1),)
        src = ((app(1, 1),), L)
        self.assertEqual(encode(src), '010001101000010101100000010101100000011100111010110101010')
        self.assertEqual(step(step(step(src))), app(H, H, H, H, L, L))
