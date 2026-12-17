from collections import Counter
import csv
import gzip
import hashlib
import unittest

import atlas
import blc
import depth36
import growth36
import head36
import maps36
import power35
import tier35
import tier36
from symbolic import lam, replace
from arithmetic import I, D, M, R, P, it
from tier36 import OUT


class Tier36(unittest.TestCase):
    def test_replay(self):
        rows = list(growth36.rows(OUT/'resolutions.csv'))
        self.assertEqual(len(rows),385)
        redo = tier36.second([b for j,b,*_ in rows])
        self.assertEqual(redo,{b:(t,r,int(k),j,x) for j,b,t,r,k,x in rows})

    def test_closed_arithmetic(self):
        # Independent forward reductions for the one closed simplification
        # too large for the ordinary bounded simplifier.
        def normal(t):
            if type(t)==int:
                return t
            if lam(t):
                return (normal(t[0]),)
            a = normal(t[0])
            if lam(a):
                return normal(replace(a[0], t[1]))
            return a, normal(t[1])

        program = blc.parse('010001100110100001011001100110001010')
        self.assertEqual(normal(program), (((0,(0,(0,I))),0),))

    def test_depth(self):
        self.assertTrue(depth36.constructor(((0,1),0)))
        self.assertFalse(depth36.constructor((0,0)))
        self.assertFalse(depth36.constructor((0,1)))
        self.assertFalse(depth36.constructor(((1,0),0)))
        self.assertTrue(depth36.reversal((it(((0,1),),it(R,M,P),P),)))
        self.assertEqual(depth36.reversal_trace(8),[0,6,5,3,0,6,0,6,5])
        f = blc.parse('000101010101100000011011010100011010')
        for n in range(2,9):
            self.assertEqual(power35.abstract(f,n,24,12)[0],'short' if n==8 else 'N')
        self.assertEqual([tier36.table(n) for n in (2,3)],[0,1])

    def test_head(self):
        self.assertIsNone(head36.pump((D,I)))
        self.assertIsNone(head36.pump(((I,I),I)))
        self.assertIsNone(head36.pump(((I,),(D,D))))
        self.assertTrue(head36.pump((D,D)))
        for n in range(10):
            self.assertIsNone(head36.pump(((atlas.numeral(n),I),D)))

    def test_bounds(self):
        self.assertEqual(hashlib.sha256((OUT/'bounds.csv').read_bytes()).hexdigest(),
                         '1a3784e3d88afb82f95d612095c6c5d14ca7d4e79953baa82cb5fd76d6ed79ea')
        for j,b,g,r,x in growth36.rows(OUT/'bounds.csv'):
            if r in ('map','fixed'):
                self.assertEqual(maps36.compile_level(blc.parse(g)),(r,x))
            if r=='first-order':
                self.assertTrue(growth36.first_order(blc.parse(g)))

    def test_census(self):
        counts = Counter()
        unplaced = {b for b,*_ in growth36.rows(OUT/'frontier.csv')}
        self.assertEqual(len(unplaced),2562)
        peak = []
        with gzip.open(OUT/'growth.csv.gz','rt') as src:
            programs = dict(csv.reader(src))
            del programs['program']
        self.assertNotIn("2239",programs.values())
        equal = list(growth36.rows(OUT/"equal.csv"))
        self.assertEqual(len(equal),1492)
        for b,a,j in equal:
            self.assertEqual(programs[b],j)
            self.assertEqual(tier35.simplify(blc.parse(b)),tier35.simplify(blc.parse(a)))
        self.assertEqual({b for b,j in programs.items() if not j},unplaced)
        with gzip.open(OUT/'strict.csv.gz','rt') as src:
            rows = csv.reader(src)
            next(rows)
            for b,t,r,k in rows:
                counts[t]+=1
                if t=='yes':
                    programs.pop(b)
                elif int(k)>=8:
                    peak.append((b,k))
        self.assertFalse(programs)
        self.assertEqual(counts,dict(yes=1321927,no=9826725))
        self.assertEqual(peak,[('000101010101100000011011010100011010','8')])
