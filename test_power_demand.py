import csv
from dataclasses import replace
from pathlib import Path
import unittest

from ait_replay import output
import blc
import demand_race as census
import power_colours as colours
import power_demand as p
import tower_digits
import tower_round42 as earlier
from symbolic import D, I


ROOT = Path('results')


class Power(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (ROOT/'demand-race.csv').open() as f:
            cls.rows = list(csv.DictReader(f))
        cls.sources = {(int(r['bits']), int(r['row'])): blc.parse(r['program']) for r in cls.rows}

    def test_identification(self):
        for size, i, r, arg in [(42,338,1,p.N), (42,342,1,p.N), (42,332,2,p.N),
                                (44,747,1,p.ID), (44,1749,2,p.ID)]:
            t = self.sources[size,i]
            self.assertEqual([output(t,n) for n in (0,1)], [0,1])
            counts, body, seed, probe = next(p.shapes(t))
            self.assertEqual((body,seed,probe), (colours.builder(r),p.N,arg))
            for n in range(2, 8):
                clock = {338:n*n, 342:n**n, 332:n, 747:(n**n)**n, 1749:n}[i]
                self.assertEqual(p.clock(counts,n,12), min(12,clock))
            # Independent older evaluator on the small successful heights.
            for n in ({332:(2,3,4,5), 1749:(2,3,4,5), 747:()}.get(i,(2,))):
                earlier.audit(next(iter(earlier.programs(t))),n,1)

    def test_thresholds(self):
        for r in range(1,9):
            body = colours.builder(r)
            self.assertTrue(p.propagates(body))
            for parity in (0,1):
                for arg in (p.N,p.ID):
                    first = 3 if r%2 and (parity or arg==p.ID) else 5
                    for h in range(1,8):
                        key = h,arg
                        proof = p.discover(body,p.N,parity,key)
                        if parity and not r%2 or h < first:
                            self.assertIsNone(proof)
                            table = p.Table(body,p.N,parity)
                            table.saturate(h)
                            y = table.facts[key]
                            if arg == p.N or r%2==0:
                                self.assertEqual(table.apply(y,p.N),p.N)
                        else:
                            self.assertTrue(p.replay(body,p.N,parity,key,proof))
                            self.assertEqual(proof.path[-1], (1,2) if r%2 else (2,3))

    def test_induction(self):
        for r in (2,4,6,8):
            body = colours.builder(r)
            rules, order = colours.discover(body,1)
            self.assertEqual(order,(1,2))
            self.assertEqual([rules[1,j] for j in colours.TAGS], [0,0,-1,0,-1])
            self.assertEqual([rules[2,j] for j in colours.TAGS], [-1,0,-1,0,-1])
            self.assertFalse(colours.verify(body,1,rules,(2,1)))
            self.assertFalse(colours.verify(body,0,rules,order))
            self.assertFalse(colours.verify(body,1,{**rules,(1,0):-1},order))
        self.assertIsNone(colours.discover(colours.builder(1),1))

    def test_failed_certificates(self):
        body = colours.builder(1)
        key = 3,p.N
        proof = p.discover(body,p.N,1,key)
        self.assertEqual((len(proof.finite),proof.path),(4,((3,0),(1,2),(1,2))))
        for bad in (replace(proof,finite=proof.finite[:-1]),
                    replace(proof,finite=tuple(reversed(proof.finite))),
                    replace(proof,path=((3,0),(3,0))),
                    replace(proof,path=proof.path[:-1])):
            self.assertFalse(p.replay(body,p.N,1,key,bad))
        self.assertFalse(p.replay(body,p.N,0,key,proof))
        self.assertIsNone(p.certificate((D,D)))
        self.assertFalse(p.propagates(((0,1),1)))
        # X_2 N = N (X_1 N), and N can hide an unfinished argument.
        table = p.Table((0,(1,0)),p.N,1)
        self.assertEqual(table.evaluate((2,p.N)),(None,None))
        # The third call is speculative at even counts, mandatory at odd ones.
        for parity, expected in [(0,None), (1,(1,2))]:
            table = p.Table(body,p.N,parity)
            table.facts = {(1,0):1, (1,1):2}
            with self.assertRaises(p.Wait) as caught:
                table.apply(-1,0)
            self.assertEqual(caught.exception.cell,expected)

    def test_readouts(self):
        self.assertEqual(tower_digits.direct(12,0), 16)
        self.assertEqual(tower_digits.direct(12,1), pow(2,65536,10**12))
        for d in (1,2,7,30,80,120):
            self.assertTrue(tower_digits.check(d).endswith('09364328469364736'[-d:]))
        with self.assertRaises(ValueError):
            tower_digits.stable(0)
        with self.assertRaises(ValueError):
            tower_digits.Counts(5).iterate(lambda x: (x+1)%3, 0, 1000)

    def test_lookup(self):
        for r in self.rows:
            rank,status,proof,n = census.lookup(r['program'])
            self.assertEqual((rank,status,proof,int(n)),
                             (int(r['rank']),'no',r['rule'],int(r['input'])))
        self.assertEqual(census.lookup('00010101011000000001010110111011010101010')[1],'yes')
        for n in (0,1):
            self.assertEqual(output(blc.parse(census.OPERAND),n), n)

    def test_frontier(self):
        with (ROOT/'demand-race.csv').open() as f:
            rows = csv.reader(f)
            self.assertEqual(next(rows),census.FIELDS)
            for size, counts in [(42,(48788821,403785622,25)),
                                 (43,(89014048,751900186,485)),
                                 (44,(165096759,1408233824,1169))]:
                totals, answers = census.audit(size)
                self.assertEqual(totals,dict(zip(('yes','no','open'),counts)))
                for a in answers:
                    self.assertEqual(next(rows),list(map(str,a)))
                if size == 42:
                    remaining = list(census.pending(answers))
                    self.assertEqual([int(r[4]) for r in remaining],[56,140,177,321,323,345,349,352])
                    with (ROOT/'demand-pending.csv').open() as g:
                        self.assertEqual(list(csv.reader(g)),[census.previous.FIELDS,*remaining])
            self.assertIsNone(next(rows,None))


if __name__ == '__main__':
    unittest.main()
