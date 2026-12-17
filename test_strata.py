import csv
from collections import Counter
from pathlib import Path
import unittest
import atlas
import blc
import scale
import strata as s


class GrowthTests(unittest.TestCase):
    folder = Path("results/growth")

    def test_index(self):
        with open('results/atlas.csv') as src:
            total = {r['program'] for r in csv.DictReader(src) if r['status']=='total'}
        with (self.folder/'unplaced.csv').open() as src:
            unresolved = {r['program'] for r in csv.DictReader(src)}
        self.assertEqual(min(map(len,unresolved)),23)
        with (self.folder/'laws.csv').open() as src:
            laws = {r['law']:r for r in csv.DictReader(src)}
        with (self.folder/'members.csv').open() as src:
            counts = Counter()
            for row in csv.DictReader(src):
                b, i = row['program'], row['law']
                total.remove(b)
                counts[i] += 1
                self.assertEqual(row['block'],laws[i]['block'])
                self.assertEqual(row['layer'],laws[i]['layer'])
        self.assertEqual(total,unresolved)
        self.assertEqual(counts,{i:int(v['members']) for i,v in laws.items()})

    def test_representatives(self):
        with (self.folder/'laws.csv').open() as src:
            rows = list(csv.DictReader(src))
        ps = [s.profile(blc.parse(r['shortest'])) for r in rows]
        forms, vec, blocks = s.order(ps)
        heights = s.layers(vec)
        for r,p in zip(rows,ps):
            self.assertEqual(r['formulas'],' ; '.join(map(s.render,p)))
            self.assertEqual(r['branch_ranks'],' '.join(str(k+1) for k in vec[p][:len(p)]))
            self.assertEqual((int(r['layer']),int(r['block'])),(heights[p],blocks[p]))
        self.assertEqual((len(forms),len(ps),max(blocks.values())),(2155,2247,286))

    def test_profiles(self):
        for bits in ['0001100001100111010','00011000011100110110',
                     '0001011000011000011000111010','0001100001110011000110',
                     '00010110000110100000011110110','0001100000011100110110']:
            f = blc.parse(bits)
            p = s.profile(f)
            for n in range(8,14):
                score = atlas.point(f,n,30000)
                self.assertEqual(score,s.evaluate(p[n%len(p)],n))

    def test_relations(self):
        with (self.folder/'laws.csv').open() as src:
            rows = list(csv.DictReader(src))
        vectors = []
        for row in rows:
            v = list(map(int,row['branch_ranks'].split()))
            vectors.append(v*(12//len(v)))
        counts = Counter()
        for i,a in enumerate(vectors):
            for b in vectors[:i]:
                d = {(x>y)-(x<y) for x,y in zip(a,b)}
                counts['strict' if len(d)==1 else 'cross' if {-1,1}<=d else 'tie'] += 1
        self.assertEqual(counts,dict(strict=2502164,cross=20676,tie=541))

    def test_stress(self):
        self.assertGreater(scale.compare(s.P,s.power(s.const(17),s.X)),0)
        self.assertLess(scale.compare(s.mul(s.Q,s.P),s.power(s.X,s.P)),0)
        self.assertEqual(s.compare(s.law(s.mul(s.X,s.Z),s.Z),s.law(s.X)),0)
        self.assertGreater(s.compare(s.law((),s.ONE,s.ONE),s.law(s.times(s.P,2))),0)
