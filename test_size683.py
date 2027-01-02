import csv
import gzip
import unittest
from collections import Counter

import blc
import normal_size
import ranges
from atlas import numeral
from bands685 import PROGRAMS, band, duplicate_bits
from constructions37 import product
import mixed684
from scan683 import jobs, OUT
from test_feedback_ladder import normal
from symbolic import replace
from pack683 import load, NOTES


class Mixed(unittest.TestCase):
    def test_symbolic(self):
        self.assertEqual(mixed684.replay(),256)

    def test_sizes(self):
        # The frozen input and current seed need not agree.
        for n in range(2,7):
            for s in range(n,10):
                for key in ("XM","XX"):
                    step = replace(PROGRAMS[key][0][0][1],numeral(n))
                    term = numeral(s)
                    for phase in range(3):
                        size = (mixed684.residual_bits(n,s,phase) if key=="XM"
                                else duplicate_bits(s,phase))
                        self.assertEqual(normal_size.trees(term).bits,size)
                        self.assertEqual(normal_size.stack(term).bits,size)
                        term = step,term

    def test_sources(self):
        for t,(n,r) in zip(PROGRAMS.values(), [
            (34,2755771),(35,5036636),(36,8761854),(37,17253322),
            (38,32451316),(38,32201996),(39,59346955),(40,110713569)
        ],strict=True):
            self.assertEqual(ranges.program(n,r),blc.encode(t))
        other = blc.parse(ranges.program(40,110713911))
        self.assertIsNone(band(other,21))
        self.assertIsNone(band(PROGRAMS["XM"],2))

    def test_clocks(self):
        for n in range(17,70):
            c = band(PROGRAMS["clock"],n)
            q = band(PROGRAMS["square"],n)
            self.assertGreater(c.lo,q.hi)
            self.assertGreater(q.lo,n)
            self.assertEqual(c.hi,(n**n+1)//4 if n%2 else n**n//3)
            for x in range(n,n+100):
                self.assertGreaterEqual(n*2**(x-5),x)
                self.assertGreaterEqual(4*(x-1)-x,x)
                self.assertGreaterEqual(2**(x-2)*n,2*x+5)
            self.assertLess(2*(n//3)+1,n)

    def test_changed_seed_and_count(self):
        for key in ("XX","XM"):
            step = PROGRAMS[key][0][0][1]
            t = (product(0,(0,step),(0,0)),)
            n = 21
            b = band(t,n)
            r = n*n//3
            self.assertEqual((b.lo,b.hi), (r,r) if key=="XX" else (r-1,2*r+1))
            self.assertEqual(n+b.left,n**n+(key=="XX"))
            self.assertEqual(n+b.right,n**n+3*(key=="XX"))
            self.assertIsNone(band((product(0,step,(0,)),),n))

    def test_direct_clock(self):
        step = PROGRAMS["B"][0][0][1]
        for n in range(2,6):
            # Leave step and seed opaque while checking the nested clocks.
            for key, count in (("clock",n**n),("square",n*n)):
                if count>300:
                    continue
                op = PROGRAMS[key][0][0]
                self.assertEqual(op[1] if key=="clock" else op[1][1],step)
                t = (op[0],1) if key=="clock" else (op[0],(op[1][0],1))
                self.assertEqual(normal((replace(t,numeral(n)),1)), self.chain(count))

    @staticmethod
    def chain(count):
        result = 1
        for _ in range(count):
            result = 0,result
        return result

    def test_erase(self):
        for n in range(2,6):
            for s in range(2,7):
                step = replace(PROGRAMS["erase"][0][0][1],numeral(n))
                v,m = numeral(s),numeral(n)
                # Q b = b V M
                q = (product(0,v,m),)
                self.assertEqual(normal((step,v)), normal((q,)))
                self.assertEqual(normal((step,(step,v))),normal(q))
                # Compare the exposed redex without computing the exponent.
                self.assertEqual(replace(step[0],q)[0],q)
                tx = replace(step[0],q)[1]
                self.assertEqual(replace(replace(tx[0],v)[0],m),product(m,q,m))


class Ledger(unittest.TestCase):
    def test_early_generator(self):
        for n in range(14,24):
            b = list(jobs(n))
            self.assertEqual(len(set(b)),blc.count("bits",n-10,1))
            self.assertTrue(all(blc.encode(blc.parse(x))==x and len(x)==n for x in b))

    def test_totals(self):
        totals = Counter()
        for row in load("summary"):
            n = int(row["bits"])
            self.assertEqual(int(row["sources"]),blc.count("bits",n-10,1))
            counts = Counter()
            for item in load("methods"+str(n)):
                if item["result"] != "open":
                    counts[item["result"]] += int(item["count"])
            with gzip.open(OUT/f"audit{n}.csv.gz","rt") as f:
                rows = list(csv.DictReader(f))
            counts.update(x["result"] for x in rows)
            self.assertEqual(int(row["sources"]),sum(counts.values()))
            self.assertEqual(int(row["below_two"]),counts["omega-twice"]+counts["below-two"])
            for k in ("primitive","higher","excluded","open"):
                self.assertEqual(int(row[k]),counts[k])
            self.assertEqual([x["program"] for x in rows if x["result"]=="open"],
                             [x["program"] for x in load(f"open{n}")])
            totals.update(counts)
        self.assertEqual(sum(totals.values()),1810881)
        self.assertEqual(totals["open"],16368)
        for r in load("written"):
            self.assertEqual(NOTES[r["program"]],r["note"])


if __name__=="__main__":
    unittest.main()
