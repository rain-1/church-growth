import csv
from collections import Counter
from pathlib import Path
import unittest

import blc, ranges
import contracts667
from atlas import numeral
from bands685 import PROGRAMS
import mixed684
import normal_size
import reverse686 as mx
from symbolic import replace
from scan683 import OUT
import pass687, transfer687


class Reverse(unittest.TestCase):
    def test_beta(self):
        self.assertEqual(mx.replay(),752)

    def test_induction(self):
        self.assertEqual(mx.check_columns(), [
            ('R','R','R','R'), ('W','R','R','R')])

    def test_recognizer(self):
        self.assertTrue(mx.recognize(mx.TERM))
        for t in PROGRAMS.values():
            self.assertIsNone(mx.recognize(t))
        self.assertEqual(mx.recognize((((0,((0,0),mx.STEP)),(0,0)),)),
                         ((0,(0,0)),(0,0)))
        self.assertIsNone(mx.recognize((((0,mx.STEP),(0,)),)))
        self.assertIsNone(mx.recognize((((0,),mx.STEP),)))

    def test_residuals(self):
        for n in range(2,7):
            step = replace(mx.STEP,numeral(n))
            for s in range(n,10):
                value = numeral(s)
                for phase in range(3):
                    bits = mixed684.residual_bits(n,s,phase)
                    self.assertEqual(normal_size.trees(value).bits,bits)
                    self.assertEqual(normal_size.stack(value).bits,bits)
                    value = step,value

    def test_height_margins(self):
        for x in range(16,256):
            self.assertGreaterEqual(16*2**(x-4),x+2)
            self.assertGreaterEqual(16*2**(x-1),2*x+3)
            self.assertLess(2*(x//3)+1,x)


class Results(unittest.TestCase):
    def test_blocks(self):
        t = blc.parse(ranges.program(35,5027312))
        self.assertFalse(contracts667.prove(t))
        self.assertTrue(contracts667.prove(t,block=2))
        for warm,block in ((0,0),(-1,1),(6,2)):
            with self.assertRaises(ValueError):
                contracts667.prove(t,block=block,warm=warm)
        omega = ((0,0),)
        for warm,block in ((0,2),(1,1),(2,2),(1,3),(3,1)):
            self.assertFalse(contracts667.prove(((omega,omega),),warm=warm,block=block))

    def test_tables(self):
        directory = Path("results/size687")
        totals = Counter()
        arrows = 0
        for n,remaining in enumerate((171,404,765,1913,4072,8815),35):
            with (OUT/f'open{n}.csv').open() as f:
                src = list(csv.DictReader(f))
            with (directory/f'ledger{n}.csv').open() as f:
                rows = list(csv.DictReader(f))
            self.assertEqual(len(src),len(rows))
            self.assertEqual(len(set(row["program"] for row in rows)),len(rows))
            counts = Counter()
            for old,row in zip(src,rows,strict=True):
                b = row["program"]
                self.assertEqual((row["rank"],b),(old["rank"],old["program"]))
                self.assertEqual(ranges.program(n,int(row["rank"])),b)
                counts[row["result"]] += 1
                arrows += row["method"].startswith("arrow-")
                if row["result"] == "open":
                    self.assertEqual(row["method"],"unknown")
                    continue
                if n >= 38:
                    self.assertEqual(transfer687.decide(old),tuple(row.values()))
                elif row["method"].startswith("arrow-"):
                    u = pass687.filter678.simplify(blc.parse(b))
                    self.assertEqual(blc.encode(u),row["representative"])
                    depth,warm,block = map(int,row["method"].split("-")[1:])
                    self.assertTrue(contracts667.prove(u,depth,10000 if depth==2 else 125000,
                                                       warm=warm,block=block))
                    self.assertEqual(row["result"],"primitive")
                else:
                    self.assertEqual(pass687.classify(old),tuple(row.values()))
            self.assertEqual(counts["open"],remaining)
            totals.update(counts)
        self.assertEqual(totals,dict(primitive=182,excluded=45,higher=1,open=16140))
        self.assertEqual(arrows,155)


if __name__=="__main__":
    unittest.main()
