"""Independent rank, reduct and routing checks for reports 489, 493 and 494."""
import csv
import os
import random
import subprocess
import unittest

import blc
import ranges
import wild_audit
import wild_swap
from ait_replay import output
from screen37 import simplify
from wild_scan import BINARY, compile_cpp


def interval(n,a,b):
    p = subprocess.run([BINARY,str(n),str(a),str(b)],capture_output=True,check=True,
                       text=True,env={**os.environ,"WILD_ALL":"1"})
    rows = list(csv.reader(p.stdout.splitlines()))
    hist = list(map(int,p.stderr.strip().split(",")))
    assert hist == [n,a,b]+[sum(int(r[1])==k for r in rows) for k in range(4)]
    assert len(rows)==b-a
    return rows


class Wild(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compile_cpp()

    def test_intervals(self):
        rng=random.Random(489)
        for n in range(38,47):
            total=ranges.size(n)
            for a in [0,total-16]+[rng.randrange(total-16) for _ in range(18)]:
                for k,(_,_,src,rep) in enumerate(interval(n,a,a+16),a):
                    self.assertEqual(src,ranges.program(n,k))
                    if rep!=src:
                        self.assertEqual(blc.parse(rep),simplify(blc.parse(src)))

    def test_misses(self):
        # A miss forbids all numerical answers on the tail, even zero.
        finished=0
        for n in range(4,21):
            for _,label,b,_ in interval(n,0,ranges.size(n)):
                if label!="3":
                    continue
                try:
                    k=output(blc.parse(b),6,limit=1200)
                except (TimeoutError,RecursionError):
                    continue
                except ValueError:
                    finished+=1
                else:
                    self.assertNotIsInstance(k,int,b)
                    finished+=1
        self.assertGreater(finished,100)

    def test_controls(self):
        for n,k in [(37,17419800),(37,17240150),(38,32144183),(39,59346955),
                    (39,60037474),(40,101513046),(41,212276627),(41,207468131),
                    (44,1381181561),(45,2578455278),(45,2578589256),
                    (46,4832796108),(46,4832801613)]:
            rank,label,src,_=interval(n,k,k+1)[0]
            self.assertEqual((int(rank),label,src),(k,"0",ranges.program(n,k)))

    def test_swap(self):
        facts=list(wild_swap.facts())
        wild_swap.check()
        rows={int(r["rank"]):r["program"] for r in wild_audit.rows(45)}
        for k,b,rule in facts:
            self.assertEqual(rows[k], b)
            self.assertEqual(wild_audit.route(blc.parse(b)),rule)
        self.assertTrue(wild_audit.paired(*(blc.parse(b) for k,b,rule in facts)))
        self.assertEqual(wild_swap.tower_height(10,10),1111111113)
        self.assertFalse(wild_audit.paired(0,0))
        self.assertFalse(wild_audit.paired((0,0),(0,1)))

    def test_feedback(self):
        rows={int(r["rank"]):r["program"] for r in wild_audit.rows(46)}
        for k,step in [(4832796108,wild_swap.READOUT),(4832801613,wild_swap.FEEDBACK)]:
            f=blc.parse(rows[k])
            self.assertEqual(f,wild_swap.build(step))
            self.assertEqual(wild_audit.route(f),wild_swap.METHODS[step])
        for n in range(6,18):
            for t in range(n,30):
                # The simulation in 494 on the least permitted embedding
                # E(t) = t^2, at the largest cost k = t.
                self.assertGreater(n**(t*t),t*t*n**t)

    def test_known_diagonal(self):
        rows={int(r["rank"]):r["program"] for r in wild_audit.rows(45)}
        for k in [2573209081,2578455278,2578589256]:
            self.assertEqual(wild_audit.route(blc.parse(rows[k])),"one-H-above")
        self.assertEqual(wild_audit.route(blc.parse(rows[2271951498])),"one-H-below")


if __name__=="__main__":
    unittest.main()
