"""Independent finite controls for the infinite-tail bounds in 495."""
import csv
import io
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

import blc
import ranges
from ait_replay import output
from screen37 import simplify
from fold499 import verify, discover, ONE


def rows(terms,raw):
    lines = ["rank,program,reduct"]
    for i,t in enumerate(terms):
        lines.append(f"{i},{blc.encode(t)},{blc.encode(t if raw else simplify(t))}")
    return "\n".join(lines)+"\n"


class Graph(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.binary = Path(temp.name)/"path"
        subprocess.run(["g++","-O3","-std=c++17","path495.cpp","-o",cls.binary],check=True)

    def evaluate(self,terms,i=0,j=2,raw=False):
        run=subprocess.run([self.binary,str(i),str(j)], input=rows(terms,raw),
                           capture_output=True,check=True,text=True)
        results=list(csv.reader(io.StringIO(run.stdout)))
        self.assertEqual(len(results),len(terms))
        for k,r in enumerate(results):
            rank,policy,flip,cap,states=map(int,r)
            self.assertEqual(rank,k)
            if policy==-1:
                self.assertEqual((flip,cap,states),(0,-2,0))
            else:
                self.assertTrue(i<=policy<j and cap>=-1 and states>0)
            yield cap

    def test_controls(self):
        terms=[blc.parse(ranges.program(38,r)) for r in (6794292,30029720,29354020)]
        self.assertEqual(list(self.evaluate(terms)),[1,1,-2])
        for n in range(1,10):
            self.assertEqual(output(terms[0],n),1)
            self.assertEqual(output(terms[1],n),1-n%2)
        for t in ((0,),blc.parse(ranges.program(41,212276627)),
                  blc.parse(ranges.program(46,4832801613))):
            self.assertEqual(list(self.evaluate([t],0,6)),[-2])

    def test_overflow(self):
        # The last argument of f might lie in a discarded suffix. A
        # certificate cannot reject the term by treating that suffix as empty.
        from blocks_bound import named
        t=named(r"\m\f\x.(\a\b\c\d.f) I I I I x")
        self.assertEqual(output(t,3),1)
        self.assertEqual(list(self.evaluate([t],0,1,raw=True)),[-2])
        self.assertEqual(list(self.evaluate([t],1,2,raw=True)),[1])

    def test_literal_controls(self):
        rand=random.Random(495)
        terms=[t for k in range(4,21) for t in blc.generate("bits",k)]
        for n in range(38,47):
            terms.extend(blc.parse(ranges.program(n,rand.randrange(ranges.size(n)))) for _ in range(100))
        trials=positive=0
        for i,cutoff in enumerate((1,3,3,2,2,6)):
            for t,cap in zip(terms,self.evaluate(terms,i,i+1),strict=True):
                if cap==-2:
                    continue
                try:
                    v=output(t,cutoff,limit=800)
                except (ValueError,RecursionError,TimeoutError):
                    continue
                if type(v) is int:
                    self.assertLessEqual(v,cap,blc.encode(t))
                    trials+=1
                    positive+=v>0
        self.assertGreater(trials,100)
        self.assertGreater(positive,10)


class Compiler(unittest.TestCase):
    def test_fold(self):
        verify()
        self.assertEqual(discover(),ONE)


if __name__=="__main__":
    unittest.main()
