"""Independent finite controls for the unbounded stack proof (report 505)."""
import csv
import io
from pathlib import Path
import subprocess
import tempfile
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from graph505 import load
from refine501 import successor
from shortlist35 import nf
from ranges import program
from test_path495 import rows

# First permitted input for each policy, p + q. Residue splits cover the whole tail.
CUT = (1,3,3,2,2,6,2,3,4,5,5,6,3,5,2,4,4,3,2,4,4,8,1,1,1,2,
       1,1,2,2,2,3,1,1,1,1,1,1)


def family(k):
    b = (((1, numeral(k)),),)
    return (((0, ((0, b),)), 0),)


class Blocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.binary = Path(temp.name)/"path"
        subprocess.run(["g++","-O3","-std=c++17","-DWIDE505","path495.cpp","-o",cls.binary],check=True)

    def evaluate(self, terms, i):
        run = subprocess.run([self.binary,str(i),str(i+1)], input=rows(terms, True),
                             capture_output=True, check=True, text=True)
        return [int(r[3]) for r in csv.reader(io.StringIO(run.stdout))]

    def test_return_and_cycle(self):
        # Exposing the operand of the letter f requires restoring a stack block.
        first = named(r"\m\f\x.(\a\b\c\d.f) I I I I x")
        miss = named(r"\m\f\x.(\a\b\c\d.f) I I I I x x")
        for i in range(6,len(CUT)):
            self.assertEqual(self.evaluate([first,miss,(0,)],i), [1,-1,-2], i)

    def test_shift(self):
        for after in (True,False):
            t = successor((0,), after)
            for n in range(10):
                self.assertEqual(nf((t,numeral(n))),numeral(n+1))

    def test_period_four(self):
        self.assertEqual(blc.encode(family(2)),program(41,205438544))
        self.assertEqual(self.evaluate([family(2)],7),[4])
        for k in (1,2,3,4):
            t = family(k)
            self.assertEqual(output(t,0),0)
            for n in range(1,17):
                if n % 4:
                    with self.assertRaises(ValueError):
                        output(t,n)
                else:
                    self.assertEqual(output(t,n),k**k)

    def test_saved_caps(self):
        hits = 0
        for n in range(38,42):
            for rank, (i, flip, cap, work) in (load(n) | load(n, True)).items():
                if cap < 0 and rank % 43:
                    continue
                t = blc.parse(program(n, rank))
                for x in range(CUT[i], CUT[i]+6):
                    try:
                        ans = output(t, x, limit=2000)
                    except (ValueError, RecursionError, TimeoutError):
                        continue
                    if type(ans) is int:
                        self.assertLessEqual(ans, cap, (n,rank,i,x))
                        hits += ans > 0
        self.assertGreater(hits,10)


if __name__ == "__main__":
    unittest.main()
