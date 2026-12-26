"""Compare every cell of the compact checker with the set-valued interpreter."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from feedback42 import transitions
import feedback_family


class Sources(unittest.TestCase):
    def test_exact_sources(self):
        self.assertEqual(set(feedback_family.audit()),
                         {(42,38), (43,392), (43,762), (43,789), (43,912)})


@unittest.skipUnless(shutil.which('g++'), 'C++17 compiler required')
class CompactTable(unittest.TestCase):
    def test_cells(self):
        limit = 180   # Includes the first compressed rows.
        with tempfile.TemporaryDirectory() as work:
            exe = Path(work) / 'feedback'
            src = Path(__file__).with_name('feedback_table.cpp')
            subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O2',src,'-o',exe],check=True)
            result = subprocess.run([exe,str(limit),'--dump'],capture_output=True,text=True,check=True)
            self.assertEqual(result.stderr.count('unresolved 0 '),2)
            self.assertEqual(result.stderr.count('image checks 7980\n'),2)
            cells = iter(result.stdout.splitlines())
            for bit in (0,1):
                act = transitions(bit)
                try:
                    for m in range(1,limit+1):
                        for i in range(1,m+1):
                            for j in range(0 if i==m else m,m+1):
                                for p in (False,True):
                                    for q in (False,True):
                                        row = tuple(map(int,next(cells).split()))
                                        self.assertEqual(row[:5],(bit,i,p,j,q))
                                        self.assertEqual((row[5],),act(i,p,j,q),row)
                    # These powers oscillate on actual lower arguments.
                    self.assertEqual(act(24,True,1,True), (3 if bit else 1,))
                    self.assertEqual(act(24,False,1,True),(3,))
                    self.assertEqual(act(24,False,3,True),(1,))
                    self.assertEqual(act(24,False,25,False),(19,))
                    self.assertEqual(act(24,False,19,True),(19,))
                finally:
                    act.cache_clear()
            self.assertIsNone(next(cells,None))
