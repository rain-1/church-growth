from collections import Counter, defaultdict
from multiprocessing import Pool
import unittest
from unittest.mock import patch

import blc
import dag38
import families38
import higher
import levels38
import proof38
import replay38
import tier35
import tier38
from arithmetic import I,M,K,D,it
from records import read
from tier38 import OUT


class Tier38(unittest.TestCase):
    def test_square_column(self):
        body=higher.TRAIL[0][0]
        for odd in (0,1):
            rel=levels38.table(body,odd,7,4)
            for i in range(1,11):
                out={z for y in rel[-i,0] for z in rel[y,0]}
                self.assertEqual(out,{int(i==5 or (i==9 and not odd))})
        for power in range(1,3):
            op=higher.TRAIL
            for _ in range(power-1):op=M,op
            f=(((it(op,M),M),M),)
            self.assertEqual(bool(levels38.levels(f)),power==2)
        self.assertFalse(levels38.descends((0,0)))
        self.assertFalse(levels38.descends(((0,1),0)))
        self.assertFalse(levels38.descends((0,(0,0))))
        self.assertTrue(levels38.descends(((1,0),1)))

    def test_forcing(self):
        tail=(1,)
        for r in range(10):
            f=(D,((0,(tail,)),))
            self.assertEqual(families38.forced(f),0 if r>=2 else None)
            tail=1,tail

    def test_beta(self):
        for n in range(2,8):
            self.assertEqual(dag38.classify(I,n),'+')
            self.assertEqual(dag38.classify((I,),n),'-')
            self.assertEqual(dag38.classify((K,),n),'-')
            self.assertEqual(dag38.classify((((1,0),),),n),'+')

    def test_cases(self):
        rows=list(read(OUT/'resolutions.csv'))
        self.assertEqual(len(rows),2101)
        groups=defaultdict(list)
        with Pool(8) as pool:
            for (c,b,t,r,k,x),result in zip(rows,pool.imap(tier38.second,[row[1] for row in rows]),strict=True):
                if c:
                    self.assertEqual(result[0],'open',b)
                    groups[int(c[1:])].append(b)
                else:
                    self.assertEqual(tuple(map(str,result)),(t,r,k,x),b)
            self.assertEqual(len(groups),384)
            ordered={}
            for j in range(1,385):
                gs={tier35.simplify(blc.parse(b)) for b in groups[j]}
                self.assertEqual(len(gs),1)
                ordered[gs.pop()]=groups[j]
            import tempfile,csv
            with tempfile.TemporaryDirectory() as path:
                from pathlib import Path
                work=Path(path)
                (work/'second38').touch()
                with (work/'third38').open('w') as dest:
                    csv.writer(dest).writerows(pool.imap(proof38.trial,enumerate(ordered,1)))
                with patch.object(tier38,'groups',return_value=ordered),patch.object(
                        tier38,'open',side_effect=lambda f:open(work/Path(f).name)):
                    result=tier38.decisions()
                self.assertEqual({b:tuple(map(str,v)) for b,v in result.items()},
                                 {b:(t,r,k,c,x) for c,b,t,r,k,x in rows if c})
        for j,n,b,*_ in replay38.proofs():
            self.assertIn(b[2:40],groups[j])

    def test_bounds(self):
        counts=Counter(r for _,_,_,r,_ in read(OUT/'bounds.csv'))
        self.assertEqual((counts.total(),counts['limited'],counts['tower-pair']),(2271,723,4))
        self.assertEqual(Counter(k for _,k,*_ in read(OUT/'frontier.csv')),
                         {'expr':4030,'missing':1270,'profile':549})
        for b,a,j in read(OUT/'equal.csv'):
            self.assertEqual(tier35.simplify(blc.parse(b)),tier35.simplify(blc.parse(a)))
