from collections import Counter
import unittest

import cert37
import finish34
import monomial38
import records38 as r
import restart
import scale
from place38 import FR, REF, S, attempt, read
from records38 import OLD, OUT, SRC, STEP


class ExtendedAtlas(unittest.TestCase):
    def test_partition(self):
        placed={int(i):b for i,b,*_ in read(OUT/'resolutions.csv')}
        pending={int(i):b for i,b,*_ in read(OUT/'frontier.csv')}
        self.assertEqual((len(placed),len(pending)),(5233,616))
        self.assertFalse(placed.keys() & pending.keys())
        self.assertEqual(placed|pending,{j:v[0] for j,v in FR.items()})
        labels=dict(read(OUT/'branches.csv'))
        for i,_,_,lo,why,hi,how,_ in read(OUT/'intervals.csv'):
            self.assertIn(int(i),pending)
            if lo:self.assertTrue(why and lo in labels)
            if hi:self.assertTrue(how and hi in labels)
            if lo and hi:self.assertLess(int(lo),int(hi))
        for x,rel,y,why,*_ in read(OUT/'certificates.csv'):
            self.assertTrue(why and x in labels and y in labels)
            self.assertEqual(int(x)<int(y),rel=='<')
            self.assertEqual(x==y,rel=='=')

    def test_streams(self):
        counts=Counter()
        for b,j in r.members():
            counts[j,len(b)==38]+=1
        self.assertEqual(counts.total(),9688712-616)
        for j,_,_,u,v,*_ in read(OUT/'laws.csv'):
            self.assertEqual((counts[int(j),False],counts[int(j),True]),(int(u),int(v)))

    def test_vectors(self):
        laws=list(read(OUT/'laws.csv'))
        self.assertEqual(len(laws),7362)
        keys=[r.vector(r.decode(a[7])) for a in laws]
        self.assertEqual(len(set(keys)),len(laws))
        wins,depth,masks=r.dominance(keys)
        self.assertEqual(masks,[(int(x),int(y),m) for x,y,m in read(OUT/'incomparable.csv')])
        self.assertEqual(sum(wins)+len(masks),len(keys)*(len(keys)-1)//2)
        for j,row in enumerate(laws):
            self.assertEqual(wins[j],int(row[8]))
            self.assertEqual(depth[j],int(row[2]))
            self.assertEqual(sum(map(int,row[8:])),len(laws)-1)
        # Compare with a direct O(k²) implementation on an uneven subsample.
        sample=list(dict.fromkeys(keys[::43]+keys[335:345]))
        sample.sort(key=lambda v:(sorted(v,reverse=True),v))
        w,h,_=r.dominance(sample)
        for i,v in enumerate(sample):
            pred=[j for j,u in enumerate(sample) if all(x<y for x,y in zip(u,v))]
            self.assertEqual(len(pred),w[i])
            self.assertEqual(h[i],1+max((h[j] for j in pred),default=0))

    def test_shifted_neighbors(self):
        labels={int(j):v for j,v in read(OUT/'branches.csv')}
        # The proof in note 226 covers these particular intervals.
        for lo,hi,count in [(8*S+2000001,9*S,1),(37*S,38*S,2),
                            (87*S+10**6,88*S,1),(182*S,182*S+1,4),
                            (218*S,218*S+1,1),(219*S,219*S+1,1),
                            (453*S+500000,454*S,2),(463*S+2000000,464*S,0)]:
            self.assertEqual(sum(lo*STEP<j<hi*STEP for j in labels),count)
        old={s[6]:r.vector(r.decode(s[7])) for s in read(OUT/'laws.csv') if s[6]!='new'}
        for i in ('261','262'):
            self.assertTrue(all(x<y for x,y in zip(old[i],old['270'])))
        self.assertEqual([x<y for x,y in zip(old['3342'],old['3343'])],[True,False]*6)
        for a,b in [('4244','729'),('729','4246')]:
            self.assertTrue(all(x<y for x,y in zip(old[a],old[b])))
        self.assertLess(r.position((89*S*STEP,1),2),((87*S+10**6)*STEP+1,0,0))

    def test_phases(self):
        # Independent diagnostic using the older phase checker, not a proof
        # of membership in its grammar. See note 68.
        phases=[cert37.phase(v[3:-5]) for j,v in read(OUT/'branches.csv')
                if 452*S*STEP<=int(j)<=2024*S*STEP and v.startswith('5*(') and v.endswith(') + 6')]
        checked=0
        for i,a in enumerate(phases):
            if a is None:continue
            for b in phases[i+1:i+5]:
                if b is None:continue
                if sign:=attempt(restart.phase_order,a,b):
                    checked+=1
                    self.assertEqual(sign[0],-1)
        self.assertGreater(checked,16000)

    def test_monomial(self):
        m=monomial38.eliminate
        parse=finish34.parse
        self.assertEqual(m(parse('iter(n,n,x0 -> (n*(x0*x0)))')),m(parse('n^((2*(2^n))-1)')))
        self.assertEqual(m(parse('iter(n,n,x0 -> ((x0*x0)*x0))')),m(parse('n^(3^n)')))
        self.assertIsNone(attempt(m,parse('iter(n,n,x0 -> (x0^x0))')))


if __name__=='__main__':
    unittest.main()
