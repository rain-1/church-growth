import unittest
import blc
import lift36
import lists37
import records37 as r
import tier35
import transport37
from place37 import FR,read


class Transport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f={case:tier35.simplify(blc.parse(b)) for b,_,case,_ in FR.values() if case}

    def test_self_pair(self):
        import selfpair37
        for case,*eqs in read(r.OUT/"pairs.csv"):
            self.assertEqual(selfpair37.compile_pair(self.f[case]),tuple(eqs))
        self.assertEqual(selfpair37.compile_pair(self.f["C133"])[0],"(q(x)^x)")

    def test_rank(self):
        import rank37
        for e,case in enumerate(("C140","C141")):
            law=rank37.infer(self.f[case])
            self.assertEqual(law,rank37.Degree(e,1,1))
            for n in (4,10,64):
                self.assertEqual(rank37.check_triangle(n-1,e),law.level(n))
        self.assertIsNone(rank37.infer(self.f["C139"]))

    def test_powers(self):
        import powers37
        for case,v in read(r.OUT/"powers.csv"):
            self.assertEqual(powers37.compile_power(self.f[case]),v)
        self.assertEqual(list(read(r.OUT/"frontier.csv")),[])

    def test_maps(self):
        found=set()
        for case,step,end,index in read(r.OUT/'maps.csv'):
            f=self.f[case]
            self.assertEqual(transport37.compile_map(f),(step,end))
            self.assertEqual(lift36.extract(f,sandwich=True) or '',index)
            if index:found.add(case)
        self.assertEqual(len(found),24)
        self.assertIn('G314',found)
        self.assertNotIn('G315',found)
        self.assertNotIn('G344',found)

    def test_clock(self):
        for case,*row in read(r.OUT/'lists.csv'):
            self.assertEqual(lists37.derive(self.f[case]),lists37.Law(*row))
        self.assertEqual(lists37.derive(self.f['G597']).clock,'((n^n)^n)')
        self.assertEqual(lists37.derive(self.f['C142']).clock,'n-1')
        self.assertIsNone(lists37.derive(self.f['G314']))

    def test_records(self):
        pos={case:int(j) for _,_,_,case,j,*_ in read(r.OUT/'resolutions.csv')}
        for chain in [('G440','G470','G626','G443','G657'),
                      ('G526','G554','G530'),('G386','G472'),('G656','G375','G652')]:
            ids=list(map(pos.get,chain))
            self.assertEqual(ids,sorted(set(ids)))
        self.assertEqual(pos['C180'],pos['G450'])
        self.assertEqual(pos['G403'],pos['G404'])
        for j,_,_,case,_,_,keys,_ in read(r.OUT/"resolutions.csv"):
            if case=="G488":self.assertEqual(int(keys)//10**10,2134)
            if case=="G480":self.assertEqual(int(keys)//10000,1607000011)
        v={int(j):tokens for j,*_,tokens,a,b,c,d in read(r.OUT/'laws.csv')}
        for case in ('C98','G362','G448','G630','G450'):
            x,y=v[pos[case]].split()
            self.assertEqual(y,x+'@-1')
