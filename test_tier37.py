from collections import Counter,defaultdict
import hashlib
import unittest
from multiprocessing import Pool

import blc
import numerals
import growth37
import proof37
import tier35
import tier37
from arithmetic import M,P,I,diagonal,it
from records import read
from tier37 import OUT


class Tier37(unittest.TestCase):
    def test_replay(self):
        cases=list(read(OUT/'resolutions.csv'))
        self.assertEqual(len(cases),1137)
        groups=defaultdict(list)
        with Pool(8) as pool:
            for (j,b,t,r,k,x),res in zip(cases,pool.imap(tier37.second,[a[1] for a in cases]),strict=True):
                if j:
                    self.assertEqual(res[0],'open')
                    groups[tier35.simplify(blc.parse(b))].append(b)
                else:
                    self.assertEqual((res[0],res[1],str(res[2]),res[3]),(t,r,k,x))
        self.assertEqual(len(groups),199)
        expected={b:(c,t,r,int(k),x) for c,b,t,r,k,x in cases if c}
        for i,(g,bs) in enumerate(groups.items(),1):
            for b in bs:
                self.assertEqual(('C'+str(i),*tier37.certificate(i,g,bs)),expected[b])

    def test_rules(self):
        for q in [M,P,(M,P),((P,P),P)]:
            f=(((it(diagonal((q,1)),M),M),M),)
            self.assertEqual(bool(proof37.diagonal_failure(f)),q!=M)
        self.assertIsNone(proof37.squared_failure(I))
        self.assertFalse(proof37.pair_map(( (it(diagonal((0,0)),M),M), )))
        self.assertFalse(proof37.compose_word((diagonal((2,(1,0))),)))
        self.assertIsNone(growth37.feedback((I,I)))
        def seed(q):
            return ((0,(0,0)),),diagonal((((0,1),q),0))
        self.assertEqual(growth37.compare_feedback(seed((M,P)),seed(P)),1)
        self.assertEqual(growth37.compare_feedback(seed(P),seed(P)),0)
        self.assertIsNone(growth37.compare_feedback(seed((P,M)),seed(P)))
        for c,b,t,r,k,x in read(OUT/'resolutions.csv'):
            if c=='C184':
                self.assertTrue(all(numerals.concrete(blc.parse(b),j) is True for j in range(4)))
            if r=='carrier' and t=='yes':
                self.assertTrue(all(numerals.concrete(blc.parse(b),j) is True for j in range(2)))

    def test_ledgers(self):
        for name,digest in [
                ('strict.csv.gz','c92a12cb4831571a0a236b8452e317bddc641403bef07e7ee54f9c27e22d9b79'),
                ('growth.csv.gz','2c844a8cd945856de3598e7d4fe9706a680d1cd331aed7888728c1c4976bf28e'),
                ('bounds.csv','a03ac6fd09d1703d6446e8a61ced991c6d3c713e03c7da7bcc698069dfa8ba7c')]:
            self.assertEqual(hashlib.sha256((OUT/name).read_bytes()).hexdigest(),digest)
        counts=Counter()
        leaders={}
        for c,b,g,r,x in read(OUT/'bounds.csv'):
            if r in ('limited','feedback','large-clock'):
                self.assertEqual(growth37.audit(b,'carrier',''),(r,g,x))
            if r=='feedback':
                leaders[x]=b
            counts[r]+=1
        self.assertEqual(counts['limited'],450)
        self.assertEqual(set(leaders),{'U,n','V,(n^n)','W,n'})
        self.assertEqual(leaders['V,(n^n)'],'0100011001101000000101011011001101010')
        top=[blc.parse(leaders[x]) for x in ('V,(n^n)','U,n','W,n')]
        for i,f in enumerate(top):
            for j,g in enumerate(top):
                self.assertEqual(growth37.compare_feedback(f,g),(j>i)-(i>j))
        frontier={b for b,*_ in read(OUT/'frontier.csv')}
        self.assertEqual(len(frontier),3394)
        self.assertEqual({b for b,j in read(OUT/'growth.csv.gz') if not j},frontier)
        self.assertEqual(blc.count('bits',37),20414058)
