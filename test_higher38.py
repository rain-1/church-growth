"""Regression checks for report 225, including the 37-bit audit."""
import csv
from collections import Counter
import unittest

import blc
import dag38
import higher38 as high
import higher38cycle as counter
import higher38maps as maps
import higher38pair as pair
from scale import Unknown


def table(name):
    with (high.OUT / name).open() as f:
        return list(csv.DictReader(f))


def core(program):
    return high.eta(high.tier35.simplify(blc.parse(program)))


class Higher(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(high.rows())
        cls.b = {r['case']:r['program'] for r in cls.rows}

    def test_tables(self):
        equations = table('higher-maps.csv')
        atlas = table('higher.csv')
        self.assertEqual(len(atlas), 1270)
        self.assertEqual(len(equations), 60)
        self.assertEqual([r['program'] for r in atlas], [r['program'] for r in self.rows])
        self.assertEqual(Counter(r['class'] for r in equations), {
            'primitive recursive':34, 'dominates all primitive recursive functions':26})
        seen = {}
        for r in equations:
            eq = maps.compile_map(core(r['program']))
            self.assertEqual(eq,tuple(r.values())[2:])
            seen[r['program']] = eq[-1]
        constant = set()
        for row,entry in zip(self.rows,atlas):
            b = row['program']
            expr,rule,prefix = high.derive(row)
            self.assertEqual(entry['rule'],seen.get(b,rule))
            self.assertEqual(entry['prefix'],' '.join(map(str,prefix)))
            self.assertEqual(entry['peak_or_indices'],' ; '.join(expr))
            keys = [str(high.KEYS.get(k,k)) for k in expr]
            self.assertEqual(entry['keys_or_indices'],' ; '.join(keys))
            if prefix and max(prefix)>int(high.raw(row)[0][0]):
                constant.add(row['case'])
        self.assertEqual(constant,{'G92','G94','G95','G326','G684'})

    def test_phases(self):
        self.assertEqual(counter.branches(core(self.b['G496'])), ('n',)*5+('(n^n)',))
        self.assertEqual(counter.branches(core(self.b['G904']),frames=True),
                         ('n','iter(n, n, x0 -> (x0^x0))'))
        for p in (1,2,3):
            for r in range(12):
                n = r+12
                self.assertEqual(counter.residue(('^','n','n'),r,p),pow(n,n,p))
        with self.assertRaises(Unknown):
            counter.residue(('v',0,None),0,2)

    def test_self_pairs(self):
        t = core(self.b['C283'])
        self.assertEqual(pair.extract(t),
            '(n^(n^iter((n-2), (n^n), x0 -> iter(x0, n, x1 -> (n^(x1^x0))))))')
        # A previous map acting on the arbitrary argument is not a self-call.
        self.assertIsNone(pair.extract(core(self.b['G629'])))

    def test_word_counts(self):
        for j,k in [('C196',32),('C197',256),('C27',6),('C28',6),('G750',256)]:
            self.assertEqual(high.records.index(blc.parse(self.b[j]),2,50000), k)
        for j in ('G30','G398'):
            self.assertEqual(high.prefix(self.b[j]), (0,)*8)
        # Exact outputs that fit under a small cap. Bigger ones remain unknown.
        for r in self.rows:
            if r['proof'] not in ('wrappers','peel','reversal'):
                continue
            expr = high.indices83(r['case'])
            if expr not in [('0',),('1',),('n',),('(n^n)',)]:
                continue
            for n in (2,3,4):
                k = {'0':0,'1':1,'n':n,'(n^n)':n**n}[expr[0]]
                actual=dag38.classify(blc.parse(r['program']),n,cap=300,read_index=True)
                if actual!='?':
                    self.assertEqual(k,actual,(r['case'],n))

    def test_repeated_levels(self):
        def eq(j):
            return maps.compile_map(core(self.b[j]))
        self.assertEqual(eq('G629')[:5],('(x^n)','(n^n)','h^[x](x)','n','h(n)'))
        self.assertEqual(eq('G629')[-1],'dominates all primitive recursive functions')
        self.assertEqual(eq('G630')[-1],'primitive recursive')
        self.assertEqual(eq('G1023')[:5],
            ('(x^((x^n)^((n^x)^x)))','(n*n)','(x^h^[(x*x)](h(x)))','1','h(n)'))
        self.assertEqual(eq('G1034')[:5],
            ('(x^n)','(n*n)','(x^h(h^[(x*x)](x)))','1','(n^h(h^[(n*n)](n)))'))
        self.assertFalse(maps.fixed(('h',('h',1,'x'),'n')))
        self.assertLess(maps.growth(('h','n','x')),4)
        self.assertIsNone(maps.compile_map(core(self.b['C283'])))

    def test_previous_correction(self):
        old = '0001010101100001110011000110100011010'
        companion = '000101010110000111001100011010001010'
        terms = [counter.branches(core(b)) for b in (old,companion)]
        self.assertEqual(terms[0],terms[1])
        self.assertEqual(tuple(high.KEYS[k] for k in terms[0]),
                         (90000000000, 1370000000000))
        g562 = counter.branches(core('0001010110000110000110011101110001010'))
        self.assertEqual(len(g562),2)
        self.assertIn('x1 -> (n^(x0*x1))',g562[0])
        self.assertNotIn(4420000000001,high.KEYS.values())
        self.assertNotIn(4420000000002,high.KEYS.values())


if __name__ == '__main__':
    unittest.main()
