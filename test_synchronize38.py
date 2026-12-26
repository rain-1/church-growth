import unittest

from synchronize38 import compare, form, tree


class Synchronize(unittest.TestCase):
    def assertOrder(self,a,b,d,method):
        self.assertEqual(compare(a,b),(d,method))
        self.assertEqual(compare(b,a),(-d,method))

    def test_equal(self):
        self.assertOrder('iter(n-1, n^iter(n,n,x0 -> n^(n^(n^x0))),x0 -> n^(n^(n^x0)))',
                         'iter(6*n-2,n,x0 -> n^x0)',0,'identical runs')
        self.assertOrder('iter(n,n,x0 -> x0^iter(x0,x0,x1 -> x0^x1))',
                         'iter(n,n,x0 -> iter(x0,x0^x0,x1 -> x0^x1))',0,'identical runs')
        with self.assertRaises(ValueError):
            form(tree('iter(n,n,x0 -> iter(x0,x0,x0 -> x0^x0))'))
        self.assertNotEqual(form(tree('iter(n,n,x0 -> n^(n^(x0^n)))')),
                            form(tree('iter(n*2,n,x0 -> n^(x0^n))')))

    def test_block(self):
        a='iter(n,n,x0 -> iter(n,x0,x1 -> x0^(x1^x1)))'
        self.assertOrder(a,'iter(n*n,n,x0 -> n^(x0^x0))',1,'frozen above fixed')
        self.assertOrder(a,'iter(n*n,n,x0 -> x0^(x0^x0))',-1,'frozen below moving')
        self.assertIsNone(compare(a,'iter(n*n-1,n,x0 -> x0^(x0^x0))'))
        self.assertIsNone(compare(a.replace('iter(n,n','iter(1,n'),
                                  'iter(n,n,x0 -> n^(x0^x0))'))

    def test_scaled(self):
        self.assertOrder('iter((n^n)-1,n,x0 -> n^(x0^n))^(n^n)',
                         'iter(n^n,n,x0 -> n*(n^x0))',1,'scaled conjugate')

    def test_last_step(self):
        self.assertOrder('iter(n,n,x0 -> x0^iter(n*n,x0,x1 -> x1^x1))',
                         'iter(n,n,x0 -> iter(n*n,x0^x0,x1 -> x1^x1))',-1,'last self-power')
        self.assertOrder('iter(n,n,x0 -> iter(x0,x0,x1 -> n^x1))^(n^n)',
                         'iter(n,n,x0 -> x0^iter(x0-1,x0,x1 -> n^x1))',-1,'growing exit base')


if __name__=='__main__':
    unittest.main()
