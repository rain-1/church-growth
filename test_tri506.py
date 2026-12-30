"""Small independent reductions for the triangular extension. Note 506."""
import unittest
import blc
from atlas import numeral
from frames502 import triangular
from ranges import program
from shortlist35 import nf
from symbolic import D, I
from tri506 import prove


def wrappers(i, t):
    for _ in range(i):
        t = (t,)
    return t


def operator(c):
    return ((0, ((1, wrappers(c, c)),)),)


def projection(i):
    return wrappers(i+1,i)


class Triangular(unittest.TestCase):
    def test_operator(self):
        for c in range(1,8):
            t = operator(c)
            self.assertEqual(triangular(t), c)
            self.assertEqual(nf((t,(I,))), I)
            for i in range(4):
                self.assertEqual(nf((t,projection(i))),wrappers(i,projection(i+c)))
            for n in range(1,5):
                self.assertEqual(nf((t,numeral(n))),projection(c*n))
        self.assertFalse(triangular(operator(0)))
        self.assertFalse(prove((D,D)))
        with self.assertRaises(ValueError):
            prove(0)

    def test_square(self):
        t = operator(1)
        for i in range(1,5):
            q = numeral(i),t
            self.assertEqual(nf((q,q)),projection(i))
            self.assertEqual(nf((numeral(i),projection(i))),projection(i*i))

    def test_sources(self):
        a,b = [blc.parse(program(38,k)) for k in (21782022,22074027)]
        self.assertTrue(prove(a) and prove(b))
        self.assertEqual(nf((a,numeral(0))),I)
        self.assertEqual(nf((b,numeral(0))),I)
        for n in range(1,5):
            self.assertEqual(nf((a,numeral(n))),projection(n*n))
        for n in range(1,9):
            j = 0
            while (j+1)*(j+2)//2 <= n-1:
                j += 1
            r = n-1-j*(j+1)//2
            expected = projection(n*j) if not r else wrappers(j+1-r,projection(j+1))
            self.assertEqual(nf((b,numeral(n))),expected)


if __name__ == "__main__":
    unittest.main()
