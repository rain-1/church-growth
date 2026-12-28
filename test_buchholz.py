"""Audit OT syntax, cofinal branch examples and both physical implementations."""
import unittest
import sys
from functools import lru_cache
import blc
import buchholz_blc as emitter
from hydra_programs import program, operator
from atlas import numeral
from test_epsilon import nf
import buchholz as b
import hydra_buchholz as h
import hydra_stack as hs
import check_buchholz as independent
import verify_87 as literal
from hydra_projection import M, S, append


@lru_cache(None)
def terms(n):
    if not n:
        return ((),)
    return tuple(((v, c),) + s
                 for k in range(n) for c in terms(k)
                 for s in terms(n-1-k) for v in range(s[0][0] if s else 0, 3)
                 if b.ot(((v, c),) + s))


def corpus(n):
    for k in range(1, n+1):
        for a in terms(k):
            if a[0][0] == 0:
                yield a


class Arithmetic(unittest.TestCase):
    def test_six_nodes(self):
        counts = [0, 0, 0]
        for a in corpus(6):
            small = b.step(a, 2)
            large = b.step(a, 3)
            if a[-1] == b.ONE:
                counts[0] += 1
                self.assertEqual(small, large)
                self.assertEqual(small, a[:-1])
            else:
                counts[1 if list(b.path(a))[-1][1] == 0 else 2] += 1
                self.assertLess(small, large)
        self.assertEqual(counts, [492, 1078, 1061])

    def test_diagonal(self):
        for i in range(1, 21):
            self.assertLess(b.diagonal(i), b.diagonal(i+1))
            for x in range(2, 9):
                z = b.ONE
                for _ in range(x):
                    z = i-1, (z,)
                self.assertEqual(b.step(b.diagonal(i), x), ((0, (z,)),))
        self.assertEqual(b.step(((0, (b.ONE,)),), 5), (b.ONE,)*5)
        for a in [(), ((1, ()),), (b.ONE, (0, (b.ONE,))),
                  ((0, ((0, ((1, ()),)),)),)]:
            with self.assertRaises(ValueError):
                b.step(a, 2)


class Programs(unittest.TestCase):
    def test_sizes(self):
        for c in (2, 3):
            short = program(3, c)
            self.assertEqual(len(blc.encode(short)), 61 if c == 2 else 68)
            self.assertEqual(nf((short, numeral(0))), (0,))
            closed = ((0, 0), 0), operator(3, c)
            for _ in range(4):
                closed = closed, 0
            bits = blc.encode(((closed,), numeral(2)))
            self.assertEqual(len(bits), 87 if c == 2 else 94)
            if c == 2:
                self.assertEqual(bits, literal.BITS)
        for clock, size in (("linear", 65), ("square", 69)):
            strict = ((program(3, 2, clock)[0], 0),)
            self.assertEqual(len(blc.encode(strict)), size)
            self.assertEqual(nf((strict, numeral(0))), numeral(0))

    def test_compiler(self):
        for a, top in [((), 0), ((b.ONE,), 0), (b.diagonal(2), 2),
                       (b.diagonal(11), 11), (b.step(b.diagonal(2), 3), 1)]:
            for c in (2, 3, 4, 7):
                bits = emitter.compile_blc(a, c)
                outer = literal.parse(bits)
                self.assertEqual(blc.parse(bits), emitter.program(a, c))
                bind_m, seed = outer[0]
                bind_h, op = bind_m[0]
                self.assertEqual(op, literal.parse(blc.encode(operator(3, c))))
                for i in range(4):
                    m = literal.normal(literal.subst(seed, literal.church(i)))
                    self.assertEqual(m, literal.church(i+2))

                def unroll(t):
                    j, children = t
                    result = literal.iterate(1, j, 2)
                    for child in children:
                        result = unroll(child), result
                    return result

                body = unroll(h.listing(h.encode(a), top))
                self.assertEqual(bind_h[0], literal.app(body, 2, 2, 2))
        with self.assertRaises(ValueError):
            emitter.compile_blc(((2, ()),))


class Physical(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        old = sys.getrecursionlimit()
        cls.addClassCleanup(sys.setrecursionlimit, old)
        sys.setrecursionlimit(max(old, 5000))

    def branch(self, z, top, x, c, n=2):
        v = M if x <= n**n else (0, (M,)*x)
        start = hs.apply(h.listing(z, top), v)
        q = h.Proof(start, n, c, record=True)
        out = q.project(z, top, x)
        op = h.listing(out, top)
        if h.value(z)[-1] == b.ONE:
            op = append(op, *((M,)*x))
        self.assertEqual(q.tree, hs.apply(op, v))
        self.assertTrue(independent.verify(start, q.tree, q.log, n, c))
        return out

    def test_small(self):
        for a in corpus(4):
            for c in (2, 3):
                for x in (2, 5):
                    self.branch(h.encode(a), 2, x, c)

    def test_carry_on(self):
        for c in (2, 3):
            for i in (1, 3, 11 if c == 2 else 12):
                z = h.encode(b.diagonal(i))
                for x in (4, 4, 3):
                    z = self.branch(z, i, x, c)
            z = h.encode(b.diagonal(2))
            for _ in range(3):
                z = self.branch(z, 2, 2, c)
            # Unequal labels, decorated path, multiple waiting siblings.
            a = ((0, ((3, ()), (2, ((2, ()), (1, ()))))),)
            self.branch(h.encode(a), 3, 3, c, 3)

    def test_initial(self):
        self.assertEqual(literal.expose(), literal.app(16, 0, 0, 0))
        for c in (2, 3):
            for n, t in [(2, 16), (7, 7), (4, 16), (6, 36), (9, 9)]:
                i = t - (5 if c == 2 else 4)
                p = h.launch(n, t, c, record=True)
                target = append(h.listing(h.encode(b.diagonal(i)), i), *((M,)*n))
                for _ in range(3):
                    target = hs.apply(target, M)
                self.assertTrue(independent.verify(hs.initial(t, 3), target, p.log, n, c))
                self.assertEqual(p.tree, target)
            with self.assertRaises(ValueError):
                h.launch(2, 16, c, 13)
            with self.assertRaises(ValueError):
                h.launch(2, 40, c)

    def test_more_copies(self):
        for c in (4, 5, 6, 9, 15):
            for n, t in [(2, 16), (5, 5), (8, 8)]:
                i = t-3
                p = h.launch(n, t, c, record=True)
                target = append(h.listing(h.encode(b.diagonal(i)), i), *((M,)*n))
                for _ in range(3):
                    target = hs.apply(target, M)
                self.assertEqual(p.tree, target)
                start = hs.initial(t, 3)
                self.assertTrue(independent.verify(start, target, p.log, n, c))
                with self.assertRaises(ValueError):
                    independent.verify(start, target, p.log, n, c-1)
                with self.assertRaises(ValueError):
                    h.launch(n, t, c, i+1)
            z = self.branch(h.encode(b.diagonal(2)), 2, 2, c)
            self.branch(z, 2, 2, c)
        for c in (1, 0, -1, 2.5):
            with self.assertRaises(ValueError):
                h.Proof(M, 2, c)
            with self.assertRaises(ValueError):
                independent.verify(M, M, [], 2, c)
            with self.assertRaises(ValueError):
                emitter.program((), c)

    def test_reject(self):
        start = hs.initial(3, 3)
        for log in [[("fan", 3, 17)], [("raw", 2)], [("trim", 3, hs.leaf(4))],
                    [("trim", 1, (0, (S, S)))], [("raw", 3)], [("skip", 3)]]:
            with self.assertRaises(ValueError):
                independent.verify(start, start, log, 2, 2)
        p = h.launch(2, 16, 2, record=True)
        with self.assertRaises(ValueError):
            independent.verify(hs.initial(16, 3), p.tree, p.log, 2, 3)
        with self.assertRaises(ValueError):
            independent.verify(hs.initial(16, 3), p.tree, p.log[:-1], 2, 2)
        with self.assertRaises(ValueError):
            h.Proof(hs.apply(h.listing(h.encode(b.diagonal(1)), 1), M), 2, 2).project(
                h.encode(b.diagonal(1)), 1, 20)


if __name__ == "__main__":
    unittest.main()
