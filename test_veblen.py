import io
from pathlib import Path
import unittest

import blc
from atlas import numeral
from epsilon import COPY, FINISH, START, TROMP, term
from symbolic import D, I
from test_epsilon import nf, layer
import veblen as v


def apply(t, *args):
    for a in args:
        t = t, a
    return t


def abstract(n, t):
    for _ in range(n):
        t = (t,)
    return t


def token(i):
    # A separately generated normal form of p_i, including the clock y y.
    # Binders (outside in) are s, a_i, ..., a_1, k, d, h, y.
    y_call = apply(i + 4, (0, 0), *range(i + 3, 1, -1))
    return abstract(i + 3, (0, ((0, (1, (y_call,))),)))


class Builders(unittest.TestCase):
    def test_examples(self):
        # Parse named sources independently of the de Bruijn templates.
        p = r"(\s\a\k\d.d (\h.h (d (\y.s (y y) a k d))))"
        g = r"(\c\d.c (\s\x.d (\h.s h x)) (d (\v.v)))"
        f = r"(\d.d (\v.v))"
        last = r" (\s\y.s y y) n"
        delta = r" (\d.d d)"
        flat = (r"\n.n n (\a\k\d.d (\h.h (d (\y.y a k d))))"
                r" (\c\d.c (\s\x.d (\h.s h x)) (d d))" + delta + last)
        stack = "let g=" + g + r" in \n.n g " + f + " " + p + " g" + delta + last
        nest = r"\n.n n (\c.c " + p + " " + g + " " + f + ") " + f + last
        row = r"\n.n (\g\c.c " + p + " g " + f + ") " + g + " " + f + last
        examples = list(v.examples())
        self.assertEqual(list(map(len, examples)), [131, 168, 168, 171])
        self.assertEqual(list(map(blc.parse, examples)), list(map(term, (flat, stack, nest, row))))
        self.assertEqual(nf((v.RAISE, TROMP)), nf(v.NEST))
        for bits in examples:
            t = blc.parse(bits)
            self.assertTrue(v.recognize(t).strict)
            for x in range(2):
                self.assertEqual(nf((t, numeral(x))), numeral(x))

    def test_generated_operators(self):
        # Rigid code at the top exposes the entire stack without running it.
        for n in range(11):
            op = apply(numeral(n), TROMP, 0, v.TOKEN)
            expected = (0, token(n + 1))
            for i in range(n, 0, -1):
                expected = expected, nf((token(i), I))
            self.assertEqual(nf((op,)), (expected,))
            self.assertEqual(nf((token(n + 1), ((0, 1),))), nf(((token(n + 2), I), 0)))

    def test_row_selection(self):
        # Leave the initial code rigid, so that each use of R appears
        # as one more argument list, down to the original G.
        prediction = TROMP
        for n in range(1, 13):
            prediction = (apply(0, token(1), prediction, FINISH),)
            actual = apply(numeral(n), v.RAISE, TROMP, 0)
            self.assertEqual(nf((actual,)), nf(prediction))

    def test_diagonal(self):
        # Reduce U_j with rigid operands, down through d_i at several arities.
        # With actual last input z, the first operand must occur z^z times.
        for j in range(1, 5):
            for i in range(4):
                for z in range(1, 4):
                    d = layer(i, raw=True)
                    args = list(reversed(range(i)))
                    higher = list(reversed(range(i, i + j + 1)))
                    op = apply(token(j), I, *higher, d)
                    actual = apply(op, *args, numeral(z))
                    tree = higher[1]
                    for _ in range(z**z):
                        tree = higher[0], tree
                    # Expected outer operation is M_{i+1} applied to a
                    # diagonal. Leave d_i's y argument open in that diagonal.
                    inside = apply((0, 0), *(h + 1 for h in higher), d)
                    diagonal = d, (inside,)
                    expected = apply(numeral(z), diagonal, *args, numeral(z))
                    self.assertEqual(nf(actual), nf(expected))
                    # Separately force a single branch with the clock closed.
                    branch = apply(diagonal, *args, numeral(z))
                    wanted = apply(tree, *higher[2:], d, *args, numeral(z))
                    self.assertEqual(nf(branch), nf(wanted))

    def test_nested_token(self):
        # The token used as d is now itself p_i. The inner y sees y y.
        for i in range(1, 5):
            p = token(i)
            for z in (1, 2):
                args = list(reversed(range(1, i + 2)))
                t = apply(p, 0, *args, START, numeral(z))
                branch = apply(0, numeral(z**z), *args, START)
                # d_0 supplies the final z after the branch. For the other
                # calls of the iteration leave the argument of p_i open.
                y_call = apply(1, (0, 0), *(a + 1 for a in args), START)
                diagonal = START, (y_call,)
                expected = apply(numeral(z), diagonal, numeral(z))
                self.assertEqual(nf(t), nf(expected))
                self.assertEqual(nf((diagonal, numeral(z))), nf((branch, numeral(z))))

    def test_search(self):
        out = io.StringIO()
        v.write_csv(out, 5)
        self.assertEqual(out.getvalue(), Path(__file__).with_name("results").joinpath("veblen.csv").read_text())
        rows = list(v.search(5))
        self.assertEqual(len(set(bits for bits, _ in rows)), 256)
        self.assertEqual(sum(p.strict for _, p in rows), 210)
        for bits, p in rows:
            self.assertEqual(p.strict, p.family != "nest" or p.clock.accepts_zero)
            t = blc.parse(bits)
            self.assertEqual(nf((t, numeral(0))), numeral(0) if p.strict else I)
            self.assertEqual(nf((t, numeral(1))), numeral(1))

    def test_exclusions(self):
        for factors in ((), ((0,),), (1,)):
            with self.assertRaises(ValueError):
                v.program("row", factors)
        for t in (D, COPY, FINISH, v.RAISE, (v.program(),), (v.program("stack")[0], COPY),
                  (apply(0, v.RAISE, TROMP, D, START, 0),)):
            self.assertIsNone(v.recognize(t))
        self.assertEqual(v.recognize(v.program("nest")).bound, ("epsilon_0", 2))
        self.assertFalse(v.recognize(v.program("nest")).strict)
