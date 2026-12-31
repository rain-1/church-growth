from unittest import TestCase

from periods627 import Block, N, Need, descent, discover, infer, products, proof, unfold


class Adaptive(TestCase):
    def test_refine(self):
        width, (mod, minimum, history, (app, k, periods, count)) = infer()
        self.assertEqual((width, mod, minimum, count), (5, 420, 10, 8778))
        self.assertIn((0, 7), history)
        self.assertEqual(periods, set(range(1, 8)))
        self.assertEqual(app(Block(1), k.shift(3, "c")), k.long())
        self.assertEqual(descent(lambda y: unfold(Block(12, True), y, app, k), width),
                         (3, 60, (-3, -4, -5), 15,
                          (Block(12).long(), Block(1).long(), N)))

    def test_incomplete(self):
        with self.assertRaises(Need):
            proof(61, 11, 5, 24, 51, 60, 25, 385)
        with self.assertRaises(ValueError):
            discover(5, 61, 11)
        with self.assertRaises(ValueError):
            infer(max_width=4)

    def test_tags_do_not_collapse(self):
        def step(op, y):
            return y._replace(tag="j" if y.tag == "i" else "i")
        app, _ = products(step, 1, 0, 10)
        with self.assertRaises(Need):
            app(Block(1).long(), Block(60, tag="i"))

    def test_finite_orbits(self):
        # Literal-height cross-check with K varying independently of n.
        _, _, _, (app, _, _, _) = discover(385, 61, 11)
        for ell in (76, 160, 244):
            k = Block(5*ell+1)
            w = 5*ell+5
            x = N
            hits = []
            for j in range(1, w+1):
                x = unfold(Block(12, True), x, app, k)
                if x.tag == "c":
                    x = x.shift(k.h-61)
                if x == N:
                    hits.append(j)
            self.assertEqual(hits, [3*ell-3])
            self.assertEqual(x, Block((w-34)//3).long())
