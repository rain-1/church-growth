from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from more624 import G, H, SOURCE, STEP, family, low, ring, route
from shortlist35 import nf


class Wrappers(TestCase):
    def test_syntax(self):
        for s in (r"\m.m (\a\b.a (\c.b) b a) (m m) m",
                  r"\m.(m m) (\a\b.a (\c.b) b a) (m m) (m m)"):
            self.assertEqual(family(named(s)), "powers")
        self.assertEqual(family((H, (H, H))), "rings")
        for t in (named(r"\m.(m m) (\a\b.a (\c.b) b a) m m"),
                  named(r"\m.m (\a\b.a (\c.b) a b) m m"),
                  named(r"\m.m (\a\b.a (\c.b) b a) m I"),
                  (H, H), (H, (H, (H, H)))):
            self.assertIsNone(family(t))

    def test_backward_list(self):
        k = named(r"\x\y.x")
        for s in (1, 2):
            levels = [numeral(s)]
            for i in range(1, 9):
                levels.append((STEP, levels[-1]))
                b = 0
                for d in reversed(range(1, i+1)):
                    if d % 2:
                        a = levels[i-1-d//2]
                    else:
                        a = 0
                        for _ in range(d//2-1):
                            a = k, a
                    b = b, a
                self.assertEqual(nf((levels[-1], 0)), nf(b))

    def test_levels(self):
        levels = [numeral(1)]
        for _ in range(9):
            levels.append((H, levels[-1]))
        for i in range(3, 10):
            for r in range(2, i+1):
                x = H
                for _ in range(r):
                    x = (x,)
                self.assertEqual(nf((levels[i], x)), nf(H if i%2 else ((H,),)))

    def test_strict(self):
        self.assertEqual(family((G, (G, G))), "strict")
        self.assertEqual(family(((((G, (G, G)), (0, 0)), 0),)), "strict")
        self.assertIsNone(family((((G, (G, G)), H),)))
        m = numeral(2)
        x = (m,)
        for i in range(1, 7):
            prev = x
            x = G, x
            if i >= 3:
                self.assertEqual(nf((x, 0)), nf(((0, prev), (0, 0))))
        r = G, (G,)
        from last_loss import contract
        # The normalized R_H, applied to H, comes back to the same call.
        self.assertEqual(nf(r), named(r"\b.b (\c.(\a\d.d a (a (\e.d)))) (\a\d.d a (a (\e.d)))"))
        self.assertEqual(contract((nf(r), G)), (r, G))

    def test_strict_seed(self):
        j = G, G
        for n in (2, 3, 5):
            m = numeral(n)
            power = m, (G, ((m,),))
            self.assertEqual(nf((j, (m,))), nf(power))
            self.assertEqual(nf((j, power)), m)
            levels = [(m,)]
            for _ in range(n+1):
                levels.append((G, levels[-1]))
            self.assertEqual(nf((j, m)), nf(levels[-1]))
            self.assertEqual(nf((j, levels[2])), m)

    def test_tables(self):
        cells = low()
        self.assertEqual(cells[-4], ". . . . . . . . .")
        for i in range(6):
            self.assertEqual(ring(i)[-1], "." if i in (1,2) else "H")
        for i in (9,10,12,15,17,1023,1025):
            self.assertEqual(route(i), "diverges")
        for i in (16,32,1024,1<<100):
            self.assertEqual(route(i), "power")
