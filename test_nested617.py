from functools import cache
from unittest import TestCase

from blocks_bound import named
from nested617 import BODIES, DIVERGE, method, reset
from shortlist35 import nf


def model(s, limit):
    """Finite model of 17237767. Only a consistency check, see report 617."""
    def cut(n):
        return n if n < limit else limit + (n-limit) % 6

    @cache
    def product(x, y):
        op, *p = x
        if op == "N":
            a = p[0]
            if y[0] == "N":
                return "N", cut(y[1]**a)
            if y[0] == "P":
                return "P", cut(y[1]*a), y[2]
            return "P", a, y
        if op == "T":
            return "R", 1, y, p[0]
        if op == "P":
            r, b = p
            if b[0] == "T":
                return "R", r, y, b[1]
            z = y
            for _ in range(r):
                z = product(b, z)
            return z
        if op == "R":
            r, b, c = p
            z = product(b, y)
            a = product(y, c)
            for _ in range(r):
                z = product(z, a)
            return z
        raise AssertionError(x)

    x = "N", s
    for i in range(1, 6):
        x = product(x, ("T", x))
        if x[0] == "N":
            product.cache_clear()
            return i


class Nested(TestCase):
    def test_templates(self):
        for k, b in BODIES.items():
            step = r"(\a.a ("+b+"))"
            base = r"\m.m ((m m) "+step+") "
            if k == 17237344:
                self.assertIsNone(method(named(base+"m")))
                base = r"\m.m "+step+" "
            self.assertEqual(method(named(base+"m")), k)
            self.assertEqual(bool(method(named(base+"(m m)"))), k != 17237985)
            self.assertEqual(bool(method(named(base+"m m"))), k in DIVERGE)
            self.assertIsNone(method(named(base+"I")))
        self.assertIsNone(method(named(r"\m.m (\a.a (\b\c.c a b c)) m")))

    def test_reset(self):
        for s in range(5, 17):
            for limit in (18, 22):
                self.assertEqual(model(s, limit), reset(s))

    def test_peel(self):
        # 17237790. The two factories can be arbitrarily large under a binder.
        def eq(left, right):
            self.assertEqual(nf(named(r"\m\u\a\b."+left)), nf(named(r"\m\u\a\b."+right)))
        a = r"(\a\c.c m (c a))"
        b = r"(\b\c.c u (c b))"
        eq(a+" a ("+a+" b)", "("+a+" b) m (a m (a b))")
        eq(b+" a b", "b u (b a)")
        eq(a+" a m", "m m (m a)")

    def test_right_arguments(self):
        # Open equations for 17238109 and 17237344.
        for term, value in (
            (r"(\a\c.c a m c) a b", "b a m b"),
            (r"(\a\c.c a u c) a b", "b a u b"),
            (r"(\a\b\c\d.a d b) a b", r"\c\d.a d b"),
        ):
            self.assertEqual(nf(named(r"\m\u\a\b."+term)), nf(named(r"\m\u\a\b."+value)))
