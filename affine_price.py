"""Report 428. Count unshared BLC bits by composing affine maps of neutral slots.

Inputs to price use Lambweh's zero-based indices. Only attempt the expensive
part after a successful finite full-mode proof. A failed search is inconclusive.
"""
from functools import cache
from pathlib import Path
import sys

from composition_pilot import check, family
from tick_census import Budget, contexts, normalize
from verify_61 import encode, parse, require

CONST = -1


class Bound:
    """Closed interval [lo, hi] times 2**e with outward integer rounding."""
    __slots__ = ("lo", "hi", "e")
    precision = 512

    def __init__(self, lo, hi=None, e=0):
        hi = lo if hi is None else hi
        drop = max(0, hi.bit_length() - self.precision)
        self.lo = lo >> drop
        self.hi = (hi + (1 << drop) - 1) >> drop
        self.e = e + drop if hi else 0

    def __add__(self, b):
        if type(b) == int:
            b = type(self)(b)
        if b.e > self.e:
            return b + self
        # The smaller upper mantissa is at most 2**precision. Beyond
        # this shift even rounding upward contributes at most one unit.
        d = min(self.e - b.e, self.precision + 1)
        return type(self)(self.lo + (b.lo >> d),
                          self.hi + ((b.hi + (1 << d) - 1) >> d), self.e)

    __radd__ = __add__

    def __mul__(self, b):
        if type(b) == int:
            b = type(self)(b)
        return type(self)(self.lo*b.lo, self.hi*b.hi, self.e+b.e)

    __rmul__ = __mul__

    def floor_log(self):
        require(self.lo > 0 and self.lo.bit_length() == self.hi.bit_length(),
                "interval straddles a power of two, increase precision")
        return self.e + self.lo.bit_length() - 1


def price(t, interval=Bound):
    """For a closed finite term, return bounds on its full normal-form length."""
    nodes = [None]
    slots = [1]  # 0 denotes a single neutral of arbitrary cost.
    zero = interval(0)

    @cache
    def need(u):
        if type(u) == int:
            return u + 1
        return max(0, max(map(need, u)) - (len(u) == 1))

    @cache
    def intern(body, env):
        nodes.append((body, env))
        slots.append(sum(slots[i] for i in env))
        return len(nodes)-1

    def add(row, i, a, b=0):
        c, d = row.get(i, (zero, zero))
        row[i] = a+c, b+d

    def ident(f, start=0):
        return f, tuple({i: (interval(1), zero)} for i in range(start, start+slots[f]))

    def compose(row, args):
        # A slot coefficient is (copies, sum of extra binder depths).
        # CONST stores the fixed bit count in the first component.
        out = {}
        for j, (m, s) in row.items():
            if j == CONST:
                add(out, CONST, m)
                continue
            for i, (n, t) in args[j].items():
                if i == CONST:
                    add(out, CONST, m*n)
                else:
                    add(out, i, m*n, m*t+s*n)
        return out

    @cache
    def quote(f):
        if f == 0:
            return {0: (interval(1), zero)}
        # Reserve the last slot for the new bound variable.
        g, args = action(f, 0)
        row = compose(quote(g), args)
        m, s = row.pop(slots[f], (0, 0))
        add(row, CONST, 2+2*m+s)
        return {i: (a, b+a if i != CONST else 0) for i, (a, b) in row.items()}

    @cache
    def action(f, x):
        if f == 0:
            row = compose(quote(x), ident(x, 1)[1])
            add(row, 0, 1)
            add(row, CONST, 2)
            return 0, (row,)
        # Number the function slots first and the operand slots last.
        body, env = nodes[f]
        entries = [ident(x, slots[f])]
        start = 0
        for code in env:
            entries.append(ident(code, start))
            start += slots[code]
        return ev(body, tuple(entries))

    def ev(u, env):
        if type(u) == int:
            return env[u]
        if len(u) == 1:
            e = env[:need(u)]
            return (intern(u[0], tuple(x for x, _ in e)),
                    tuple(row for _, rows in e for row in rows))
        f, left = ev(u[0], env)
        x, right = ev(u[1], env)
        g, rows = action(f, x)
        args = left+right
        return g, tuple(compose(row, args) for row in rows)

    try:
        g, rows = ev(t, ())
        result = compose(quote(g), rows)
        if set(result) != {CONST}:
            raise ValueError("unbound slot")
        return result[CONST][0]
    finally:
        need.cache_clear()
        intern.cache_clear()
        quote.cache_clear()
        action.cache_clear()


def checked(bits, interval=Bound):
    import blc
    import call_table
    t = blc.parse(bits)
    p = call_table.search(t, False, 20000)
    require(p and p["rule"] == "finite_calls" and call_table.validate(t, p),
            "finite normalization proof required")
    return price(t, interval)


def controls():
    small = [encode(t) for n in range(4, 18) for t in contexts(n, 0, 0)]
    require(len(small) == 360, "small census")
    extras = []
    for k, w in family(49):
        bits = check(k, w)
        try:
            normalize(parse(bits), 30000)
        except (Budget, RecursionError):
            continue
        extras.append(bits)
    for bits in small + extras:
        z = checked(bits)
        require(z.e == 0 and z.lo == z.hi == len(encode(normalize(parse(bits)))),
                "literal readback " + bits)
    print("literal controls", len(small), len(extras))

    class Tiny(Bound):
        precision = 5

    for a in range(0, 220, 7):
        for b in (0, 1, 7, 33, 99, 2**120 + 7):
            x, y = Tiny(a), Tiny(b)
            for z, exact in ((x+y, a+b), (x*y, a*b), ((x+y)*x, (a+b)*a)):
                require(z.lo << z.e <= exact <= z.hi << z.e, "rounding")
    try:
        Tiny(31, 32).floor_log()
    except ValueError:
        pass
    else:
        raise ValueError("ambiguous exponent accepted")


EXPECTED = {
    (3, "aba"): 454399656400,
    (2, "babb"): 2402844322378,
    (2, "bbab"): 74619743500687935289400069054364860096086774989784964151018487637661374018707759823272452,
}


if __name__ == "__main__":
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    sys.setrecursionlimit(4000)
    controls()

    class Wide(Bound):
        precision = 768

    require(EXPECTED[2, "bbab"] > 3*10**76*(EXPECTED[2, "babb"]+1), "gap")
    for (k, w), expected in EXPECTED.items():
        bits = check(k, w)
        for interval in (Bound, Wide):
            result = checked(bits, interval)
            require(result.floor_log() == expected, "exponent " + w)
        print(k, w, expected)
