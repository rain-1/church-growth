"""A square with a changing base, report 619."""
import blc
from blocks_bound import named
from odd37 import S, numeral
from ranges import program
from symbolic import app, lam

SOURCE = named(r"\m.m D (\a\b.b m (b a))")


def ladder(t):
    if not (lam(t) and lam(t[0])):
        return False
    b = t[0][0]
    return (app(b) and b[1] == (0, 1) and app(b[0]) and b[0][0] == 0
            and numeral(b[0][1], 2))


def fatal(t):
    if not app(t):
        return False
    clock, f = t
    if not ladder(f):
        return False
    copies = 0
    while app(clock) and numeral(clock[0]):
        clock = clock[1]
        copies += 1
    return copies > 0 and clock == S


def prove(t):
    if not lam(t):
        return
    if fatal(t[0]):
        return "below-L"


def descent(t, w):
    """Trace Y_{tw} V_{tw,t} down to Y_2 V_{2,t} and return with base tw."""
    assert t >= 2 and w >= 2
    i, j = t*w, t*w
    while i > 2:
        i, j = j, i-1
        i, j = j, i-1
    assert (i, j) == (2, 2)
    return t*w


def check():
    from atlas import numeral as church
    from shortlist35 import nf
    assert program(37, 13772493) == blc.encode(SOURCE)
    assert prove(SOURCE)
    assert prove(named(r"\m.m ((m m) D) (\a\b.b (m m) (b a))"))
    for s in (r"\m.m D (\a\b.b (b m a))", r"\m.m D (\a\b.b m (a b))",
              r"\m.m D (\a\b.b m (b b))", r"\m\x.x D (\a\b.b x (b a))"):
        assert not prove(named(s))
    for n in (1, 2):
        m = church(n)
        f = named(r"\m\a\b.b m (b a)"), m
        g = named(r"\m\a\b.b (b m a)"), m
        w = n*n**n
        # Both operators agree on M, even though the square proof only
        # applies to F. Use free variables so no tower needs evaluating.
        assert nf(((f, 0), m)) == nf((church(w), 0))
        assert nf(((g, 0), m)) == nf((church(w), 0))
        # (G x)(G y) = (G y)(y^[w] x), the pair descent in report 620.
        assert nf(((g, 0), (g, 1))) == nf(((g, 1), ((church(w), 1), 0)))
        # Check the first two squares of F.
        u = f, f
        a = church(w), f
        assert nf((u, m)) == nf(a)
        assert nf((u, u)) == nf((a, (a, a)))
    assert descent(8, 8) == 64
    print(13772493, "square checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
