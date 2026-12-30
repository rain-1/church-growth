"""Growth certificates for recursive operators at 37 bits. Report 609.

The source list is a set of test fixtures. The prover recognizes the updates
independently of rank and allows input trees as clocks, seeds and operands.
"""
import csv
from functools import cache
from pathlib import Path

import blc
from blocks_bound import named
from partial29 import display
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

LOW = "below-L"
MID = "below-B"

BODIES = {
    13869695: r"(\a.a a m) (m (\a\b.a b a))",
    17236898: r"m (\a\b.a (\c.c a) b b) m",
    17334539: r"m (m (\a\b.b (\c.b a)) m) m",
    17507306: r"(\a.m a a) (\a\b.a b a) m",
    17652536: r"m (\a\b.b (a b) a) (\a.m) m",
    17652539: r"m (\a\b.a (b b) a) (\a.m) m",
    17652549: r"m (\a\b.b a b a) (\a.m) m",
    17652550: r"m (\a\b.a b b a) (\a.m) m",
    17783623: r"m (\a\b.b (a (\c.a) b)) m m",
    17784524: r"m (\a\b.b (a b) (\c.a)) m m",
    17784563: r"m (\a\b.b a b (\c.a)) m m",
    17784894: r"m (\a\b.b (a (\c.b)) a) m m",
    17784905: r"m (\a\b.a (\c.c b) a) m m",
    17784907: r"m (\a\b.a (b (\c.b)) a) m m",
    17785139: r"m (\a\b.a (b (\c.a)) b) m m",
    17785373: r"m (\a.a (\b\c.c I b)) m m",
}


def source(rank):
    return named(r"\m."+BODIES[rank])


T = named(r"\a\b.a b a")
APPENDER = named(r"\a\b.a (\c.c a) b b")
WRAP = named(r"\a\b.b (\c.b a)")
CONSTANT = {
    named(r"\a\b.a (b b) a"): "constant",
    named(r"\a\b.b a b a"): "repeat-right",
    named(r"\a\b.a b b a"): "repeat-left",
}
NUMERICAL = {
    named(r"\a\b.b (a (\c.a) b)"): "nest",
    named(r"\a\b.b (a b) (\c.a)"): "cancel",
    named(r"\a\b.b a b (\c.a)"): "diagonal",
    named(r"\a\b.b (a (\c.b)) a"): "lower",
    named(r"\a\b.a (\c.c b) a"): "history",
    named(r"\a\b.a (b (\c.b)) a"): "two-back",
    named(r"\a\b.a (b (\c.a)) b"): "swap",
    named(r"\a.a (\b\c.c I b)"): "identity",
}


def clock(t):
    if app(t) and homogeneous(t[0]):
        while app(t) and homogeneous(t[0]):
            t = t[1]
        return t


def marked(step):
    """Previous stage a contracts the top level, even on a top input."""
    if not (lam(step) and lam(step[0])):
        return False

    def mark(t):
        if t == 0:
            return 2
        if t in (1, 2):
            return 0
        if not app(t):
            raise ValueError
        left, right = map(mark, t)
        if right == 2:
            if left:
                raise ValueError
            return 1 if t[0] == 1 else 2
        return 1

    try:
        return mark(step[0][0]) == 1
    except ValueError:
        return False


def rule(t):
    if not (lam(t) and app(t[0])):
        return
    top, arg = t[0]
    if (lam(top) and app(top[0]) and top[0][0] == (0, 0)
            and homogeneous(top[0][1], 1) and clock(arg) == T):
        return "double"
    if homogeneous(arg) and clock(top) == APPENDER:
        return "appender"
    if not (homogeneous(arg) and app(top)):
        return
    if (lam(top[0]) and top[1] == T and app(top[0][0])
            and top[0][0][1] == 0 and app(top[0][0][0])
            and top[0][0][0][1] == 0 and homogeneous(top[0][0][0][0], 1)):
        return "single"
    if homogeneous(top[0]) and app(top[1]) and homogeneous(top[1][1]):
        if clock(top[1][0]) == WRAP:
            return "wrap"
    step = clock(top[0])
    if not step:
        return
    if homogeneous(top[1]):
        return NUMERICAL.get(step)
    if lam(top[1]) and homogeneous(top[1][0], 1):
        if marked(step):
            return "marked"
        return CONSTANT.get(step)


def prove(t):
    method = rule(t)
    if method:
        return MID if method in ("history", "double", "single") else LOW


def even_cycle(right):
    """Strict products at even n >= 8. Track bare vs long powers.

    'N' is a numeral, 0 the constant seed, i>0 a level, -i a long
    power. Check the optional period before dropping the count.
    """
    active = []
    N = "N"

    class Loop(Exception):
        pass

    @cache
    def mul(a, b):
        if a == N:
            return -b if b != N and b > 0 else b
        if a == 0:
            return N
        if (a, b) in active:
            raise Loop(active[active.index((a, b)):] + [(a, b)])
        active.append((a, b))
        if a < 0:
            y = b
            for _ in range(8):
                y = mul(-a, y)
            try:
                pair = mul(-a, mul(-a, y))
            except Loop as e:
                raise ValueError("unproved optional steps") from e
            assert pair == y
        else:
            z = mul(b, a-1) if right else mul(a-1, b)
            y = mul(mul(z, b), a-1)
        active.pop()
        return y

    trace = []
    for i in range(1, 8):
        try:
            trace.append(mul(i, N))
        except Loop as e:
            return trace, e.args[0]
    raise ValueError("missing cycle")


def check():
    source_file = Path(__file__).parent / "results/round606/open37.csv"
    with source_file.open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k in BODIES:
        t = source(k)
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert display(t) == rows[k]["term"]
        assert prove(t) in (LOW, MID)
        print(k, rule(t), prove(t))
    for right in (True, False):
        trace, cycle = even_cycle(right)
        assert len(trace) == (3 if right else 6)
        assert cycle[0] == cycle[-1]
        print(trace, cycle)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
