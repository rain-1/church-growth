"""Three permutations of a fixed argument and six neighbouring cases.

Recognition only. The inductions behind the labels are in notes 297–299.
"""
from blocks_bound import named
from symbolic import app, lam

FIXED = named(r"\m.m (\a.a (\b\c.c b m)) m")
EVEN = named(r"\m.m (\a.a (\b\c.c m b)) m")
APPEND = named(r"\m.m (\a.a (\b\c.b c m)) m")
CASES = {
    FIXED: "fixed",
    EVEN: "even-strip",
    APPEND: "append",
    named(r"\m.m (\a\b.a (b b) a) Z"): "zero",
    named(r"\m.m (\a.m (\b\c.a c b)) m"): "swap",
}
STEPS = {
    named(r"\a.a (\b.b a b a)"): "internal",
    named(r"\a\b.a (b b) a"): "left",
    named(r"\a\b.b a b a"): "middle",
    named(r"\a\b.a b b a"): "right",
}


def clock(t):
    return t == 0 or app(t) and clock(t[0]) and clock(t[1])


def recognize(f):
    if f in CASES:
        return CASES[f]
    if not (lam(f) and app(f[0]) and app(f[0][0])):
        return
    op, x = f[0]
    count, step = op
    if clock(count) and x == 0 and STEPS.get(step) == "internal":
        return "internal"
    if x == 0 and step == 0 and app(count) and clock(count[0]):
        name = STEPS.get(count[1])
        if name in ("left", "middle", "right"):
            return name


def state(n, height):
    """Output class of the fixed reset after a separate number of updates."""
    if n < 2 or height < 0:
        raise ValueError((n, height))
    return ("numeral", "power", "G", "H")[height % (3 + n % 2)]


def strip(q, a, b):
    """Predicted level on the band of note 298, including its boundary."""
    if q < 4 or q % 2 or min(a, b) < 0:
        raise ValueError((q, a, b))
    if not b:
        return a
    if not a or b == 1:
        return 0
    if a == 1:
        return b - 1
    if 2 - q <= b - a <= q - 1:
        return 0 if (b - a) % 2 == 0 else b - 1
    raise ValueError("outside the strip")
