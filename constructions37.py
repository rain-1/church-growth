"""Parity-free reset in 39 bits. Replay or classify a clock family, note 486."""
from argparse import ArgumentParser

import blc
import ranges
import reset37
import towers
from atlas import numeral
from blocks_bound import named
from round_depth import field
from symbolic import app, lam
from tick_census import normalize

SOURCE = "000101100001100000010101101101110111010"
RANK = 59346955
STEP = named(r"\x.x (\a\b.b a x x)")


def classify(bits):
    """Return eventual P4 depths by cutoff modulo 3, or None outside the family."""
    t = blc.parse(bits)
    if not lam(t) or not app(t[0]):
        return None
    operator, seed = t[0]
    if reset37.index(seed) is None:
        return None
    count = towers.ONE
    while app(operator):
        k = reset37.index(operator[0])
        if k is None:
            return None
        count = towers.mul(count, k)
        operator = operator[1]
    if operator == STEP and count != towers.ONE:
        base = field(count) + "/3"
        return (base, base, base + "-1" if seed == 0 else base)


def product(f, *args):
    for x in args:
        f = f, x
    return f


def update(x):
    return ((product(0, 1, x, x),),)


def nest(f, k, x):
    for _ in range(k):
        x = f, x
    return x


def nf(t):
    """Permit five opaque variables and convert to one-based indices."""
    def lift(x, d):
        if type(x) is str:
            return d + 1 + "MUBDz".index(x)
        if type(x) is int:
            return x + 1
        return tuple(lift(y, d + (len(x) == 1)) for y in x)
    return wrapped(lift(t, 0))


def wrapped(t):
    for _ in range(5):
        t = (t,)
    return normalize(t, fuel=200000)


def replay():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the replay.")
    term = blc.parse(SOURCE)
    assert STEP == ((0, update(2)),)
    assert term == (product(0, STEP, 0),)
    assert len(SOURCE) == 39 and ranges.rank(SOURCE) == RANK
    assert ranges.program(39, RANK) == SOURCE
    assert classify(SOURCE) == ("n/3", "n/3", "n/3-1")
    assert classify(reset37.D) is None
    for clock in (0, (0, 0)):
        for seed in (0, (0, 0)):
            formulas = classify(blc.encode((product(clock, STEP, seed),)))
            assert formulas and (formulas[0] == formulas[2]) == (seed != 0)

    assert nf((term, numeral(0))) == nf(numeral(0))
    assert nf((term, numeral(1))) == nf(update(numeral(1)))
    a = update(numeral(2))
    u = (numeral(2), a)
    assert nf((term, numeral(2))) == nf(nest(a, 2, update(u)))

    # Each equality is checked under binders by beta-normalizing both sides.
    # M, U, B and D can stand for unevaluated subexpressions. Freeze large
    # subterms whenever the identity needs only the exposed constructor.
    identities = 0

    def equal(x, y):
        nonlocal identities
        assert nf(x) == nf(y), (x, y)
        identities += 1

    a, b = update("M"), update("U")
    equal((STEP, "M"), ("M", a))
    for s in range(2, 10):
        u = numeral(s), a
        e = nest(a, s, "B")
        prev = nest(a, s-1, "B")
        equal((u, "B"), e)
        equal((STEP, e), product("M", prev, e, e, "M"))
        equal((prev, e), product(("B", (a, "B")), *(["M"] * (4*s-4))))
        equal(product(b, "z", numeral(s)), product(nest("z", s, "U"), "U"))
        equal(((a, "B"), u), product(e, "M", "M"))
        equal(((a, b), numeral(s)), product(nest(b, s, "M"), "M"))
        for t in range(1, 7):
            # The R, N and W columns and the first h and w rows.
            equal(product(update(u), "D", (numeral(t), a)),
                  product(nest(a, t+s-1, "D"), "M", "M", u))
            equal(product(b, "D", numeral(t)),
                  product(nest("D", t, "U"), "U"))
            equal(product(b, "D", nest(a, t, "U")),
                  product("D", nest(a, t-1, "U"), "M", "M", "U", "U"))
            equal(((a, "D"), numeral(t)), product(nest("D", t, "M"), "M"))
            equal(((a, u), numeral(t)), product(nest(a, s*t, "M"), "M"))
    for s in range(8, 150):
        for x in range(s, 3*s):
            assert (s-1)*((x-1)//2) >= 2*x + 1
            assert s*x >= 2*x + 1
            assert s**x >= 2*x + 2
            assert 16*x*x >= 2*s*x + 2
            assert x*2**x > 3*x*x + 2
    print(f"39 bits, rank {RANK}, {identities} open beta identities, checks passed")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("programs", nargs="*")
    args = cli.parse_args()
    if not args.programs:
        replay()
    print("Depth against F_(omega*4), n = 3 floor(N/3), eventual by N mod 3")
    for bits in args.programs or (SOURCE,):
        result = classify(bits)
        print(bits, *result if result else ("unknown",))
