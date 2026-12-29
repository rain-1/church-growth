"""Report 447. Infer a phase observation and allowable arrow results.

The template describes sufficient conditions for the two phase construction
and the orbit proof. Solving this finite constraint system is not a decision
procedure for normalization. ForestOrbit.lean checks the selected family.
"""
from dataclasses import dataclass
from itertools import product
from math import prod

from gate49 import CHAIN, arrows, distance
from phase49 import solutions
from verify_61 import require


@dataclass(frozen=True)
class Slot:
    index: int


def goals(word, mode="orbit"):
    """Build the inclusions, with concrete letters or symbolic slots.

    An atom U on the left has upper bound G(M), and J has upper bound M -> H.
    For the renewal calculation forget the result of an observation to H.
    """
    require(mode in ("fixed", "orbit", "rigid"), "mode")
    p, extra = divmod(len(word), 2)
    require(not extra and 3 <= p <= 64, "height")
    full = arrows("M", word)
    small = arrows((("U", "L"), "O"), "HR" * (p-2))
    yield "ceiling", small, full
    yield "return", arrows("J", "HR"*p), (full, "L")
    yield "outer reset", word[-1], "R"

    # E(M_i) = ((stack(M_other) -> L) -> a_i) -> M_i.
    # Remove the 2p common outer arrows of the lifted pair. This
    # determines both the observation on the opposite phase and the
    # result required of the guard.
    bridge = arrows(full, ("L", "a", "Mi"))
    for _ in range(2*p):
        bridge = bridge[0]
    (observation, result), guard = bridge
    if mode == "fixed":
        yield "old second result", word[1], "R"
        return
    yield "last application", ("M", "H"), observation
    yield "renewal", "H", result
    yield "guard", guard, ("L" if mode == "orbit" else "R")


BOUNDS = {"U": arrows("M", "HR"), "J": ("M", "H")}


def atomic(left, right):
    """Emit the unary constraints from contravariant arrow comparison."""
    if left == right or left == "R" or right == "H":
        return
    if isinstance(left, str) and left in BOUNDS:
        yield from atomic(BOUNDS[left], right)
    elif isinstance(left, tuple) and isinstance(right, tuple):
        yield from atomic(right[0], left[0])
        yield from atomic(left[1], right[1])
    elif isinstance(left, Slot) and isinstance(right, str) and right in CHAIN:
        yield left.index, CHAIN[:CHAIN.index(right)+1]
    elif isinstance(right, Slot) and isinstance(left, str) and left in CHAIN:
        yield right.index, CHAIN[CHAIN.index(left):]
    else:
        require(isinstance(left, str) and isinstance(right, str)
                and left in CHAIN and right in CHAIN and
                CHAIN.index(left) <= CHAIN.index(right), "unsupported inclusion")


def synthesize(p, mode="orbit"):
    require(type(p) is int and 3 <= p <= 64, "range")
    row = [CHAIN] * (2*p)
    for reason, left, right in goals(tuple(map(Slot, range(2*p))), mode):
        for i, allowed in atomic(left, right):
            row[i] = "".join(x for x in row[i] if x in allowed)
            require(row[i], "empty domain at " + reason)
    return tuple(row)


def nearest(row):
    """Minimize motion from the original HR schedule at each position."""
    ref = "HR" * (len(row)//2)
    return "".join(min(xs, key=lambda x: abs(CHAIN.index(x)-CHAIN.index(old)))
                   for xs, old in zip(row, ref))


def check(word, mode="orbit"):
    """Direct inclusion replay, without slots or constraint propagation."""
    def le(s, t):
        if s == t or s == "R" or t == "H":
            return True
        if s in BOUNDS:
            return le(BOUNDS[s], t)
        if isinstance(s, tuple) and isinstance(t, tuple):
            return le(t[0], s[0]) and le(s[1], t[1])
        return (isinstance(s, str) and isinstance(t, str) and
                s in CHAIN and t in CHAIN and CHAIN.index(s) <= CHAIN.index(t))

    require(isinstance(word, str) and set(word) <= set(CHAIN), "letters")
    return [reason for reason, l, r in goals(word, mode) if not le(l, r)]


def boundary():
    """Report 448. Replay z y = r (r Omega), with free variable r."""
    from focus49 import DELTA, OMEGA, redex, trace
    from relay49 import contract
    from verify_61 import app, closed, encode, parse

    # k = lambda b c. delta, z = lambda u. r (u r k)
    # y = lambda a w. a (w r r delta)
    k = ((DELTA,),)
    z = ((2, app(1, 2, k)),)
    y = ((app(2, app(1, 3, 3, DELTA)),),)
    for t in (z, y):
        require(closed((t,)) and parse(encode((t,))) == (t,), "open term")
        require(redex(t) is None, "normal input")
    term = z, y
    paths = trace(term)
    require(paths is not None, "separation")
    for path in paths:
        term = contract(term, path)
    require(term == (1, (1, OMEGA)), "two rigid heads")
    return encode((z,)), encode((y,)), paths


def certificate(p):
    pred, = solutions(2)
    domains = synthesize(p)
    word = nearest(domains)
    require(not check(word), "inferred schedule")
    return {"m": 2*p+2, "wiring": pred, "observation": "M -> " + word[0],
            "word": word, "distance": distance(word),
            "count": prod(map(len, domains))}


def exhaustive(p=3):
    require(p in (3, 4), "small exhaustive control")
    row = synthesize(p)
    hits = 0
    for letters in product(CHAIN, repeat=2*p):
        concrete = not check("".join(letters))
        require(concrete == all(x in xs for x, xs in zip(letters, row)), "replay")
        hits += concrete
    return hits


if __name__ == "__main__":
    for p in (3, 4, 11, 24):
        print(certificate(p))
    print("exhaustive hits", [exhaustive(p) for p in (3, 4)])
    print("strict inclusion", boundary())
    print("old schedule", check("HRLO"+"HR"*9))
    print("rigid guard", nearest(synthesize(11, "rigid")))
