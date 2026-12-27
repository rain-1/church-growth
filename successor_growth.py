"""Successor rows by iterating a closed Church program. See note 318."""
import argparse
from dataclasses import dataclass
from math import inf

import blc
from diagonals import TreeClock
import epsilon
import omega47
import omega_ladder
from symbolic import app, lam
from tromp_ladder import tree


def wrap(f, factors=(0,)):
    """lambda m. [Q1 (... (Qk f))] m. The closed leaf f needs no shift."""
    factors = tuple(factors)
    if not factors or any(tree(t) is None for t in factors):
        raise ValueError("nonempty list of input trees required")
    if not lam(f) or blc.parse(blc.encode(f)) != f:
        raise ValueError("closed abstraction required")
    for t in reversed(factors):
        f = t, f
    return ((f, 0),)


@dataclass(frozen=True)
class Bound:
    height: int | float  # inf denotes epsilon_0
    successors: int
    sign: int  # against the matching row
    strict: bool
    base: tuple
    clocks: tuple = ()  # outermost first

    def describe(self):
        target = "epsilon_0" if self.height == inf else f"tau_{self.height}"
        if self.successors:
            target += f"+{self.successors}"
        relation = {-1: "below", 0: "equal to", 1: "above"}[self.sign]
        status = "strict" if self.strict else "I at zero"
        return f"{status}, eventually {relation} F[{target}](n)"


def recognize(t):
    if not lam(t):
        return None
    p = epsilon.recognize(t)
    if p and not p.forced:
        sign = 1 if p.clock.leaves > 1 else (0 if p.family == "exact" else -1)
        return Bound(inf, 0, sign, p.strict, t)
    p = omega_ladder.recognize(t)
    if p:
        return Bound(p.height, 0, p.compare(p.height, eventual=True), p.strict, t)
    p = omega47.recognize(t)
    if p:
        return Bound(2, 0, -1 if p.clock.leaves == 1 else 1, p.strict, t)
    if not app(t[0]) or t[0][1] != 0:
        return None
    body = t[0][0]
    q = None
    while app(body):
        a = tree(body[0])
        if a is None:
            return None
        q = a if q is None else TreeClock(q.leaves + a.leaves,
                q.accepts_zero and a.accepts_zero, ("*", q.index, a.index))
        body = body[1]
    if q is None:
        return None
    inner = recognize(body)
    if not inner:
        return None
    return Bound(inner.height, inner.successors+1,
                 inner.sign if q.leaves == 1 else 1,
                 inner.strict or not q.accepts_zero,
                 inner.base, (q,) + inner.clocks)


def compare(left, right, *, eventual=False):
    """Sign for eventual running maxima. None on insufficient separation."""
    a, b = recognize(left), recognize(right)
    if not a or not b or not (eventual or a.strict and b.strict):
        return None
    l, r = (a.height, a.successors), (b.height, b.successors)
    if l != r:
        return 1 if l > r else -1
    for x, y in zip(a.clocks, b.clocks, strict=True):
        order = x.compare(y)
        if order:
            return order
    if a.base == b.base:
        return 0
    s, t = recognize(a.base).sign, recognize(b.base).sign
    if s != t:
        return 1 if s > t else -1
    if s == 0:
        return 0
    return None


def examples():
    for seed in (omega_ladder.program(2), omega_ladder.program(3), epsilon.program("copy")):
        yield wrap(seed)
        yield wrap(seed, (0, 0))
        yield wrap(seed, ((0, 0),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", nargs=2, metavar=("LEFT", "RIGHT"))
    parser.add_argument("--eventual", action="store_true", help="permit identity at zero")
    parser.add_argument("terms", nargs="*")
    args = parser.parse_args()
    if args.compare:
        sign = compare(*map(blc.parse, args.compare), eventual=args.eventual)
        print({1: "left wins", -1: "right wins", 0: "eventual tie", None: "unknown"}[sign])
    else:
        for bits in args.terms or map(blc.encode, examples()):
            p = recognize(blc.parse(bits))
            print(len(bits), bits, p.describe() if p else "unsupported")
