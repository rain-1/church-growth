"""Finite Schütte symbols with recursively computed positions. Report 345.

Ordinals are tuples of canonical atoms in nonincreasing order. Concatenate
only aligned sums. An atom stores a base level, a sparse decreasing list
of (positive position, positive entry), and the entry at position zero.
The public constructors expect canonical arguments.
"""
from functools import lru_cache
from typing import NamedTuple


class Atom(NamedTuple):
    level: int
    slots: tuple
    tail: tuple


ZERO = ()
ONE = (Atom(0, (), ZERO),)


def successor(a):
    return a[-1:] == ONE


def support(u):
    for p, a in u.slots:
        yield p
        yield a
    yield u.tail


def lexical(u, v):
    """Same level, compare at the highest differing position."""
    for (p, a), (q, b) in zip(u.slots, v.slots):
        c = compare(p, q) or compare(a, b)
        if c:
            return c
    if len(u.slots) != len(v.slots):
        return 1 if len(u.slots) > len(v.slots) else -1
    return compare(u.tail, v.tail)


@lru_cache(maxsize=16384)
def compare(a, b):
    """Compare two canonical sums using the supporting ordinals."""
    for u, v in zip(a, b):
        if u == v:
            continue
        if u.level != v.level:
            s = 1 if u.level > v.level else -1
        else:
            s = lexical(u, v)
        small, big = (u, v) if s < 0 else (v, u)
        return s if all(compare(t, (big,)) < 0 for t in support(small)) else -s
    return (len(a) > len(b)) - (len(a) < len(b))


def fixed(level, t):
    """Is t a fixed point of the position diagonal at this level?"""
    return len(t) == 1 and t[0].level > level


def symbol(level, slots=(), tail=ZERO):
    """Evaluate one constructor. Drop zero entries and absorb fixed points."""
    if type(level) is not int or level < 0:
        raise ValueError("need a natural level")
    slots = tuple((p, a) for p, a in slots if a)
    if not slots and level:
        return theta(level - 1, tail)
    if slots:
        if not slots[-1][0] or any(compare(p[0], q[0]) <= 0
                                   for p, q in zip(slots, slots[1:])):
            raise ValueError("need decreasing positive positions")
        # A symbol with a single 1 can equal the position of that 1.
        if len(slots) == 1 and not tail and slots[0][1] == ONE and fixed(level, slots[0][0]):
            return slots[0][0]
    u = Atom(level, slots, tail)
    if slots or tail:
        last = tail or slots[-1][1]
        if len(last) == 1:
            v = last[0]
            below = level < v.level or (level == v.level and lexical(u, v) < 0)
            earlier = slots if tail else slots[:-1]
            if below and all(compare(a, last) < 0 for _, a in earlier) and (
                    not slots or compare(slots[0][0], last) < 0):
                return last
    return (u,)


def theta(level, position):
    """T_level(0)=1. Else place 1 at the requested position."""
    return symbol(level, ((position, ONE),)) if position else ONE


def landmark(level):
    """First fixed point of the base at level. L_0 = epsilon_0, L_1 = LV."""
    return theta(level, ONE)


OMEGA = symbol(0, tail=ONE)
SV = theta(0, OMEGA)
LV = landmark(1)


def step(a, x):
    """One predecessor / fundamental-sequence step per report 345."""
    if not a or x < 2:
        raise ValueError("need a nonempty sum and x >= 2")
    prefix = a[:-1]
    level, slots, b = a[-1]
    if b and not successor(b):
        return prefix + symbol(level, slots, step(b, x))
    if not slots:
        return prefix + (symbol(0, tail=b[:-1]) * x if b else ZERO)
    p, c = slots[-1]
    q = step(p, x + 1)
    lower = slots[:-1] + ((p, step(c, x)),)
    if b:
        seed = symbol(level, slots, b[:-1]) + ONE
    elif not successor(p) or (p == ONE and successor(c)):
        seed = ONE
    else:
        seed = ZERO
    turns = x if successor(c) and successor(p) else 1
    for _ in range(turns):
        if q:
            seed = symbol(level, lower + ((q, seed),))
        else:
            seed = symbol(level, lower, seed)
    return prefix + seed


def from_finite(a):
    """Translate a gamma_steps sum into level-zero sparse notation."""
    return sum((symbol(0, ((ONE * i, from_finite(v))
                            for i, v in zip(range(len(args)-1, 0, -1), args[:-1]) if v),
                       from_finite(args[-1])) for args in a), ZERO)


def show(a):
    if not a:
        return "0"
    if all((t,) == ONE for t in a):
        return str(len(a))

    def fmt(u):
        if (u,) == ONE:
            return "1"
        if not u.slots:
            return "w^(" + show(u.tail) + ")"
        pairs = [show(p) + "->" + show(b) for p, b in u.slots]
        if u.tail:
            pairs.append("0->" + show(u.tail))
        return f"V{u.level}[" + ", ".join(pairs) + "]"

    return " + ".join(map(fmt, a))
