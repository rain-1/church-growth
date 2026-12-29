"""Report 437. Type-changing iteration on the actual 24-box comb.

The literal grid checks all inner and outer calls at small K. The second
check verifies the local inclusion lemmas on bounded symbolic indices.
Neither materializes the grid at K = 2**24.
"""
from dataclasses import dataclass

from ladder49 import O, le, push, source
from verify_61 import require

D = (O,)*6


def V(q):
    return q, D


def Q(q):
    return V(q), q, D


def previous(q):
    # The penultimate column has lower bound Q(O) at the left boundary.
    return Q(O) if q == O else q


def H(q):
    if q == O:
        return V(O)
    _, prev, _ = q
    return q, V(prev), previous(prev), D


def state(q):
    return H(q), previous(q), D


@dataclass(frozen=True)
class Schedule:
    slope: int = 1
    offset: int = 1
    main: int = 1
    corner: int = 2


def grid(k, schedule=Schedule(), *, extra=False):
    """Literal interval propagation. Stop immediately on a failed premise."""
    require(k >= 4, "short grid")
    levels = [O]
    for _ in range(k+int(extra)):
        levels.append(Q(levels[-1]))

    def run(rank, a, b, coords):
        require(le(b, a), "input cannot be repeated")
        if rank == 1:
            # One batch of K copies of x1. The input pair is equal here.
            require(a == b and len(b) <= 6, "padding input")
            require(le((O,)*(2*k)+b, D), "drop extra padding")
            return O, D
        i = coords[0]
        if rank == 4:
            v = Q(levels[i])
        else:
            j = coords[1]
            index = max(0, i+schedule.slope*(j-k)+schedule.offset)
            require(index < len(levels), "outside schedule")
            q = levels[index]
            if rank == 3:
                v = V(q)
            else:
                h = coords[2]
                if h == k-schedule.main:
                    v = q
                elif h == k-schedule.corner and j == 0:
                    v = levels[i]
                else:
                    v = O
        left = right = p = push(v, a)
        for h in range(1 if rank == 2 else k):
            left, right = run(rank-1, left, right, coords+(h,))
        dom = push(right, left)
        cod = push(p, push(v, b))
        require(le(cod, dom), f"nonrepeatable output {coords}")
        return dom, cod

    for i in range(k+int(extra)):
        t = state(levels[i])
        new = state(levels[i+1])
        dom, cod = run(4, t, t, (i,))
        require(le(cod, new) and le(new, dom), "change of carrier")
    return len(levels)-1


@dataclass(frozen=True)
class Symbol:
    name: str
    width: int


def width(t):
    return t.width if isinstance(t, Symbol) else len(t)


def below(s, t):
    """Sufficient structural comparison. Symbols range over bounded lengths."""
    if s == t or t == O or (s == D and width(t) <= len(D)):
        return True
    if isinstance(s, Symbol) or isinstance(t, Symbol):
        return False
    return len(s) >= len(t) and all(below(y, x) for x, y in zip(s, t))


def local():
    # Every p in an x2 call has length <= 6. The first call may have
    # a different incoming domain. The others have domain [D].
    require(below(D, Symbol("p", 6)), "x2")
    for q in (O, Q(Symbol("prev", 3))):
        endpoints(q)


def endpoints(q):
    z = (V(O), O, V(q), q, V(O))  # first five entries at j=0
    start = push(V(O), push(Q(q), state(q)))
    require(below(z, start) and below(z, Q(O)), "first column")
    # At later columns zprev <= q follows from the schedule. Replacing
    # zprev by q inside r = [V(q), zprev, D] makes r smaller.
    z = (V(q), q, V(O), O, V(O))
    require(below(z, Q(q)), "later columns")
    require(below(D, V(q)), "x3 pairing")
    # B is the final x3 batch result. The four leading entries are
    # bounded BELOW by these entries. All the older entries are immaterial.
    first_four = (Q(q), V(q), previous(q), D)
    p = push(Q(q), state(q))
    require(below(first_four, p), "last inner application")
    require(below(first_four, H(Q(q))), "new input endpoint")
    require(below(H(Q(q)), p), "new output endpoint")
    require(below(D, H(q)) and below(D, q), "x4 pairing")
    require(below(push(p, push(Q(q), state(q))), state(Q(q))), "change")
    # The final x2 batch's z is bounded above by Q(q), so replacing
    # it by Q(q) in the domain only shrinks that domain.
    require(below(state(Q(q)), (first_four, Q(q), D)), "change domain")


def discover(k):
    """Finite schedule search for a prescribed family. No unbounded claim."""
    from itertools import product
    for slope, offset, main, corner in product(range(3), range(3), range(1, 4), range(4)):
        guess = Schedule(slope, offset, main, corner)
        try:
            grid(k, guess)
        except ValueError:
            continue
        yield guess


if __name__ == "__main__":
    source()
    local()
    print('schedules at 4', list(discover(4)))
    for k in (4, 5, 6, 8, 16, 24):
        print("literal K", k, "transitions", grid(k))
    print("symbolic local inequalities OK, K =", 2**24)
