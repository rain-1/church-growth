"""Positive-input divergence by recurrent subterms modulo arbitrary powers, note 594."""
import csv
from pathlib import Path

import blc
import ranges
from atlas import numeral
from blocks_bound import named
from shortlist35 import literal, nf
from symbolic import lam

BODIES = {
    5465290: "m (a (m a) m)",
    5466604: "a m a D",
    5467527: "a (m (m a)) m",
    5467556: "m (a (m a)) m",
    5467567: "m (m a a) m",
    5467716: "m (m a) a m",
    5468343: "m a m m a",
    5534381: "m a m m",
}


def source(rank):
    return named(r"(\x.x (x x))" if rank == 5534381 else "D"), named(
        r"\m\a." + BODIES[rank])


def pair(t):
    return isinstance(t, tuple) and len(t) == 2


def power(x):
    return x,  # λz.x^[p] z, p>=1


def tower(x, y):
    return "T", x, y  # x^[p] y, p>=1


def instantiate(t, m, a):
    if t == named("D"):
        return "D"
    if pair(t):
        return tuple(instantiate(u, m, a) for u in t)
    if t not in (0, 1):
        raise ValueError("outside the applicative grammar")
    return m if t else a


def contains(t, sub):
    return t == sub or (pair(t) and any(contains(v, sub) for v in t))


def contractions(t, body):
    """Single root identities. Each uses at least one beta contraction."""
    if not pair(t):
        return
    x, y = t
    if pair(x) and x[0] == "H":
        yield instantiate(body, x[1], y)
    if x == "D":
        yield y, y


def shrink(t):
    if not pair(t):
        return t
    x, y = map(shrink, t)
    if x == "N":
        if y == "N" or (isinstance(y, tuple) and len(y) == 1):
            return y
        return power(y)
    if isinstance(x, tuple) and len(x) == 1:
        return tower(x[0], y)
    return x, y


def inside(t, body):
    if pair(t):
        x, y = t
        yield from contractions(t, body)
        for z in inside(x, body):
            yield z, y
        for z in inside(y, body):
            yield x, z


def moves(t, body):
    """Whole-expression transitions as (destination, guaranteed contraction)."""
    if not isinstance(t, tuple):
        return
    if len(t) == 1:
        yield t[0], False
        return
    if len(t) == 3:
        _, x, y = t
        yield (x, y), False  # innermost application
        return
    if not pair(t):
        return
    x, y = t
    yield x, False
    yield y, False
    # If H m a contains m a then H^[p] b a exposes H b a.
    if (isinstance(x, tuple) and len(x) == 3 and x[1] == "H"
            and contains(body, (1, 0))):
        yield (("H", x[2]), y), False

    for v in inside(t, body):
        yield shrink(v), True


def search(h, budget=16000):
    """Seek one path to a recurring call for (λx.x x) H applied to any C_n>0."""
    if not (lam(h) and lam(h[0])):
        raise ValueError("two binders required")
    body = h[0][0]
    instantiate(body, "m", "a")
    if not (contains(body, 0) and contains(body, 1)):
        raise ValueError("erasing operator")
    root = ("H", "H"), "N"
    queue, edges, back = [root], {}, {}
    for t in queue:
        if len(edges) >= budget:
            break
        edges[t] = set(moves(t, body))
        for v, _ in sorted(edges[t], key=repr):
            if v not in back and v != root and len(repr(v)) < 240:
                back[v] = t
                queue.append(v)
        # Any newly closed cycle contains this last expanded vertex.
        seen, todo = {(t, False)}, [(t, False)]
        for u, strict in todo:
            for v, step in edges.get(u, ()):
                key = v, strict or step
                if key == (t, True):
                    return len(edges)
                if key not in seen:
                    seen.add(key)
                    todo.append(key)


def check():
    table = Path(__file__).parent / "results/round488/open.csv"
    with table.open() as f:
        rows = {int(r["rank"]): r["program"] for r in csv.DictReader(f)
                if r["bits"] == "35"}
    for rank in BODIES:
        p = source(rank)
        assert blc.encode(p) == rows[rank] == ranges.program(35, rank)
        if rank not in (5467556, 5468343, 5534381):
            assert literal(nf((p, numeral(0)))) == (0 if rank == 5467567 else None)
        count = search(p[1], 3000) if rank != 5534381 else None
        assert bool(count) == (rank not in (5466604, 5468343, 5534381))
        print(rank, count or "hand argument")
    # H=C_1 or C_2 gives numerical outputs on positive inputs.
    for i in (1, 2):
        assert not search(numeral(i), 500)
    for h in (named(r"\m\a.m"), named(r"\m\a.a"), named("I")):
        try:
            search(h)
        except ValueError:
            continue
        raise AssertionError("accepted ill-shaped or erasing operator")


if __name__ == "__main__":
    check()
