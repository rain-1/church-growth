"""Discover a finite set of calls that force one another. See report 517."""
from negative42 import free
from screen37 import simplify
from symbolic import lam


class Limit(Exception):
    pass


def search(t, parity=0, budget=900, d=0, *, full=False):
    """Trial on n >= 10 with this parity, assuming d more arguments per goal."""
    fuel = budget

    def tick():
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit

    # Interned abstract values. Two occurrences need not have equal contents.
    values, lookup, clean = [], {}, []

    def ref(*v):
        if v not in lookup:
            lookup[v] = len(values)
            values.append(v)
            if v[0] == "lam":
                clean.append(all(clean[i] for i in v[2]))
            elif v[0] == "power":
                clean.append(clean[v[1]])
            else:
                clean.append(v[0] in ("num", "opaque"))
        return lookup[v]

    N = ref("num")
    U = ref("opaque")
    F = ref("f")
    X = ref("x")
    L = ref("unary")
    BAD = ref("wrong")
    BOT = ref("bot", 0)
    goal = ref("bot", d)
    candidates, goals, active = set(), set(), set()
    solved = {}
    replay = False

    def ev(t, e):
        tick()
        if type(t) == int:
            return e[t]
        if lam(t):
            live = free(t)
            v = tuple(x if i in live else U for i, x in enumerate(e))
            return ref("lam", t[0], v)
        a, b = t
        return act(ev(a, e), ev(b, e))

    def act(a, b, force=False):
        tick()
        v = values[a]
        k = v[0]
        if k == "bot":
            return ref("bot", max(0, v[1]-1))
        if full and a == F:
            return F
        if a == U:
            return U
        if a in (X, L, BAD) or k == "chain":
            return BAD
        if a == F:
            if b in (U, L):
                return L
            if b == X:
                return ref("chain", 1)
            if values[b][0] == "chain":
                length = values[b][1]
                return L if length >= 12 else ref("chain", length+1)
            return BAD
        if a == N:
            if b == N or values[b][0] == "power":
                return b
            return ref("power", b)

        key = a, b
        if not force:
            if key in goals:
                return goal
            if key in active:
                if not replay and clean[a] and clean[b]:
                    goals.add(key)
                    return goal
                return U
            if key in solved:
                if not replay and clean[a] and clean[b]:
                    candidates.add(key)
                return solved[key]

        # A forced root bypasses hypotheses and memoization. Both remaining
        # cases perform an actual head contraction of a known abstraction.
        active.add(key)
        try:
            if k == "lam":
                y = ev(v[1], (b,) + v[2])
            else:
                assert k == "power"
                op = v[1]
                x, seen = b, []
                y = U
                for i in range(10):
                    if x in seen:
                        j = seen.index(x)
                        p = i-j
                        if p in (1, 2):
                            y = seen[j + (parity-j) % p]
                        break
                    seen.append(x)
                    x = act(op, x)
                if y == U:
                    # At least three calls remain if we forget the prefix.
                    for _ in range(3):
                        y = act(op, y)
            if d and replay and values[y][0] == "lam":
                if values[b][0] == "bot" or k == "power":
                    probe = y
                    for _ in range(d):
                        probe = act(probe, U)
                    if probe == BOT:
                        y = goal
            if not force:
                solved[key] = y
            return y
        finally:
            active.remove(key)

    def evaluate():
        v = act(ev(t, ()), N)
        if full:
            for _ in range(10):
                if v == BOT:
                    return "head"
                v = act(v, F)
            return None
        q = act(v, F)
        z = act(q, X)
        if z == BOT:
            return "head"
        if z not in (U, L):
            return "shape"

    def demand(k):
        x = act(*k, force=True)
        for _ in range(d):
            x = act(x, U)
        return x == BOT

    try:
        try:
            answer = evaluate()
        except (Limit, RecursionError):
            if not d:
                raise
            answer = None
        if d:
            goals |= candidates
            fuel = budget*3
        elif not answer or not goals:
            return answer
        if not goals:
            return None

        # No discovery assumption enters the judgment without validation.
        replay = True
        while goals:
            solved.clear()
            ok = {k for k in goals if demand(k)}
            if ok == goals:
                break
            goals = ok
        solved.clear()
        if evaluate():
            return "cycle" if goals else "shape"
    except (Limit, RecursionError):
        return None


def prove(b, depths=(0, 1, 2)):
    """A label certifies scores <= 12 on n >= 10, including for erasing terms."""
    if free(b) or any(d not in (0, 1, 2) for d in depths):
        raise ValueError("expected closed program and supported demand depths")
    for x in dict.fromkeys((b, simplify(b))):
        for d in depths:
            a = search(x, d=d)
            if a and (v := search(x, 1, d=d)):
                return "cycle" + str(d) if "cycle" in (a, v) else "shape"


if __name__ == "__main__":
    import csv
    import sys
    from collections import Counter

    import blc

    for bit in (map(int, sys.argv[1:]) if sys.argv[1:] else [38]):
        stem = "after513-" if bit in (38, 41) else "open"
        count = Counter()
        with open(f"results/round507/{stem}{bit}.csv") as f:
            for row in csv.DictReader(f):
                b = blc.parse(row["program"])
                if z := prove(b):
                    count[z] += 1
                    if bit == 38:
                        print(row["rank"], z, row["term"])
        print(bit, count, flush=True)
