"""Residue-indexed call grammars with constant captures. See report 522."""
from functools import cache

import alternate516
import demand517
from negative42 import free
from screen37 import simplify
from symbolic import I, lam

TAIL = 12


class Limit(Exception):
    pass


@cache
def powers(m):
    """Choose exponents >= TAIL, checking periodicity for all bases."""
    if m not in (2, 4, 6, 8, 12, 18, 20, 24, 42, 60):
        raise ValueError("unsupported modulus")
    rows = []
    for b in range(m):
        if pow(b, TAIL, m) != pow(b, TAIL + m, m):
            raise ValueError("exponentiation unstable")
        rows.append(tuple(pow(b, TAIL + (i - TAIL) % m, m) for i in range(m)))
    return tuple(rows)


def search(t, residue, m=2, *, budget=1200, eager=True):
    """One trial for n >= 12 congruent to residue modulo m."""
    table = powers(m)
    if not 0 <= residue < m or free(t):
        raise ValueError("expected closed term and valid residue")
    vals, ids, clean = [], {}, []
    active, goals, history = set(), set(), {}
    discovery = True

    def spend():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit

    def ref(*v):
        if v not in ids:
            ids[v] = len(vals)
            vals.append(v)
            if v[0] == "lam":
                clean.append(all(clean[i] for i in v[2]))
            elif v[0] in ("k", "power"):
                clean.append(clean[v[1]])
            else:
                clean.append(v[0] in ("number", "id", "unknown"))
        return ids[v]

    M = ref("number", residue)
    U, J, B = ref("unknown"), ref("id"), ref("bot")
    F, X, BAD = ref("f"), ref("x"), ref("wrong")

    def read(b, env):
        spend()
        if type(b) == int:
            return env[b]
        if b == I:
            return J
        if lam(b):
            if eager and 0 not in free(b[0]):
                return ref("k", read(b[0], (U,) + env))
            live = free(b)
            return ref("lam", b[0], tuple(v if i in live else U for i, v in enumerate(env)))
        return act(read(b[0], env), read(b[1], env))

    def iterate(f, seed, r):
        seen = []
        x = seed
        for i in range(TAIL + 1):
            if x in seen:
                j = seen.index(x)
                period = i - j
                if m % period == 0:
                    return seen[j + (r - j) % period]
                break
            if i < TAIL:
                seen.append(x)
                x = act(f, x)
        # Keep a suffix even if the rest of the orbit escaped.
        x = U
        for _ in range(3):
            x = act(f, x)
        return x

    def act(a, b, force=False):
        spend()
        v, w = vals[a], vals[b]
        if a in (U, B):
            return a
        if a == J:
            return b
        if v[0] == "k":
            return v[1]
        if a == F:
            return ref("chain", b)
        if a in (X, BAD) or v[0] == "chain":
            return BAD
        if v[0] == "number":
            if w[0] == "number":
                return ref("number", table[w[1]][v[1]])
            if w[0] == "power":
                return ref("power", w[1], v[1] * w[2] % m)
            if w[0] in ("k", "id"):
                return b
            return ref("power", b, v[1])

        key = a, b
        if not force:
            if key in goals:
                return B
            if key in active:
                if discovery and clean[a] and clean[b]:
                    goals.add(key)
                    return B
                return U
            if key in history:
                return history[key]

        active.add(key)
        try:
            if v[0] == "lam":
                x = read(v[1], (b,) + v[2])
            else:
                assert v[0] == "power"
                x = iterate(v[1], b, v[2])
            if not force:
                history[key] = x
            return x
        finally:
            active.remove(key)

    def evaluate():
        v = act(read(t, ()), M)
        if v == B:
            return "D"
        if vals[v][0] == "number":
            return "N"
        if vals[v][0] in ("k", "id"):
            return "K"
        z = act(act(v, F), X)
        while vals[z][0] == "chain":
            z = vals[z][1]
        if z not in (U, X):
            return "S"
        for _ in range(3):
            v = act(v, M)
            if v == B or vals[v][0] in ("number", "k", "id"):
                return "P"

    try:
        initial = evaluate()
        if not initial or not goals:
            return initial
        discovery = False
        while goals:
            history.clear()
            ok = {k for k in goals if act(*k, force=True) == B}
            if ok == goals:
                break
            goals = ok
        history.clear()
        return evaluate()
    except (Limit, RecursionError):
        return None


def prove(b, *, baseline=False, eager=True, moduli=(2, 6, 4, 12, 8, 20, 42), fallback=True):
    """Baseline combines 516 and 517 per parity. All policies bound hits from 16."""
    if free(b):
        raise ValueError("closed sources only")
    terms = tuple(dict.fromkeys((b, simplify(b))))

    def branch(p):
        if not baseline:
            for m in moduli:
                powers(m)
                for t in terms:
                    answers = []
                    for r in range(p, m, 2):
                        v = search(t, r, m, eager=eager)
                        if not v:
                            break
                        answers.append(v)
                    else:
                        return str(m) + "".join(answers)
        if baseline or fallback:
            for t in terms:
                if alternate516.search(t, p):
                    return "A"
                for d in (0, 1, 2):
                    if demand517.search(t, p, d=d):
                        return "B" + str(d)

    if (even := branch(0)) and (odd := branch(1)):
        return even + "-" + odd


if __name__ == "__main__":
    import csv
    import sys
    from collections import Counter
    import blc

    for n in map(int, sys.argv[1:] or [38]):
        stats = Counter()
        with open(f"results/round514/after520-{n}.csv") as stream:
            for row in csv.DictReader(stream):
                b = blc.parse(row["program"])
                if z := prove(b):
                    stats["full"] += 1
                    letters = {i for i in z if i.isalpha()}
                    stats["mixed"] += {"N", "D"} <= letters
                    stats["only_ND"] += letters == {"N", "D"}
                    stats["all_N"] += letters == {"N"}
                    stats["all_D"] += letters == {"D"}
                    for feature, opts in (
                        ("baseline", dict(baseline=True)),
                        ("parity", dict(moduli=(2,))),
                        ("lazy", dict(eager=False)),
                        ("alone", dict(fallback=False)),
                    ):
                        stats[feature] += bool(prove(b, **opts))
                    if n == 38:
                        print(row["rank"], z, row["term"])
        print(n, stats, flush=True)
