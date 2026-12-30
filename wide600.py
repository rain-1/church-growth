"""Guarded map calls and exact 36-bit comparisons. Report 600."""
import csv
from collections import Counter
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import D, app, lam

ROOT = Path(__file__).parent / "results/round597"
LOW, MID, CROSS = "below-L", "below-B", "cross-B"


def data(t, arity=0, depth=0):
    """Pure data code. a may only occur as a call with arity arguments.

    At depth zero the available variables are the arity operands, then
    the preceding map a and input m. With arity zero only m is available.
    """
    if type(t) is int:
        return (depth <= t < depth + arity or
                t == depth + (arity + 1 if arity else 0))
    if app(t):
        if data(t[0], arity, depth) and data(t[1], arity, depth):
            return True
        if not arity:
            return False
        for _ in range(arity):
            if not app(t) or not data(t[1], arity, depth):
                return False
            t = t[0]
        return t == depth + arity
    if not lam(t):
        return False
    # A constant wrapper or an appender with any number of children.
    u = t[0]
    if data(u, arity, depth+1):
        return True
    while app(u):
        if not data(u[1], arity, depth+1):
            return False
        u = u[0]
    return u == 0


def guarded(top):
    """Recognize nonempty numerical clocks applied to a step of some arity."""
    if not (app(top) and homogeneous(top[0])):
        return
    step = top[1]
    while app(step) and homogeneous(step[0]):
        step = step[1]
    if lam(step):
        body = step[0]
        r = 0
        while lam(body):
            body = body[0]
            r += 1
            if data(body, r):
                return r


def calls(t):
    """Return a guarded arity giving a below-L bound, or None."""
    if not lam(t):
        return
    head = t[0]
    while app(head):
        top, seed = head
        if data(seed) and (r := guarded(top)):
            return r
        # A separate numerical clock can supply many identical data operands.
        if (app(top) and homogeneous(top[0]) and lam(top[1]) and
                app(top[1][0]) and top[1][0][0] == 0 and
                data(top[1][0][1], depth=1)):
            # Q (λx.x V) (P T) = P T V followed by q-1 copies of V.
            if r := guarded(seed):
                return r
        if not data(seed):
            return
        head = top


def requested(step):
    """Recognize S a b = b a v1 ... vr, r>0, data vi depending only on b."""
    if not (lam(step) and lam(step[0])):
        return False
    body = step[0][0]
    while app(body) and data(body[1]):
        body = body[0]
        if body == (0, 1):
            return True
    return False


def bounded(t):
    # S S M starts with M S v1(M) ... vr(M).
    if app(t) and t[0] == D:
        return requested(t[1])
    if lam(t):
        body = t[0]
        while app(body) and data(body[1]):
            body = body[0]
            if app(body) and body[0] == 0 and requested(body[1]):
                return True
    return False


# Exact syntax for hand lemmas outside the guarded grammar.
BODIES = {
    5171364: r"\a.m (\b\c.c (b c)) (\b.a) m",
    7195295: r"D (\a.a (\b.m a (\c.b)))",
    7493433: r"m D (\a\b\c.c m b)",
    7553387: r"m (\a.a m) (\a\b.b (\c\d.d c))",
    7771620: r"m (\a.a m a) (\a\b.a b b)",
    8158951: r"m (\a\b.b a b) m (\a.a m)",
    8761854: r"m (\a.a (\b\c.c b m)) I",
    8761880: r"m (\a.a (\b\c.c m b)) I",
    9384016: r"m (\a.a m (\b\c.c (c b))) m",
    9386873: r"m (\a.a (a m) (\b\c.c b)) m",
    9528213: r"(\a.a m a) (\a\b.a b b) m",
    9528331: r"(\a.m a a) (\a\b.a b b) m",
    9566544: r"m (\a\b.a b b) (\a\b\c.b) m",
    9680516: r"m (\a\b.b (\c.c b) a) m m",
    9680738: r"m (\a\b.b (\c.a) b b) m m",
}
CASES = {named(r"\m." + body): rank for rank, body in BODIES.items()}


def prove(t):
    k = CASES.get(t)
    if k == 8761854:
        return CROSS
    if k is not None or calls(t):
        return LOW
    if bounded(t):
        return MID


def depth(cutoff):
    """Eventual L-depth of rank 8761854, in complete calls from cutoff."""
    if cutoff < 4:
        raise ValueError(cutoff)
    return 2*((cutoff-4)//6)


def check():
    def read(name):
        with (ROOT / (name + ".csv")).open() as f:
            return list(csv.DictReader(f))

    rows = read("open") + read("total36")
    found = {int(r["rank"]): r for r in rows if r["bits"] == "36" and
             (int(r["rank"]) < 10177271 or int(r["rank"]) in (10179538, 10182659))
             and r["bound"] in ("computable", "wide")}
    assert len(found) == 35 and set(BODIES) <= found.keys()
    for t, k in CASES.items():
        assert blc.encode(t) == found[k]["program"]
    verdicts = Counter()
    for k, row in sorted(found.items()):
        assert program(36, k) == row["program"]
        t = blc.parse(row["program"])
        verdicts[prove(t)] += 1
        print(k, prove(t), calls(t) or ("request" if bounded(t) else "lemma"))
    assert verdicts == {LOW: 31, MID: 3, CROSS: 1}
    for size in (36, 37):
        hits = [r["rank"] for r in read("open") if int(r["bits"]) == size and
                (calls(blc.parse(r["program"])) or bounded(blc.parse(r["program"])))]
        print(size, "automatic", hits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
