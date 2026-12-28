"""Two recurrent head patterns and their automatic entrance test. Report 415."""
import csv
from pathlib import Path
import sys
from typing import NamedTuple

from relay49 import contract, k, lam, lift, pair, spine
from verify_61 import app, encode, parse, require

ROOT = Path(__file__).resolve().parent
F = ((app(2, 1, (app(3, (2,), 2),)),),)


def B(t):
    return ((1, lift(t)),)


def J(t):
    return ((1, k((1, lift(t)))),)


T = J(F)
P0 = J(T)


def G(d):
    # d is in the scope of a and b. The inner K adds a fresh binder.
    return ((app(2, 1, app(2, k(d), k(1))),),)


def tree(d, depth=0):
    # D ::= a | b | D (K D)
    if type(d) == int:
        return d in (depth+1, depth+2)
    return pair(d) and lam(d[1]) and tree(d[0], depth) and tree(d[1][0], depth+1)


def operator(t):
    if not (lam(t) and lam(t[0])):
        return False
    s = spine(t[0][0])
    if len(s) != 3 or s[:2] != (2, 1):
        return False
    v = spine(s[2])
    return len(v) == 3 and v[0] == 2 and lam(v[1]) and tree(v[1][0], 1) and v[2] == k(1)


def b_index(t):
    i = 0
    while lam(t) and pair(t[0]) and t[0][0] == 1 and t != P0:
        t = t[0][1]
        i += 1
    return i if t == P0 else None  # The entire tower is closed.


def p_index(g, t):
    i = 0
    while pair(t) and t[0] == g and lam(t[1]):
        t = t[1][0]
        i += 1
    return i if t == g else None


class Witness(NamedTuple):
    family: str
    i: int
    j: int
    actions: str  # h contracts a head redex. l enters a lambda body.

    @property
    def head(self):
        return "halt" if "l" in self.actions else "diverge"


def scan(bits, fuel=32):
    """A witness excludes a full normal form. No conclusion on failure."""
    t = parse(bits)
    actions = ""
    for _ in range(fuel+1):
        if len(encode(t)) > 2000:
            return
        f, *args = spine(t)
        if len(args) >= 2:
            a, b = args[:2]
            if f == F:
                if a == b == F:
                    return Witness("seed-F", 0, 2, actions)
                i, j = b_index(a), b_index(b)
                if i is not None and j is not None and j >= i+2:
                    return Witness("F", i, j, actions)
            if operator(f):
                i, j = p_index(f, a), p_index(f, b)
                if i is not None and j is not None:
                    return Witness("G", i, j, actions)
        if not lam(f):
            return
        if not args:
            actions += "l"
            t = f[0]
        else:
            actions += "h"
            t = contract(t, (0,)*(len(args)-1))


def reduce(t, path, count):
    """Contract count head redexes at the indicated subterm."""
    for _ in range(count):
        u = t
        for direction in path:
            u = u[direction]
        n = len(spine(u))-2
        require(n >= 0, "missing head")
        t = contract(t, path + (0,)*n)
    return t


def check_F():
    # Check the three laws on fresh variables by direct beta reduction.
    x, y = 1, 2
    for a, target, n in [(F, J(y), 3), (J(x), B(y), 2), (B(x), B(y), 2)]:
        t = reduce(app(F, a, y), (), 2)
        t = reduce(t, (1, 0), n)
        if a == F:
            t = reduce(t, (1, 0, 1, 0), 1)
        require(t == app(a, y, target), "F relay")
    t = reduce(app(F, k(x), y), (), 3)
    require(reduce(t, (1, 0), 1) == app(x, k(app(x, y))), "F constant")
    # Replay the entire entrance to F P0 P2, allowing a suffix.
    t = app(F, F, F)
    for n in (3, 3, 2):
        t = reduce(t, (), 2)
        t = reduce(t, (1, 0), n)
        if n == 3:
            t = reduce(t, (1, 0, 1, 0), 1)
    require(t == app(T, P0, B(P0)), "first T")
    t = reduce(t, (), 4)
    require(t == app(F, k(app(F, T)), B(P0)), "first K")
    t = reduce(t, (), 3)
    t = reduce(t, (1, 0), 1)
    v = k(app(F, T, B(P0)))
    require(t == app(F, T, v), "second K")
    t = reduce(t, (), 2)
    t = reduce(t, (1, 0), 2)
    t = reduce(t, (), 2)
    require(t == app(F, T, B(P0), B(v)), "discard delay")
    t = reduce(t, (), 2)
    t = reduce(t, (0, 1, 0), 2)
    t = reduce(t, (), 4)
    require(t == app(F, P0, B(B(P0)), B(v)), "entrance")
    # The two recurrence identities on arbitrary placeholders.
    require(reduce(app(B(x), B(y)), (), 2) == app(x, y), "cancel B")
    require(reduce(app(P0, B(B(y))), (), 8) == app(F, y), "cancel J")


def check_G():
    for d in (1, 2, app(1, k(2)), app(app(2, k(1)), k(app(1, k(1))))):
        g = G(d)
        require(operator(g), "operator grammar")
        t = reduce(app(g, k(1), 2), (), 3)
        require(reduce(t, (1,), 1) == app(1, app(1, k(2))), "square")
        require(reduce(reduce(app(g, k(k(1))), (), 1), (0,), 2) == k(1), "padding")
        w = [g]
        for _ in range(6):
            w.append(app(g, k(w[-1])))
        for i, a in enumerate(w):
            for j, b in enumerate(w):
                result = scan(encode(app(g, a, b)))
                require(result == Witness("G", i, j, ""), "recognition")
    require(not operator(G(app(2, (1,)))), "capture")


def check():
    check_F()
    check_G()
    require(scan(encode(app(F, P0, B(B(P0))))) == Witness("F", 0, 2, ""), "seed")
    require(scan(encode(app((F,), app(F, F, F)))) is None, "erasure")
    with (ROOT / "results/open49.tsv").open() as stream:
        solved = {}
        for r in csv.DictReader(stream, delimiter="\t"):
            if r["family"] == "feedback49" and (w := scan(r["blc"])):
                solved[int(r["probe"])] = w
    require(set(solved) == {4, 109, 110, 125, 126, 196, 197}, "roster")
    for row, w in solved.items():
        print(row, w.family, w.actions, w.head)
    return solved


def panel(lambweh):
    for n in range(45, 51):
        with (lambweh / f"results/halting/remaining{n}.csv").open() as stream:
            for r in csv.DictReader(stream):
                if w := scan(r["input"]):
                    require(r["head"] in ("unknown", w.head), "head conflict")
                    require(r["full"] != "halt", "full conflict")
                    print(n, r["input"], r["head"], r["full"], *w)


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    check()
    if len(sys.argv) > 1:
        panel(Path(sys.argv[1]))
