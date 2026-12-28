"""Finite checks for report 399. Run python3 -BO middle49.py.

Each equation is checked at the combinator level and replayed as closed
de Bruijn head contractions, optionally in an operand. The inductions
and nontermination proofs are in the report.
"""
import csv
from pathlib import Path
from verify_61 import M as TWO, app, closed, encode, parse, require, step

F, M, x, y = "F", "M", "x", "y"


def R(a):
    return "R", a


def power(f, k, a):
    for _ in range(k):
        a = f, a
    return a


def bodies():
    # The first column is the body of F, with R(x) a nested binder.
    # The second is the body of that binder in the context x,y.
    g = R(x)
    return {
        25: (app(x, M, g, x), (y, x)),
        26: (app(x, M, x, g), (x, y)),
        27: (app(x, g, M, (x, x)), x),
        28: (app(x, M, g), app(y, x, y)),
        29: (app(x, M, g), app(x, y, y)),
        30: (app(x, M, g), (y, (x, y))),
        31: (app(x, g, x), app(y, M, x)),
        32: (app(x, app(x, g, x), M), x),
        34: ((x, g), app(y, M, x, y)),
        35: ((x, g), app(x, M, y, y)),
        36: ((x, g), app(y, M, (x, y))),
        37: ((x, g), app(y, (y, M), x)),
        38: ((x, g), app(x, M, (y, y))),
        39: ((x, g), (y, app(y, M, x))),
        40: ((x, g), (y, app(x, M, y))),
        41: ((x, g), (x, app(y, M, y))),
        42: ((x, app(x, M, g)), (x, y)),
        43: ((x, app(x, g, x)), (x, M)),
        44: ((x, app(x, g, (x, M))), x),
        45: ((x, (x, g)), app(y, M, x)),
    }


def replace(t, env):
    if isinstance(t, str):
        return env.get(t, t)
    return tuple(replace(a, env) for a in t)


class Machine:
    def __init__(self, t, f, g):
        self.f, self.g = f, g
        inner = (replace(g, {x: 2, y: 1, M: TWO}),)
        self.literal = (self.expand(f, inner),)
        src = ((((1, 1),), self.literal),)
        require(t == src and step(src[0]) == (self.literal, self.literal), "source")
        self.checked = 0

    def expand(self, t, inner=None):
        if t == M:
            return TWO
        if t == F:
            return self.literal
        if isinstance(t, str):
            # In finite beta replays, instantiate the opaque operands
            # by closed test arguments. The symbolic checks keep them opaque.
            return 1 if inner is not None else (1,) if t == "u" else ((1, 1),)
        a, b = t
        if a == "R":
            if inner is not None:
                require(b == x, "malformed nested abstraction")
                return inner
            return (replace(self.g, {x: self.expand(b), y: 1, M: TWO}),)
        return self.expand(a, inner), self.expand(b, inner)

    def head(self, t):
        a, b = t
        if a == F:
            return replace(self.f, {x: b}), 1
        require(isinstance(a, tuple), "stuck head")
        if a[0] == "R":
            return replace(self.g, {x: a[1], y: b}), 1
        if a[0] == M:
            return power(a[1], 2, b), 2
        v, k = self.head(a)
        return (v, b), k

    def contract(self, t, path):
        if path:
            a, b = t
            if path[0] == "L":
                return self.contract(a, path[1:]), b
            require(path[0] == "R", "unknown position")
            return a, self.contract(b, path[1:])
        u, k = self.head(t)
        concrete = self.expand(t)
        require(closed(concrete), "open launch")
        for _ in range(k):
            concrete = step(concrete)
        require(concrete == self.expand(u), "concrete contraction")
        return u

    def eq(self, initial, target, script=1):
        # A number counts head contractions of macros. A string is a
        # path to a subterm, from which to take one macro head contraction.
        if isinstance(script, int):
            script = [script]
        t = initial
        for action in script:
            if isinstance(action, int):
                for _ in range(action):
                    t = self.contract(t, "")
            else:
                t = self.contract(t, action)
        require(t == target, f"{initial} yielded {t}, expected {target}")
        self.checked += 1


def check(i, t):
    m = Machine(t, *bodies()[i])
    eq = m.eq
    # M M u v => u(u(u(u v))) by head contractions and one
    # contraction in the remaining second pair.
    def four(path=""):
        return [path, path, path, path+"RR"]

    eight = [1] + four() + four("RRRR")
    sixteen = [1] + four() + sum((four("R" * (4*i)) for i in range(4)), [])
    u, v = "u", "v"
    H, U, V = R(M), R(F), R(R(F))
    if 34 <= i <= 41:
        eq((F, F), (F, U))
        eq((F, U), (U, V))
        eq((F, M), (M, H))
    if i == 25:
        eq((F, F), app(F, M, U, F))
        eq((F, M), power(H, 4, M), [1] + four())
    elif i in {26, 42}:
        eq((R(u), v), (u, v))
        require(m.g == (x, y), "eta form")
        old = app(x, M, x, x) if i == 26 else (x, app(x, M, x))
        eta = lambda t: x if t == R(x) else tuple(map(eta, t)) if isinstance(t, tuple) else t
        require(eta(m.f) == old, "eta reduct")
        require(m.f == (app(x, M, x, R(x)) if i == 26 else (x, app(x, M, R(x)))),
                "unexpected eta position")
    elif i == 27:
        eq((F, F), app(F, M, F, M, (F, F)), [3, "LLR"])
        eq((F, M), (M, (M, M)), 3)
    elif i in {28, 29, 30}:
        eq((F, F), app(F, M, U))
        eq(app(F, M, u), power(H, 4, u), [1] + four())
        if i == 28:
            eq((H, U), app(F, (F, M), U), 3)
            eq((R(u), U), app(u, F, u, U), 2)
            eq((H, F), power(H, 4, F), [2] + four())
        elif i == 29:
            eq((H, U), (U, (U, U)), 2)
            eq((U, U), app(U, M, V, U), 2)
            eq((V, U), app(U, U, U))
        else:
            eq((H, U), power(U, 2, (F, (M, U))), 3)
            eq(app(M, U, M), (U, (M, (F, M))), [1, "R"])
    elif i == 31:
        eq((F, U), (power(U, 4, F), U), [3] + four('L'))
        eq((F, M), power(H, 2, M), 2)
        eq((U, u), app(u, M, F))
    elif i in {32, 43}:
        tail = [M] if i == 32 else []
        eq((F, F), app(F, app(F, U, F), *tail))
        eq((F, U), (F, M), 2)
        eq((F, R(u)), (u, M), 2)
        eq((F, M), app(M, M, M) if i == 32 else (M, (M, M)),
           [1, "LR", "LR"] if i == 32 else [1, "R", "R"])
    elif i == 34:
        eq((R(u), v), app(v, M, u, v))
    elif i == 35:
        eq((U, V), app(H, (H, V), V), 3)
        eq((H, u), power(u, 4, u), [1] + four())
        eq((U, M), app(F, M, M, M))
    elif i == 36:
        eq((R(u), v), app(v, M, (u, v)))
        eq(app(R(u), M, v), power((u, M), 4, v), [1] + four())
    elif i == 37:
        eq((U, V), app(V, (V, M), F))
        eq(app(R(u), M, v), power(u, 16, v), [1] + sixteen)
        eq((V, v), app(v, (v, M), U))
    elif i == 38:
        eq((U, V), power(H, 2, (V, V)), 3)
        eq((U, M), app(F, M, (M, M)))
        eq(app(H, u, v), power((u, u), 4, v), [1] + four())
    elif i == 39:
        eq((U, V), (V, app(V, M, F)))
        eq(app(R(u), M, v), power(u, 8, v), [1] + eight)
        eq((F, R(u)), (R(R(u)), power(R(u), 8, u)), [2, "R"] + ["R" if p == 1 else "R"+p for p in eight])
        eq((H, F), (F, app(F, M, M)))
    elif i == 40:
        eq((U, V), (V, power(H, 2, V)), [1, "R", "R"])
        eq((U, M), (M, app(F, M, M)))
    elif i == 41:
        b = lambda a: app(a, M, a)
        eq((U, V), (F, b(V)))
        eq((V, M), (F, b(b(M))), 2)
    elif i == 44:
        eq((F, U), F, 2)
        eq((F, F), power(F, 3, M), [1, "RL", "RL"])
        require(4**4 == 256 and 256**256 == 2**2048, "answer")
    elif i == 45:
        eq((F, R(u)), power(R(u), 5, u), [1, "R", "R"] + four("R"))
        eq(app(F, M, u), power(H, 4, u), [3, "RR"])
        eq((U, F), app(F, M, F))
    else:
        raise ValueError(f"unhandled row {i}")
    return m.checked


def main():
    with (Path(__file__).parent / "results/residual49.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    inputs = {i: row["blc"] for i, row in enumerate(rows, 1)
              if 25 <= i <= 45 and row["status"] == "open" and row["blc"] == row["representative"]}
    require(inputs.keys() == bodies().keys(), "changed roster")
    print("row", "full", "equations", "blc", sep="\t")
    for i, code in inputs.items():
        t = parse(code)
        require(len(code) == 49 and encode(t) == code, "BLC")
        verdict = "5*2^2048+8" if i == 44 else "diverges"
        print(i, verdict, check(i, t), code, sep="\t")


if __name__ == "__main__":
    main()
