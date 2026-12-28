"""Report 398. Finite source and beta checks for the low 49-bit residuals.

Run python3 -BO lower49.py. The unbounded inductions are handwritten.
"""
import csv
from pathlib import Path

from verify_61 import M, app, closed, encode, parse, require

LEDGER = Path(__file__).resolve().parent / "results/residual49.tsv"
DELTA = (app(1, 1),)
H = (app(1, M, 1),)
X = (app(1, (1, M), 1),)
J = (app(1, app(1, M, 1)),)
W = (app(1, (1, M), (1, 1)),)
Y = (app(1, (app(1, M, 2),)),)
Z = ((app(2, (app(1, M, 3),)),),)
TICKS = {
    9: ((app(1, M, 2, 1),),),
    10: ((app(1, 2, M, 1),),),
    11: ((app(2, M, 1, 1),),),
    12: ((app(2, 1, M, 1),),),
    13: ((app(1, M, (2, 1)),),),
}
SWAPS = {
    2: (app(1, 2, (1, (M, 1))),),
    3: (app(2, 1, (1, (M, 1))),),
}
DUPLICATE = {
    16: app(1, M, 2, 1),
    17: app(1, (1, M), 2),
    19: app(2, app(1, M, 1)),
}
NORMAL = frozenset([9, 10, 11, 12, 24])
DIVERGE = frozenset([2, 3, 6, 7, 13, 15, 16, 17, 18, 19, 20, 21, 23])
VERDICTS = {**dict.fromkeys(NORMAL, "below"), **dict.fromkeys(DIVERGE, "diverges")}


def sources():
    out = {n: (((DELTA, b),),) for n, b in SWAPS.items()}
    for n, tick in {**TICKS, 15: Y}.items():
        out[n] = (((app(1, 1, 1),), tick),)
    for n, b in DUPLICATE.items():
        out[n] = (((app(1, (b,)),), DELTA),)
    out[6] = (((app(1, 1, 1, (2,)),), H),)
    out[7] = (((app(1, (1, 1), (2,)),), H),)
    out[18] = (((app(1, ((1, 2),)),), X),)
    out[20] = (((app(1, ((2, 1),)),), J),)
    out[21] = (((app(1, (2,)),), W),)
    out[23] = (((app(1, (1, 1)),), Y),)
    out[24] = ((DELTA, Z),)
    return out


def lift(t, by, depth=0):
    if isinstance(t, int):
        return t + by if t > depth else t
    return tuple(lift(a, by, depth + (len(t) == 1)) for a in t)


def subst(t, arg, index=1):
    if isinstance(t, int):
        if t == index:
            return lift(arg, index - 1)
        return t - (t > index)
    return tuple(subst(a, arg, index + (len(t) == 1)) for a in t)


def head(t):
    f, a = t
    if isinstance(f, tuple) and len(f) == 1:
        return subst(f[0], a)
    return head(f), a


def reaches(t, goal, limit=20):
    for i in range(limit+1):
        if t == goal:
            return i
        t = head(t)
    raise ValueError("missed prefix")


def uses(t, index):
    if isinstance(t, int):
        return t == index
    return any(uses(a, index + (len(t) == 1)) for a in t)


def relevant(t):
    if isinstance(t, int):
        return True
    return (len(t) == 2 or uses(t[0], 1)) and all(map(relevant, t))


def times(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def E(x):
    return (app(1, M, lift(x, 1)),)


def normal(t):
    if isinstance(t, int):
        return True
    if len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1:
        return False
    return all(map(normal, t))


def readouts():
    # Build small instances of the four unshared normal-form recurrences.
    a, b = TICKS[9], 1
    for i in range(1, 21):
        a = (app(1, M, a, 1),)
        b = (app(1, lift(b, 1), M, 1),)
        c = (times(1, i, 1),)
        d = (app(2, 1, *([M, 1] * i)),)
        for t, n in [((a,), 35 + 28*i), (((b,),), 6 + 29*i),
                     ((c,), 6 + 4*i), (((d,),), 13 + 22*i)]:
            require(closed(t) and normal(t) and len(encode(t)) == n, "readout")
    result = (((((app(2, (app(1, M, 3),)),),),),),)
    require(closed(result) and normal(result) and len(encode(result)) == 43,
            "row 24 readout")


def check():
    src = sources()
    with LEDGER.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    selected = {i: rows[i-1]["blc"] for i in range(2, 25)
                if rows[i-1]["status"] == "open"
                and rows[i-1]["representative"] == rows[i-1]["blc"]}
    require(selected.keys() == src.keys() == VERDICTS.keys(), "changed frontier")
    for n, b in selected.items():
        require(len(b) == 49 and parse(b) == src[n] and encode(src[n]) == b, "source")
        if n in DIVERGE - {6, 7, 21}:
            core = src[n][0][0] if n in SWAPS else src[n][0]
            require(relevant(core), "unused binder in divergence core")

    for n, b in SWAPS.items():
        reaches(src[n][0][0], (b, b))
        for i in range(7):
            p = times(M, i, b)
            f = app(p, 1) if n == 2 else app(1, p)
            reaches((b, p), (f, (p, (M, p))))

    for n in (6, 7):
        seed = app(H, H, H) if n == 6 else app(H, (H, H))
        reaches(src[n][0], (seed, (H,)))
    reaches((H, H), app(M, M, M, H))
    loop = (H, (H,))
    require(head(head(loop)) == loop, "constant loop")

    for n, t in TICKS.items():
        reaches(src[n][0], app(t, t, t))
        target = {
            9: app(M, M, M, M, t, t),
            10: app(t, M, app(t, M, M), M, t),
            11: app(M, M, t, t, t),
            12: app(M, M, M, M, M, t),
            13: app(M, M, (t, M), (M, (t, t))),
        }[n]
        reaches(app(t, t, t), target)
    t = TICKS[10]
    reaches(app(t, M, M), app(M, M, M, M))
    t = TICKS[13]
    u = t, t
    for j in range(1, 8):
        g = times(u, j-1, M)
        reaches((u, g), app(g, M, (t, g)))
        reaches(app(t, g, 1), app(1, M, (g, 1)))
        power = (times(u, j, 1),)
        reaches((power, M), times(u, j, M))
        # M power gives the doubled power by two reductions under a binder.
        composed, = head((M, power))
        require(head((power, 1)) == times(u, j, 1), "inner pair")
        require(composed == (power, (power, 1)), "composition")
        require(head((power, times(u, j, 1))) == times(u, 2*j, 1), "doubling")

    for n, body in DUPLICATE.items():
        b = (subst(body, DELTA, 2),)
        reaches(src[n][0], (b, b))
        if n == 16:
            reaches((b, b), app(b, M, DELTA, b))
        elif n == 17:
            reaches((b, b), app(b, (b, M), DELTA))
        else:
            reaches((b, b), app(DELTA, app(b, M, b)))
    r = ((1, X),)
    reaches(src[18][0], app(X, (X, X), r))
    reaches((X, X), app(X, (X, M), X))
    reaches(src[20][0], (J, ((J, 1),)))
    require(head((J, 1)) == J[0], "eta wrapper has beta reduct J")
    reaches(src[21][0], (W, ((W,), (W,))))
    require(head(((W,), (W,))) == W, "constant returns W")
    require(relevant(W) and head((W, W)) == app(W, (W, M), (W, W)), "W loop")

    reaches(src[15][0], app(Y, Y, Y))
    reaches(src[23][0], app(Y, (Y, Y)))
    reaches(src[24][0], (Z, Z))
    require(head((Z, Z)) == ((Z, E(Z)),), "Z Z")
    require(head((Z, E(Z))) == ((E(Z), E(E(Z))),), "Z (E Z)")
    for f in (Y, Z, M, 1):
        reaches((Y, E(f)), app(M, M, E(f), f))
        reaches((E(f), E(E(f))), app(M, M, E(f), f))
    reaches((Y, Y), app(M, M, E(Y), Y))
    reaches((E(Y), Y), app(Y, M, M, M, M))
    reaches((E(Z), Z), (M, E(M)))
    readouts()

    for n in sorted(VERDICTS):
        print(n, VERDICTS[n], selected[n], sep="\t")


if __name__ == "__main__":
    check()
