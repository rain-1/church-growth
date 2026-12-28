"""Report 417. Word evaluation and recurrent subterms for full divergence."""
import csv
from functools import lru_cache
from pathlib import Path

from eager49 import relevant
from verify_61 import app, closed, encode, parse, require, step

I = (1,)


def repeat(x, y, n):
    for _ in range(n):
        y = x, y
    return y


def clock(n):
    # U x = x (D_n x), D_n x y z = x (y^n z)
    return ((1, (((3, repeat(2, 1, n)),),)),)


T = (app(1, ((1, clock(1)),), 1),)
A = ((1, (1, ((1, I), (((3, (1, 2)),),)))),)
H = ((1, ((app(3, (2, 1), (3, I)),),)),)
W = ((1, ((1, (((4, (2, 1)),),)),)),)
L = ((app(2, 1, 2),),)
F = (((2, app(1, 1, 2, ((1, 2),))),),)

ATOMS = {I: "i", T: "t", A: "a", H: "h", W: "w"}
ATOMS.update({clock(n): n for n in range(1, 5)})
UNIT = ("i",)
PH = ("p", ("h",))
X0 = (("l", (PH,)), PH, "h")


def word(*parts):
    w = tuple(x for part in parts for x in part if x != "i")
    if len(w) > 4000:
        raise Limit
    return w or UNIT


def guard(f, w):
    if f == "a" and w[0] == ("q", ("a",)) and all(x == ("k", UNIT) for x in w[1:]):
        return "identity", len(w)-1
    if f == "h" and w == (("l", UNIT), ("l", X0), *X0):
        return "reserves", 1
    if f == "w" and w == (("k", ((1, ("w",)),)), "w"):
        return "right", 0
    if type(f) != int:
        return

    # Look for ... U D* U D*, the final run carrying only D words.
    def block(x):
        return type(x) == tuple and x[0] == f

    i = len(w)-1
    while i >= 0 and block(w[i]):
        if not all(map(block, w[i][1])):
            return
        i -= 1
    if i < 1 or w[i] != f:
        return
    j = i-1
    while j >= 0 and block(w[j]):
        j -= 1
    if j >= 0 and w[j] == f:
        return "copies", f, len(w), i-j-1, len(w)-i-1


class Limit(Exception):
    pass


class Found(Exception):
    pass


def search(t, budget=4000):
    """On a relevant term, evaluate closed subterms as words, inside out."""
    count = 0

    @lru_cache(maxsize=4000)
    def apply(u, v):
        nonlocal count
        for f in reversed(u):
            count += 1
            if count > budget:
                raise Limit
            if proof := guard(f, v):
                # The reserve theorem needs X I = I as well as the syntax of X.
                if proof[0] != "reserves" or apply(v, UNIT) == UNIT:
                    raise Found((*proof, count))
            if f == "i":
                pass
            elif type(f) == int:   # U_n
                v = apply(v, ((f, v),))
            elif f == "t":
                v = apply(apply(v, (("k", (1,)),)), v)
            elif f == "a":
                seed = apply(apply(v, UNIT), (("q", v),))
                v = apply(v, apply(v, seed))
            elif f == "h":
                v = apply(v, (("p", v),))
            elif f == "w":
                v = apply(v, (("k", ((1, v),)),))
            else:
                op, x = f
                if type(op) == int:    # D_n(x)
                    v = word(x, v*op)
                elif op == "k":        # K(x)
                    v = apply(v, x)
                elif op == "q":
                    v = word(x, (("k", v),))
                elif op == "p":
                    v = word((("l", x),), x, v)
                else:
                    require(op == "l", "unknown operator")
                    v = apply(v, apply(x, UNIT))
        return v

    def visit(t):
        if t in ATOMS:
            return (ATOMS[t],)
        if type(t) == int:
            return
        if t == (L, F):
            raise Found(("pair", 0))
        if len(t) == 2 and type(t[0]) == tuple and len(t[0]) == 2:
            if t[0][0] == F and t[1] == F:  # F y F
                raise Found(("pair", 1))
            if t[0][0] == (F, F):
                n, u = 0, t[1]
                while type(u) == tuple and len(u) == 1:
                    b = u[0]
                    if not (type(b) == tuple and len(b) == 2 and b[0] == 1):
                        break
                    u, n = b[1], n+1
                if u == F:
                    raise Found(("pair", n))
        if len(t) == 1:
            # K(x) = lambda z.z x, where x is closed.
            body = t[0]
            if type(body) == tuple and len(body) == 2 and body[0] == 1 and closed(body[1]):
                if x := visit(body[1]):
                    return (("k", x),)
            visit(body)
            return
        a, b = map(visit, t)
        if a and b:
            return apply(a, b)

    try:
        visit(t)
    except Found as result:
        return result.args[0]
    except (Limit, RecursionError):
        return


def prove(bits):
    t = parse(bits)
    for i in range(12):
        if relevant(t):
            if proof := search(t):
                return (i, *proof)
        if len(t) == 1:
            if not closed(t[0]):
                break
            t = t[0]
        elif len(encode(t)) < 300:
            t = step(t)
        else:
            break


def main():
    with (Path(__file__).parent / "results/open49.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    proved = {}
    for r in rows:
        if result := prove(r["blc"]):
            print(r["probe"], r["blc"], result)
            proved[int(r["probe"])] = result[1]
    require(proved == {73: "identity", 87: "pair", 92: "right",
                       114: "copies", 177: "reserves", 261: "copies"}, "roster")
    for n in range(1, 5):
        d = (n, (n,))
        require(guard(n, (n, d, n, (n, (d,)))), "two layers")
        require(not guard(n, (n, d, n, d)), "only one layer")
    for t in (I, (I, I), ((I,), app(W, W, W)), ((I,), (L, F))):
        require(not prove(encode(t)), "negative control")


if __name__ == "__main__":
    main()
