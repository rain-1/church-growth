"""Automatic weak-head divergence via powers of a strict function. Report 401.

All values of the parameter p in a single calculation have the same
positive exponent. We track the joint action of these powers on small
test inputs. There is no assumption that a long run diverges.
"""
import csv
from pathlib import Path

from verify_61 import M, closed, encode, parse, require, step

I, Z, D = (1,), ((1,),), ((1, 1),)
B, E = (M,), ((M,),)
ATOMS = {I: "I", Z: "Z", M: "2", B: "B", E: "E"}
TESTS = ("I", "Z", "2", "N", "B", "E")
POWER = {"p", "P"}


class Refuse(Exception):
    pass


def strict(f):
    if not (closed(f) and len(f) == 1):
        return False
    h = f[0]
    while isinstance(h, tuple) and len(h) == 2:
        h = h[0]
    return h == 1


class Run:
    def __init__(self, table=None):
        self.table = table or {}
        self.fuel = 128

    def apply(self, f, a):
        if f == "loop":
            return f
        if f == "I":
            return a
        if f == "Z":
            return "I"
        if f == "B":
            return "2"
        if f == "E":
            return "B"
        if isinstance(f, tuple) and f[0] == "K":
            return f[1]
        if f in ("2", "N"):
            if a in ("2", "N"):
                return "N"
            if a in ("I", "B", "E") or isinstance(a, tuple):
                return a
            if a in POWER:
                return "P"
        if f in POWER:
            if a in POWER:
                return "loop"
            if f == "p" and a in self.table:
                return self.table[a]
        raise Refuse

    def value(self, t, arg):
        self.fuel -= 1
        if self.fuel < 0:
            raise Refuse
        if t == 1:
            return arg
        if t in ATOMS:
            return ATOMS[t]
        if t == (2,) or t == ((2, B),):
            arg = arg if t == (2,) else self.apply(arg, "B")
            if arg == "p":
                return ("K", "p")
            if arg == "2":
                return "B"
            if arg == "B":
                return "E"
            return "K", arg
        if t == ((2, 1),) and arg in TESTS + ("p", ("K", "p")):
            return arg  # every representative is a lambda
        if isinstance(t, tuple) and len(t) == 2 and t[0] == D:
            u = self.value(t[1], arg)
            return self.apply(u, u)
        if isinstance(t, tuple) and len(t) == 2:
            f = self.value(t[0], arg)
            if f == "loop":
                return f
            return self.apply(f, self.value(t[1], arg))
        raise Refuse


def probe(x, test, tab=None):
    try:
        return Run(tab).value(x[0], test)
    except Refuse:
        return None


def certificate(x):
    if not isinstance(x, tuple) or not closed(x):
        return
    if (len(x) == 1 and isinstance(x[0], tuple) and len(x[0]) == 2
            and x[0][0] == D):
        a = x[0][1]
        x = ((a, a),)
    if not strict(x):
        return
    one = {a: probe(x, a) for a in TESTS}
    # Keep only closed trajectories under one more application.
    live = set(TESTS)
    while True:
        keep = {a for a in live if one[a] in live}
        if keep == live:
            break
        live = keep
    cols = sorted(live)
    current = tuple(one[a] for a in cols)
    seen = []
    while current not in seen:
        if len(seen) == 128:
            return
        seen.append(current)
        tab = dict(zip(cols, current))
        kp = "K", "p"
        if probe(x, kp, tab) == kp:
            tab[kp] = kp
        if probe(x, "p", tab) != "loop":
            return
        current = tuple(one[a] for a in current)
    return cols, seen, seen.index(current)


def head_pair(t):
    for j in range(10):
        if len(t) == 1 or len(encode(t)) > 2000:
            return
        if t[0] == t[1]:
            return t[0], j
        if t[1] == ((t[0], 1),):
            return t[0], j
        t = step(t)


def rows():
    p = Path(__file__).parent / "results/residual49.tsv"
    with p.open() as f:
        for i, row in enumerate(csv.DictReader(f, delimiter="\t"), 1):
            if row["status"] == "open" and row["blc"] == row["representative"]:
                yield i, parse(row["blc"])


def prove(t):
    if not closed(t):
        return
    pair = head_pair(t)
    if pair:
        x, j = pair
        if proof := certificate(x):
            return j, proof


if __name__ == "__main__":
    found = set()
    for i, t in rows():
        if cert := prove(t):
            print(i, *cert)
            found.add(i)
    require(found == {78, 80, 96, 101, 102}, "power coverage")
    for x in [I, Z, M, B, E, ((1, M),)]:
        require(not prove((x, x)), "control")
