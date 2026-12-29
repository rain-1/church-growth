"""Report 465. Exhaust the pure copy grammar and check the family launches."""
from collections import Counter

from relay49 import power
from tick_census import normal, normalize, tick
from verify_61 import M, app, closed, encode, parse, require, step, trees


DOUBLE = "010001100101101010000110011000000101101100000011100111010"


def X(a, r):
    return (power(1, r, tick(a)),)


def reach(t, targets):
    for _ in range(150):
        if t in targets:
            return targets[t]
        t = step(t)
    raise ValueError("missed target")


def tower(k):
    return app(M, *([M]*(k-1)))


def label(a, r, b, j, t):
    op = X(a, r)
    u = tick(a)
    if b == 1:
        require(step(t) == op and normal(op), "single")
        return "single"
    if b == 2:
        require(step(step(t)) == power(op, r, u), "launch")
        return "pair"
    if j == 0:
        require(step(t) == power(op, b-2, (op, op)), "nest")
        if r > 1:
            return "nest"
    if r == 1:
        if a == 1:
            if b == 3:
                nf = normalize(t)
                require(len(encode(nf)) == 64 and normal(nf), "Y2")
                return "Y2"
            targets = {}
            for k in (4, 5, 6):
                targets[tower(k)] = "A"+str(k)
                if k < 6:
                    targets[tower(k), u] = "A"+str(k)+" R"
                    targets[tower(k), op] = "A"+str(k)+" X"
            return reach(t, targets)
        R3 = app(u, u, u)
        if b == 3:
            return reach(t, {R3: "R3", app(u, *([u]*a), M): "R-power M"})
        require((a, b) == (2, 4), "square")
        # For the balanced tree contract both independent copies of X X.
        if j == 2:
            q = step((op, op))
            require(step(t) == ((op, op), (op, op)) and step(q) == (u, u), "balanced")
            return "p2"
        return reach(t, {app(R3, *tail): "R3 "+name for name, tail in [
            ("R", [u]), ("M R", [M, u]), ("X", [op]), ("M X", [M, op])]})
    if b == 3:
        require(step(t) == app(op, op, op), "tree")
        return "tree"
    require((a, r, b) == (1, 2, 4), "four copies")
    return ["nest", "Double", "Power", "insert", "Left"][j]


def census():
    counts = Counter()
    seen = set()
    for a in range(1, 6):
        for r in range(1, 7-a):
            for b in range(1, 8-a-r):
                for j, body in enumerate(trees([1]*b)):
                    t = ((body,), X(a, r))
                    bits = encode(t)
                    require(len(bits) == 29+4*(a+r+b) <= 60, "cost")
                    require(bits not in seen and parse(bits) == t and closed(t), "source")
                    seen.add(bits)
                    name = label(a, r, b, j, t)
                    require((bits == DOUBLE) == (name == "Double"), "winner")
                    counts[len(bits)] += 1
                    print(len(bits), a, r, b, j, name, bits)
    require(counts == {41: 1, 45: 3, 49: 7, 53: 16, 57: 39}, "coverage")
    print("total", len(seen), sorted(counts.items()))


def numeral(n):
    return ((power(2, n, 1),),)


def check():
    census()
    for a in range(1, 6):
        op = tick(a)
        for j in range(1, 9):
            def w(i):
                return power(op, i, op)
            reach((w(j), op), {(w(j+a-1), M): True})
        for r in range(1, 5):
            f = X(a, r)
            for n in (1, 2):
                c = numeral(n)
                if r == 1:
                    for base, expected in [(f, 4+(27+4*a)*n), (op, 4+(21+4*a)*n)]:
                        require(len(encode(normalize((c, base)))) == expected, "append")
                if r == 2:
                    size = (31+4*a)*2**n - (27+4*a)
                    require(len(encode(normalize((c, f)))) == size, "doubling")
                for k, expected in [(1, 4 + (21+4*a)*n**r),
                                    (2, 25+4*a + (20+4*a)*r*n**r)]:
                    nf = normalize(power(f, k, c), fuel=500000)
                    require(normal(nf) and closed(nf), "full tree")
                    require(len(encode(nf)) == expected, "readout size")
    print("Launches and readouts checked.")


if __name__ == "__main__":
    check()
