"""Report 388. Literal checks, finite launches and reassociations.

Run python3 -BO small_spines.py. The recurrences and infinite families in
the report need proof. This file checks their finite syntactic inputs.
"""
from itertools import permutations
from verify_61 import M, app, closed, encode, parse, require, step, trees


def repeat(f, n, z):
    for _ in range(n):
        z = (f, z)
    return z


def numeral(n):
    return ((repeat(2, n, 1),),)


def steps(t, n):
    for _ in range(n):
        t = step(t)
    return t


def literal(t, budget):
    bits = encode(t)
    require(closed(t) and parse(bits) == t and len(bits) == budget, "bad source")
    return bits


def rotate(t):
    """One left rotation somewhere in the tree. Leaves are the integer 1."""
    if t == 1:
        return
    a, b = t
    if b != 1:
        yield ((a, b[0]), b[1])
    for u in rotate(a):
        yield (u, b)
    for v in rotate(b):
        yield (a, v)


def trees48():
    bodies = {body for seq in set(permutations((1, 1, M))) for body in trees(seq)}
    outer = list(trees([1] * 5))
    left = app(1, 1, 1, 1, 1)
    require(len(bodies) == 6 and len(outer) == 14, "enumeration")
    sources = {literal(((o,), (b,)), 48) for o in outer for b in bodies}
    require(len(sources) == 84, "repeated source")
    winners = {left}
    for _ in outer:
        winners.update(o for o in outer if any(v in winners for v in rotate(o)))
    require(winners == set(outer) and not list(rotate(left)), "rotation order")
    h, f = (app(1, M, 1),), ((1, (1, M)),)
    code = literal(((left,), h), 48)
    require(code == "010001010101101010101000010110000001110011101010", "wiki48")
    print("48: 6 bodies x 14 bracketings =", len(sources), "sources")
    print("48 H", code)

    # Expand C_a (C_k H) M by closed beta steps under the outer applications.
    # Applying C_a to C_k H gives a*k copies of H, not k**a.
    for a in range(1, 7):
        for k in range(1, 7):
            block = (numeral(k), h)
            launched = steps(app(numeral(a), block, M), 2)
            require(launched == repeat(block, a, M), "outer power")
            t = M
            for _ in range(a):
                t = steps((block, t), 2)
            require(t == repeat(h, a*k, M), "multiplication law")
            if (a, k) == (3, 2):
                require(t != repeat(h, k**a, M), "distinguish 6 from 8")
    for builder in [h, f]:
        v = 1
        for j in range(1, 11):
            v = app(v, M, v) if builder == h else (v, (v, M))
            require(len(encode((v,))) == 22 * 2**j - 18, "body length")


def kernel(r):
    # R_r g y = (y^[r] g) M
    return (((repeat(1, r, 2), M),),)


def family(r, s):
    j = s + 1 - r
    body = (repeat(1, j, (1, 1)), 1)
    return (body,), kernel(r)


def power(f, x, r, seed):
    """Expand (C_x^[r] f) seed to f^[x**r] seed, leaving f opaque."""
    if r == 0:
        return (f, seed)
    block = repeat(numeral(x), r-1, f)
    require(steps(app(numeral(x), block, seed), 2) == repeat(block, x, seed),
            "clock launch")
    t = seed
    for _ in range(x):
        t = power(f, x, r-1, t)
    return t


def ticks():
    require(numeral(2) == M, "seed")
    for s in range(1, 5):
        for r in range(1, s+2):
            t = family(r, s)
            op = kernel(r)
            bits = literal(t, 43 + 4*s)
            print(len(bits), "W(%d,%d)" % (r, s), bits)
            u = (op, op)
            require(steps(t, 3) == (repeat(op, s, u), M), "family launch")
            for i in [1, 2, 4]:
                y = repeat(op, i, M)
                require(steps((y, op), 2) == (repeat(op, i+r-1, M), M), "Y_i R")
                require(steps((u, y), 2) == (repeat(y, r, op), M), "U Y_i")
            for x in [2, 3]:
                for f in [op, u, M]:
                    require(steps(app(op, f, numeral(x)), 2) ==
                            (repeat(numeral(x), r, f), M), "numerical head")
                    require(power(f, x, r, M) == repeat(f, x**r, M), "clock power")

    # Melo's 49-bit term and W(1, 2) reduce to the same V_1 (V_1 M).
    t = kernel(1)
    p = ((1, (1, t)),)
    src = ((app(1, 1),), p)
    print("49 Melo", literal(src, 49))
    v = (t, (t, t))
    require(steps(src, 3) == ((p, t), app(p, t, t)), "Melo opening")
    require(step((p, t)) == v and steps(app(p, t, t), 3) == (v, M), "Melo arguments")
    require(steps(family(1, 2), 7) == (v, (v, M)), "repeated operation")


if __name__ == "__main__":
    trees48()
    ticks()
