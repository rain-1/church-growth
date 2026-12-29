"""Report 433. Search recursive arrow templates and check the block identities."""
import json
from itertools import product

from composition_pilot import operator
from relay49 import lam, lift, pair, power, subst
from remaining49 import b, n, comb, tail
from segment49 import B, N, box
from semantic_check import balanced, validate
from semantic_types import attempts
from verify_61 import app, require


def realize(w, word):
    """Expand a composition word into ordinary lambda syntax with one rigid."""
    op = operator(w)

    def letter(x):
        if x == B:
            return op
        if x == N:
            return 1
        return op, realize(w, x)

    if len(word) == 1:
        return letter(word[0])
    t = 1
    for x in reversed(word):
        t = lift(letter(x)), t
    return (t,)


def blocks():
    r = b + box(n, 3)*3
    v = b + box(r, 3)*3
    for key, word in (("B", b), ("R", r), ("V", v)):
        yield "abbb", key, word
    for key, word in (("B", b), ("C", b*24), ("X", box(n+b*24)+b*24),
                      ("Z", comb(24, n)), ("T", comb(24, n)+b*24), ("Y", tail(24, n))):
        yield "baa", key, word


def iterators():
    for w, key, word in blocks():
        t = realize(w, word)
        answers = []
        for proof, stats in attempts(t, rigid=True, iterate=True, passes=0,
                                     budget=10000, contexts=(0,)):
            obj = json.loads(json.dumps(proof["proof"]))
            out = validate(t, obj, rigid=True, iterate=True)
            require(stats["cycles"] == out["cycles"], "replay")
            answers.append((obj["kind"], out["cycles"]))
        print(w, key, answers or "unknown")


def shapes():
    # L=A->R, A=L->p, U=S->R, S=U->q. Search codomains.
    # L is solved first. U is then the greatest solution. See 433.
    names = ("R", "H", "L", "A", "U", "S")
    for p, q in product(names[:3], names):
        graph = [[], []]
        for x, y in (("A", "R"), ("L", p), ("S", "R"), ("U", q)):
            graph.append([(names.index(x), 1), (names.index(y), 0)])
        try:
            balanced(graph)
        except ValueError:
            continue
        if p not in ("R", "H") or q not in ("R", "H", "L", "A"):
            continue

        def sub(x, y):
            return x == y or x == "R" or y == "H"

        # L postfixed for the U equation, x preserves L, and the fresh
        # test proves X x y in L. All three are needed.
        if sub(q, p) and sub(q, "L") and sub("L", q):
            yield p, q


def lifts(start, height):
    """Where can D^height(g) act if g preserves start?"""
    domains = {"L": "A", "A": "L", "U": "S", "S": "U"}
    path = {start}
    for _ in range(height):
        path = {k for k, v in domains.items() if v in path}
    return path


def mixed(m, h):
    """Try the X_m and T_h template. A miss means unknown."""
    if m < 2 or h < 1:
        return None
    for p, q in shapes():
        # End the operand proof on x^k N in L after removing pairs of boxes.
        j = m-2
        while j >= 2:
            j -= 2
        if j == 0 and "U" in lifts("S", h-1):
            return p, q
    return None


def head(t):
    args = []
    for _ in range(500):
        if pair(t):
            t, u = t
            args.append(u)
        elif lam(t) and args:
            t = subst(t[0], args.pop())
        else:
            return app(t, *reversed(args))
    raise ValueError("head check budget")


def identities(m, h, r):
    # Open variables stand for the operators already computed. In particular
    # never unfold a giant X or iterate a numeral to check an identity.
    op = operator("b"+"a"*r)

    def d(k, t):
        return power(op, k, t)

    x, y, z, a, f, big_x = range(1, 7)
    lhs = app((op, f), d(m, x), y, z)
    rhs = app(power(f, r, y), power(d(m-1, x), r, z))
    require(head(lhs) == rhs, "X")

    def ty(t):
        return d(h+1, big_x), d(h, t)

    def core(t, u):
        return power(d(h-1, big_x), r*r, power(d(h-1, t), r, u))

    require(head(app(ty(y), z, a)) == (z, core(y, a)), "T")
    # Use the actual lambda T here. Only the outermost of the r copies
    # will fire on the head spine.
    big_t = ((d(h+1, lift(big_x)), d(h, 1)),)
    lhs = app((op, big_t), d(m, x), y, z, a)
    rhs = z, power(d(m-2, x), r*r, core(power(big_t, r-1, y), a))
    require(head(lhs) == rhs, "Y")


if __name__ == "__main__":
    require(list(shapes()) == [("H", "L")], "template")
    for m, h in product(range(2, 33), range(1, 33)):
        require(bool(mixed(m, h)) == (m%2 == h%2 == 0), "parity")
    for m, h, r in product((2, 3, 4, 24), (1, 2, 5, 24), (1, 2, 3)):
        identities(m, h, r)
    require(box(comb(24, n)+b*24)+b*24 == tail(24, n), "actual Y")
    print("mixed heights", mixed(24, 24))
    iterators()
