"""Report 570. Balanced 77-bit tree, its root traps and its indexed subtrees.

Requires Python 3.10+. No arbitrary target is normalized by the compiler.
"""
from functools import cache
from importlib import import_module

import fold552 as fold
from front562 import flow

lc = import_module("paper.93.check")
sk = fold.sk
app, lam, nf = lc.app, lc.lam, lc.nf
K, S, I, Z = lc.K, lc.S, lc.I, lc.Z
D = lam(2, (0, 1))
M = lam(2, app(1, 0, 1))
STEP = lam(2, app(1, app(0, S, K), (1, lam(1, (0, 1)))))
SOURCE = lam(1, app(0, STEP, I, 0))
BITS = "00010101100000010111001011000000001011110100111010000011001110000110110001010"


def walk(word, t):
    for bit in word:
        t = app(t, S, K) if bit == "0" else (D, t)
    return t


def balanced(h, x, s=S, k=K, d=D):
    """Expand only small examples, optionally with inert symbols."""
    if h == 0:
        return x
    return (balanced(h-1, app(x, s, k), s, k, d),
            balanced(h-1, (d, x), s, k, d))


def sk_reduce(t):
    """Normalize saturated S,K,D calls. Returns *unexpanded* partial calls."""
    stack = []
    while True:
        while isinstance(t, tuple):
            t, u = t
            stack.append(u)
        if t == "S" and len(stack) >= 3:
            t, b, c = stack.pop(), stack.pop(), stack.pop()
            stack.extend([(b, c), c])
        elif t == "K" and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
        elif t == "D" and len(stack) >= 2:
            a, t = stack.pop(), stack.pop()
            stack.append(a)
        else:
            return app(t, *(sk_reduce(u) for u in reversed(stack)))


def check_root():
    assert len(BITS) == 77 and lc.blc(SOURCE) == BITS
    assert nf(app(STEP, "g", "x")) == nf(app("g", app("x", S, K), ("g", (D, "x"))))
    for n, value in enumerate([Z, I, lc.church(4), I]):
        assert nf((SOURCE, lc.church(n))) == nf(balanced(n, lc.church(n))) == value
    for n, events in enumerate((989, 1590, 2401, 2370), 4):
        assert flow(balanced(n, lc.church(n)), 5) == events
    cycle = [I, Z, K, S, M, I]
    for x, y in zip(cycle, cycle[1:]):
        assert nf(walk("0", x)) == y
    seq = [S, K, Z, (K, Z), I, Z, Z, I, I]
    for x, y, z in zip(seq, seq[1:], seq[2:]):
        assert nf((x, y)) == nf(z)

    # Infinite lambda streams. The common partial call is checked before
    # reducing under its leading binders, which would never finish.
    m = app("S", "S", "K")
    assert nf(app(S, S, K)) == M
    for h, x in [(6, m), (3, m), (5, "S")]:
        t = balanced(h, x, "S", "K", "D")
        assert sk_reduce(t) == app("S", ("K", m), ("K", ("K", m)))

    # Decompose the two remaining trees at the indicated cuts. Every
    # equality here is decidable by small beta normalizations.
    t = balanced(4, K)
    a = lam(1, app(0, M, 0))
    b = lam(1, app(0, (D, S), (0, S)))
    assert nf(t[0][0]) == nf(a)
    assert nf(t[0][1]) == nf(b)
    assert nf(t[1]) == I
    # Freeze B after the transition A B -> B M B.
    assert nf(app(b, M, "B")) == nf(app("B", S, app(S, (D, S), "B")))

    t = balanced(5, M)
    u = lam(1, app(0, (K, 0), 0))
    v = (D, (D, (D, u)))
    f = lam(1, app(0, u, (K, 0)))
    assert nf(t[0]) == I
    assert nf(t[1][0][0]) == nf((D, Z))
    assert nf(app(t[1][0][1][0], "r", Z)) == ("r", Z)
    assert nf(t[1][0][1][1][0]) == nf(f)
    assert nf(t[1][0][1][1][1]) == nf(v)
    # Unfold the leading U once while keeping the U inside D inert.
    sym = (D, (D, (D, "U")))
    x = (D, (D, "U"))
    assert nf(app(sym, "U", (K, sym))) == nf(app("U", x, (K, sym)))
    assert nf((u, x)) == ("U", "U")


# Header and prefix SK instructions for the chosen *vertex*, with the
# leading heap digit 1 excluded. No modular constraints are needed.
HEADER = fold.RESET
CODES = {"A": fold.APPLICATION, "K": fold.PUSH_K, "S": fold.PUSH_S}


def digits(word):
    return "".join(CODES[c] for c in word)


def address_packet(a, b):
    """Path of the desired vertex when supplied with prefix SK strings."""
    return HEADER + digits(sk.packet(a, b))


def update(x, bits):
    for bit in bits:
        x = ("f" if bit == "0" else "g"), x
    return x


@cache
def arithmetic():
    return make_arithmetic(HEADER, CODES)


def make_arithmetic(header, codes):
    """An SK implementation of two passes over the *same* path digits.

    u and v are the two SK strings encoded as fold data. First pass builds
    the binary index. Second pass subtracts the number of path digits.
    """
    raw = sk.step("aks")
    quoted = sk.step([sk.action_word(sk.PREFIX[d]) for d in sk.ALPHABET])
    finish = sk.action_word(sk.END)
    t = update("x", header + codes["A"] * 3)
    t = sk.app("u", raw, t)
    t = finish, sk.app("u", quoted, t)
    t = finish, sk.app("v", quoted, t)
    t = sk.app("v", raw, t)
    actions = [sk.lam("x", update("x", codes[c])) for c in sk.ALPHABET]
    run = sk.lam("uvfg", sk.app(sk.lam("aksx", t), *actions))
    n = sk.app("w", sk.BIT["0"], sk.BIT["1"], sk.ONE)
    height = sk.app("w", sk.PRED, sk.PRED, n)
    triple = sk.lam("mfz", sk.app("m", "f", sk.app("m", "f", sk.app("m", "f", "z"))))
    render = sk.lam("w", sk.app(triple, height, "K"))
    return sk.emit(sk.app(sk.lam("huv", (render, sk.app("h", "u", "v"))), run))


def address(b):
    """Return n in binary. This selects vertex n, never the whole root."""
    sk.validate(b)
    return "1" + address_packet(arithmetic(), b)


def check_paths():
    x = "x"
    assert nf(walk(HEADER, x)) == I
    for c, t in {"K": (x, K), "S": (x, S), "A": lam(2, (x, (1, 0)))}.items():
        assert nf(walk(CODES[c], x)) == t
    for h in range(7):
        y = "P"
        for _ in range(3*h):
            y = K, y
        assert nf(balanced(h, y)) == "P"
    for h in range(3):
        q = HEADER + digits("AK"* (3*h) + "S")
        assert nf(balanced(h, nf(walk(q, x)))) == S
    a = arithmetic()
    sk.validate(a)
    c = 1 + len(HEADER) + len(digits("AAA")) + 2 * len(digits(sk.END))
    costs = {d: len(digits(d + sk.PREFIX[d])) for d in sk.ALPHABET}
    constant = c + sum(costs[d] * a.count(d) for d in sk.ALPHABET)
    print("Fixed SK nodes:", len(a))
    print("Binary digits of n:", constant, "+ per target symbol", costs)
    print("Identity address length:", constant + sum(costs[d] for d in "AASKK"))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_root()
    print("77 bits. Four normal forms, four flow exclusions and five root traps checked.")
    check_paths()
