"""Finite checks for the 61-bit Church-input hydra. Python 3, standard library.

Run python3 check.py. All reductions use beta alone, including under lambdas.
The prefixes for n >= 2 do not give a decision procedure for termination.
"""

BITS = "0001010101011000000000010101010110111101111011101101010101010"


# Lambda terms use zero-based de Bruijn indices, (body,) and (operator, argument).
def app(t, *args):
    for arg in args:
        t = t, arg
    return t


def repeat(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def church(n):
    return ((repeat(1, n, 0),),)


H = ((((app(0, 3, 3, 2, 1, 0),),),),)
D = (app(0, H, 0, 0, 0, 0),)


def encode(t, depth=0):
    if isinstance(t, int):
        assert 0 <= t < depth
        return "1" * (t + 1) + "0"
    if len(t) == 1:
        return "00" + encode(t[0], depth + 1)
    return "01" + encode(t[0], depth) + encode(t[1], depth)


def shift(t, by, d=0):
    if by == 0:
        return t
    if isinstance(t, int):
        return t if t < d else t + by
    return tuple(shift(a, by, d + (len(t) == 1)) for a in t)


def subst(t, arg, d=0):
    if isinstance(t, int):
        if t == d:
            return shift(arg, d)
        return t if t < d else t - 1
    return tuple(subst(a, arg, d + (len(t) == 1)) for a in t)


def head_step(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        args.append(t[1])
        t = t[0]
    if not args or isinstance(t, int):
        return None
    return app(subst(t[0], args.pop()), *reversed(args))


def head(t, steps):
    for _ in range(steps):
        t = head_step(t)
        assert t is not None
    return t


def normal(t):
    while True:
        u = head_step(t)
        if u is None:
            break
        t = u
    return t if isinstance(t, int) else tuple(normal(a) for a in t)


# The tree (j, children) denotes X_j with its children successively applied
# on the LEFT. Thus the last child is active and X_0 is the seed M = C_n.
def node(j, *children):
    return j, children


def denote(tree, m):
    j, children = tree
    t = repeat(H, j, m)
    for child in children:
        t = denote(child, m), t
    return t


def step(tree, n):
    """Return the new tree, number of saves and beta cost of this local move."""
    frames = []
    j, children = tree
    while children:
        frames.append((j, children[:-1]))  # ancestor with active child removed
        j, children = children[-1]
    save = 0
    if j:
        assert len(frames) >= 3
        y = frames[-3]
        t = node(j - 1, node(j - 1, y))
        cost = 4
    elif len(frames) >= 2:
        a = frames.pop()
        b, before = frames.pop()
        t = b, before + (a,) * n
        cost = 2
    else:
        assert frames  # bare zero is final and has no move
        t = frames.pop()
        save, cost = 1, 0
    for label, before in reversed(frames):
        t = label, before + (t,)
    return t, save, cost


def replay(n, tree, limit):
    """Check every raw move against the corresponding literal beta prefix."""
    m = church(n)
    raw = denote(tree, m)
    saves = 0
    for i in range(limit):
        if tree == node(0):
            return i, saves
        tree, add, cost = step(tree, n)
        after = denote(tree, m)
        # A save peels off M. Later contractions occur inside its argument.
        assert head(raw, cost) == repeat(m, add, after)
        saves += add
        raw = after
    return limit, saves if tree == node(0) else None


def prefix(n):
    m = church(n)
    tree = node(0, node(0, node(0, node(n))))
    assert head((D, m), 3) == denote(tree, m)
    return replay(n, tree, 24)


def observe(n, tree):
    """Run the observation (tree M M M) to completion for small examples."""
    m = church(n)
    observed = node(0, node(0, node(0, tree)))
    assert denote(observed, m) == app(denote(tree, m), m, m, m)
    return replay(n, observed, 64)


def input_two():
    """Iterate S A B M -> A^[16] B M, with S = H C_2."""
    m = church(2)
    s = H, m
    f = s, s
    sixteen = normal(app(m, m, m))
    assert sixteen == church(16)

    def expand(t, a, b, *rest):
        assert t == app(s, a, b, m, *rest)
        assert head(t, 4) == app(m, m, m, a, b, m, *rest)
        # Normalize the subterm M M M to C_16 before the next two head steps.
        return head(app(sixteen, a, b, m, *rest), 2)

    t = head((D, m), 3 + 4 + 2)
    t = expand(t, f, m, m)
    assert t == app(repeat(f, 16, m), m, m)
    z = repeat(f, 15, m)
    t = expand(t, s, z, m)
    assert t == app(repeat(s, 16, z), m, m)
    a = repeat(s, 15, z)
    t = expand(t, a, m)
    assert t == app(repeat(a, 16, m), m)
    short = len(encode(t))

    # (A_j^[16] U) M -> (A_{j-1}^[16] (A_j^[15] U)) M, A_j = S^[j] Z.
    # The free-variable instance validates the step without unfolding U.
    assert expand(app(s, 0, 1, m), 0, 1) == app(repeat(0, 16, 1), m)
    u = m
    for j in range(15, 0, -1):
        a = repeat(s, j, z)
        assert t == app(repeat(a, 16, u), m)
        u = repeat(a, 15, u)
        t = app(repeat(repeat(s, j - 1, z), 16, u), m)
    assert t == app(s, s, repeat(f, 14, m), repeat(z, 15, u), m)
    return short, len(encode(t))


def check():
    assert len(encode(H)) == 39
    assert encode(D) == BITS and len(BITS) == 61
    assert normal((D, church(0))) == (0,)  # I differs from literal C_1
    assert normal((D, church(1))) == church(1)
    for n in range(1, 5):
        for p in range(1, 5):
            assert normal((church(n), church(p))) == church(p**n)
    for n in (1, 2, 3):
        for k in range(3):
            p = n ** (n**k)
            if p <= 256:
                assert normal(repeat(church(n), k, church(n))) == church(p)

    assert prefix(0) == (2, 1)
    assert prefix(1) == (6, 1)
    for n in range(2, 10):
        assert prefix(n) == (24, None)
    # Exercise a positive move with a nontrivial third ancestor and a
    # surrounding context. Both old and copied ancestors must keep siblings.
    z = node(0)
    y = node(0, z, node(0, z, node(0, z, node(3))))
    replay(3, node(0, z, y), 12)
    # Two visible saves in a tree of successive outer applications.
    assert replay(2, node(0, z, z), 3) == (2, 2)
    # Each pair is (raw moves including saves, saved applications).
    assert observe(2, z) == (8, 4)
    assert observe(2, node(0, z)) == (38, 16)
    assert observe(3, z) == (41, 27)
    print("BLC verified. D C_0 -> I, D C_1 -> C_1.")
    print("Tree moves agree with beta through 24 transitions for n = 2,...,9.")
    print("Saved counts: nu_2(M) = 4, nu_2(M M) = 16, nu_3(M) = 27.")
    short, long = input_two()
    print("Input two after 3 and 18 uses of C_16:", short, "and", long, "BLC bits.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check()
