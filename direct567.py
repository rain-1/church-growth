"""Report 567. Exact small weak heads and open checks of the diverging prefix."""
from synthesis564 import lc, source, app, nf, Y, G, K, I, leaf, divergence


def wh(t):
    env, stack = (), []
    for steps in range(1_000_000):
        if type(t) is int:
            t, env = env[t]
        elif len(t) == 1:
            if not stack:
                return steps
            t, env = t[0], (stack.pop(),) + env
        else:
            stack.append((t[1], env))
            t = t[0]
    raise ValueError("unresolved")


def it(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def letters(n):
    names = {Y: "Y", nf(G): "G", K: "K", I: "I", nf((K, K)): ("K", "K"),
             nf((K, (K, K))): ("K", ("K", "K"))}
    return [names[nf(leaf(n, i))] for i in range(1 << n)]


def four():
    # Keep G as a single operator and stop on the first unsaturated K.
    # This leaves a small arithmetic expression behind one unused binder.
    tape = letters(4)
    t = it("Y", 4, "G")
    stack = tape[:1:-1]
    for count in range(200):
        while type(t) == tuple:
            t, x = t
            stack.append(x)
        if t == "K" and len(stack) == 1:
            break
        if t == "Y":
            a, b, c = stack.pop(), stack.pop(), stack.pop()
            t = app(b, c, (a, c))
        elif t == "G":
            a, b = stack.pop(), stack.pop()
            t = app(a, b, ("K", b))
        elif t == "K":
            t = stack.pop()
            stack.pop()
        else:
            assert t == "I"
            t = stack.pop()
    else:
        raise ValueError("missed the leading eraser")

    def multiplier(u):
        if u == ("G", "Y"):
            return "numeral", 2
        if u == "K":
            return "eraser", 1
        assert type(u) == tuple
        (left, i), (right, j) = map(multiplier, u)
        assert left == "numeral"
        if right == "numeral":
            return "numeral", j**i
        return "eraser", i*j

    u, = stack
    powers = [1]
    while u != "Y":
        op, u = u
        kind, k = multiplier(op)
        assert kind == "eraser"
        powers.append(k)
    print("Four", count, "calls, erasers", powers)
    assert count == 146 and sum(powers) == 65529
    assert 2*sum(powers) + len(lc.blc(Y)) == 131081


def small():
    for n, expected in [(0, I), (1, lc.lam(2, app(1, 0, (1,)))),
                        (2, lc.lam(3, K)), (3, (K,)), (5, lc.lam(2, K))]:
        tape = [nf(leaf(n, i)) for i in range(1 << n)]
        u = nf(app(lc.church(n), *tape))
        assert u == expected
        print("Normal form", n, lc.blc(u))


def six():
    tape = letters(6)
    assert tape[:2] == ["Y", "G"]
    t = it("Y", 6, "G")
    stack = tape[:1:-1]
    for count in range(1500):
        while type(t) == tuple:
            t, x = t
            stack.append(x)
        if t == "Y" and stack[:-11:-1] == list("YGYKYGYIYG"):
            print("Reversed trap at", count)
            divergence()
            return
        if t == "Y":
            a, b, c = stack.pop(), stack.pop(), stack.pop()
            t = app(b, c, (a, c))
        elif t == "G":
            a, b = stack.pop(), stack.pop()
            t = app(a, b, ("K", b))
        elif t == "K":
            t = stack.pop()
            stack.pop()
        else:
            assert t == "I"
            t = stack.pop()
    raise ValueError("missed trap")


def main():
    small()
    four()
    six()
    for n in range(6):
        print("WHNF", n, wh((source(False), lc.church(n))), "machine transitions")

    # Six Y layers on an opaque Z. Reduce at the combinator head only.
    z = "Z"
    t = it("Y", 6, z)
    stack = list("YIYGY")[::-1]
    two = "G", "Y"
    a = (it("Y", 2, z), "Y")
    for _ in range(50):
        while type(t) == tuple:
            t, x = t
            stack.append(x)
        if app(t, *stack[::-1]) == app(a, (a, two), two):
            break
        if t == "Y":
            u, v, w = stack.pop(), stack.pop(), stack.pop()
            t = app(v, w, (u, w))
        elif t == "G":
            u, v = stack.pop(), stack.pop()
            t = app(u, v, ("K", v))
        elif t == "I":
            t = stack.pop()
        else:
            assert t == "K"
            t = stack.pop()
            stack.pop()
    else:
        raise ValueError("prefix mismatch")
    a = (it(Y, 2, z), Y)
    two = lc.church(2)
    assert nf((G, Y)) == two and nf((two, two)) == lc.church(4)
    r = z, two
    p = app(a, two, two)
    assert nf(app(a, (a, two), two)) == nf(app(p, r, p))
    assert nf(p) == nf(app(lc.church(4), r, lc.church(4)))
    r = app(Y, (Y, "H"), two)
    assert nf((r, "v")) == nf(("v", ("v", app(Y, "H", "v"))))
    assert nf(app(lc.church(4), (lc.church(4), "X"), "v")) == it("X", 16, "v")
    assert nf(it((K, "v"), 4, (K, (K, "v")))) == "v"
    print("Open identities passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
