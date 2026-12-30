"""Report 582. Branch screening, an application recurrence and stack costs."""
from itertools import permutations

from branch578 import A, B, C, D, I, K, M, S, W, Z, app, c, flow, lam, lc, left, nf
from observe565 import head

STEP = lam(2, app(0, (1, app(0, S, K)), (1, lam(1, (0, 1)))))
SOURCE = lam(1, app(0, STEP, 0, 0))
BITS = "0001010110000001011001110010110000000010111101001110100000110011100001101101010"
d = D, I
X = S, (D, d)
Y = lam(1, app(0, d, X))


def forms():
    """Decorate the two recursive calls by one extra seed or none."""
    for a, b in ("LR", "RL"):
        yield a, b
        for x, y, z in permutations((a, b, "x")):
            if (x, y, z).index(a) < (x, y, z).index(b):
                yield (x, y), z
                yield x, (y, z)


def scan(form, n, budget=10000):
    """Bounded head probe. Count the largest number of L/R switches
    on a demanded path, folding L^2 N -> I before expanding S and K.
    """
    assert n >= 7

    def inject(f):
        if type(f) is tuple:
            return inject(f[0]), inject(f[1])
        if f == "x":
            return x
        if f == "R":
            return [path+"R", ("D", x)]
        y = "I" if x == app("N", "S", "K") else app(x, "S", "K")
        return [path+"L", y]

    t, stack, peak = ["", "N"], [], 0
    for _ in range(budget):
        while type(t) is tuple:
            t, u = t
            stack.append(u)
        if type(t) is list:
            path, x = t
            peak = max(peak, sum(a != b for a, b in zip(path, path[1:])))
            t = inject(form) if len(path) < n else ("N", x)
        elif len(stack) < {"N": 2, "S": 3, "K": 2, "I": 1, "D": 2}[t]:
            break
        elif t == "S":
            t, b, z = stack.pop(), stack.pop(), stack.pop()
            stack.extend([(b, z), z])
        elif t == "K":
            t = stack.pop()
            stack.pop()
        elif t == "D":
            a, t = stack.pop(), stack.pop()
            stack.append(a)
        elif t == "N":
            a, t = stack.pop(), stack.pop()
            for _ in range(n):
                t = a, t
        else:
            t = stack.pop()
    return peak


def screen():
    rows = {}
    for form in forms():
        rows[form] = [scan(form, n) for n in (20, 32, 44)]
    assert len(rows) == 14
    for form, counts in sorted(rows.items(), key=lambda p: -p[1][-1]):
        print(form, counts)


def redexes(t, path=()):
    if type(t) != tuple:
        return []
    ans = [path] if len(t) == 2 and type(t[0]) == tuple and len(t[0]) == 1 else []
    for i, u in enumerate(t):
        ans.extend(redexes(u, path+(i,)))
    return ans


def contract(t, path):
    if not path:
        return lc.subst(t[0][0], t[1])
    return tuple(contract(u, path[1:]) if i == path[0] else u
                 for i, u in enumerate(t))


def cases():
    assert len(BITS) == 79 and lc.blc(SOURCE) == BITS
    assert nf(app(STEP, "g", "x")) == nf(app(
        "x", ("g", app("x", S, K)), ("g", (D, "x"))))
    for n in (0, 1):
        assert nf((SOURCE, c(n))) == I
    assert nf((SOURCE, c(2))) == nf(lam(1, app(0, *([(D, c(2))]*4))))
    for n, depth, events in [(3, 3, 2701), (4, 3, 1300), (5, 3, 1069),
                             (6, 5, 3402), (7, 4, 2638), (8, 4, 1095)]:
        assert flow((SOURCE, c(n)), depth) == events
    q = lam(2, app(S, (S, 0), (1, 0)))
    b = [K, S]
    for _ in range(6):
        b.append((b[-2], b[-1]))
    assert nf(b[6]) == nf(q) and nf(b[7]) == nf((S, (S, q)))
    b[6:] = [q, (S, (S, q))]
    for _ in range(6):
        b.append((b[-2], b[-1]))
    assert flow((b[11], "α"), 1) == 1799
    assert flow(b[12], 1) == 1998 and flow(b[13], 1) == 1799
    assert head(b[9], "x", "y") == ("x", 3)
    t = app(b[9], S, K)
    for i in [7, 7, 8, 1, 1, 6, 0, 5, 0, 11, 2, 4, 5, 0,
              7, 6, 4, 5, 5, 8, 6, 4, 0, 4, 5, 5, 4, 7]:
        t = contract(t, redexes(t)[i])
    assert flow(t, 1) == 826
    print("Source, small inputs and the odd-input certificates passed.")


def run(i, n=None, external=0):
    """F_i with either the short W surrogate or the actual W_n.

    Stack top is at the right. External arguments are left uninspected
    until the head becomes a free marker, or the next W is too short.
    """
    t, stack, visits = i, [], []
    if n is not None:
        stack = ["rest"]*(external-1) + ["first"]
    for _ in range(250000):
        while type(t) is tuple:
            t, u = t
            stack.append(u)
        if type(t) is int:
            if t == 0:
                t = stack.pop()
                stack.append("Z")
            elif t == 1:
                t = "W"
            else:
                stack.append(t-1)
                t -= 2
        elif t == "W":
            visits.append(len(stack))
            if n is None:
                t = stack.pop()
            else:
                m = n + (4 if n % 4 else 5)
                if len(stack) < m:
                    return "short", m-len(stack)
                args = stack[-m:][::-1]
                del stack[-m:]
                t, *tail = output(args, n)
                stack.extend(reversed(tail))
            stack.extend(["X", "d"])
        elif t == "X":
            a, t = stack.pop(), stack.pop()
            stack.extend([(a, t), "d"])
        elif t == "Z":
            stack.pop()
            t = stack.pop()
        elif t == "d":
            t = stack.pop()
            stack.append("I")
        elif t == "I":
            if not stack:
                return "I", visits
            t = stack.pop()
        else:
            assert t in ("first", "rest")
            return t, len(stack)
    raise RuntimeError("trace budget exhausted")


def output(a, n):
    """W_n keeps its first n-2 operands intact and packs the rest."""
    if n % 4:
        p, q, r, s, t, u = a[n-2:]
        return a[:n-2] + [(app(p, q, r), app(s, t, u))]
    p, q, r, s, t, u, v = a[n-2:]
    return a[:n-2] + [(p, q), (r, s), t, (u, v)]


def binders(n):
    """Exact weak-head exposure before the first divergent body."""
    if n == 12:
        return 1515
    if n < 18 or n % 6:
        raise ValueError("expected a positive multiple of six from 12")
    x, y = 13, 31
    for _ in range(n-6):
        x, y = y, x+y
    return (5*(y-1)+3 if n % 4 else 3*(y-1)+4) - n//2


def stack_costs():
    for i, count, peak, end in [(6, 13, 6, [3, 5]), (7, 31, 8, [4, 6])]:
        result, heights = run(i)
        assert result == "I"
        assert (len(heights), max(heights), heights[-2:]) == (count, peak, end)
    for n in (12, 18):
        boundary = binders(n) + 3*n//2-5
        assert run(n+1, n, boundary-1) == ("short", 1)
        assert run(n+1, n, boundary) == ("first", 10)
    print("Leading binders", [(n, binders(n)) for n in (12, 18, 24, 30)])


def local():
    # The open six-level passage.
    a, b, u, v, r = "a", "b", "u", "v", "r"
    assert left((D, Z)) == K and left((D, I)) == W
    assert left((D, M)) == A and left(A) == C and left((D, C)) == W
    assert nf(app(I, app(Z, "drop", app((D, Z), app(K, app(S,
        app(M, a, b), u), "drop"), v)), r)) == app(a, b, a, Z, (u, Z), v, r)
    assert nf((W, I)) == Z and nf((W, Z)) == I
    assert nf((W, C)) == nf((K, C)) and nf((W, (K, C))) == C
    assert nf((A, I)) == I and nf((A, C)) == C
    assert nf((d, d)) == I and nf(app(D, C, (D, C))) == C
    assert flow(app(M, M, M), 1) and flow((A, A), 1)
    # The diverging first operand on the six-divisible branch.
    f = left((D, A))
    y = left(f)
    assert nf((y, "x")) == nf((S, (W, "x")))
    assert nf(app(y, "f", "x", "y")) == nf(app("f", (K, "f"), "y", ("x", "y")))
    # Simplify the two base cases V and W.
    j = D, Z
    assert nf((left((D, j)), j)) == nf((K, j))
    assert nf((left((D, j)), (K, j))) == nf((K, j))
    assert left(W) == B == left(B)
    assert nf((left((D, W)), W)) == W
    assert nf(app((D, W), (D, W))) == W and nf((W, (D, W))) == nf((D, W))
    p = left((D, d))
    assert left(p) == nf((K, S))
    assert nf(app(p, (K, S), "t")) == nf((K, S))
    assert nf((left((D, (D, d))), (D, d))) == nf((K, (D, d)))
    assert nf((left((D, (D, d))), (K, (D, d)))) == nf((K, (D, d)))
    assert nf(app((D, W), I, X)) == nf(Y)
    assert nf(app(X, "a", "b")) == nf(app("b", d, ("a", "b")))
    power = lambda k: nf(app(*([B]*k)))
    assert power(6) == power(10)
    for n in (12, 18):
        args = [f"a{i}" for i in range(n + (4 if n % 4 else 5))]
        w = power(n+1), app(power(n-2), app(Y, *args[:n-2]), *args[n-2:n])
        h, *tail = output(args, n)
        assert nf(app(w, *args[n:])) == nf(app(h, d, X, *tail))
    print("Six-step passage and both long stack rules checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    screen()
    cases()
    local()
    stack_costs()
