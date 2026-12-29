"""Reports 474 and 475. Count unshared BLC bits by abstracting the last neutral term."""
from functools import lru_cache
from itertools import product
import sys

from second57 import count_nodes, rows
from third57 import open_steps

from relay49 import contract, lift, power
from tick_census import normalize
from verify_61 import M, app, encode, parse, require, step


class WordCounter:
    """A is partial T, B the continuation, D partial M, N the rigid tail."""

    def __init__(self, mode):
        require(mode in (24, 25), "kernel")
        self.mode = mode
        self.act = lru_cache(None)(self.action)
        self.nf = lru_cache(None)(self.read)

    def action(self, x, y):
        # Result word and coefficients for the bit cost of its neutral tail.
        # Inputs in order: bits(x), free(x), bits(y), free(y), constant.
        if x == "T":
            return "A"+y, 0, 0, 1, 0, 0
        if x == "N":
            p, q, r = self.nf(y)
            return "N", 1, 0, p, q, r+2
        h, u = x[0], x[1:]
        if h == "B":
            v, a, b, c, d, e = self.act(y, u)
            return v, c, d, a, b, e
        v, a, b, c, d, e = self.act(u, y)
        if h == "A" and self.mode == 24:
            return "BD"+v, a, b, c, d, e
        require(h in ("A", "D"), "word")
        w, g, j, k, l, m = self.act(u, v)
        return ("B" if h == "A" else "")+w, g+k*a, j+k*b+l*a, k*c, k*d+l*c, k*e+m

    def read(self, x):
        # Result bits = a * tail_bits + b * tail_free_occurrences + c.
        # Its free occurrence count is a * tail_free_occurrences.
        if x == "T":
            return 0, 0, 40 if self.mode == 24 else 25
        if x == "N":
            return 1, 0, 0
        if x[0] == "B":
            a, b, c = self.nf(x[1:])
            return a, a+b, c+6
        v, a, b, c, d, e = self.act(x, "N")
        p, q, r = self.nf(v)
        return p*a, p*(a+b)+q*a, 2+p*(2*c+d+e)+q*c+r

    def launch(self):
        # T T T L = L u = u T u. u is D(T T) or T(T T).
        u = "DAT" if self.mode == 24 else "AAT"
        w = self.act(self.act(u, "T")[0], u)[0]
        require(w.endswith("T"), "closed")
        size = self.nf(w)[2]
        return w, size


BODIES = {
    24: (25, (1, (M, (3, 2)))),
    25: (26, (1, app(M, 3, 2))),
    26: (46, (2, app(3, M, 1))),
    27: (47, app(2, 3, (M, 1))),
    28: (48, app(2, (3, M), 1)),
    29: (97, app(M, 1, (3, 2))),
    30: (114, app(M, 3, 1, 2)),
}


def words(n, t):
    counter = WordCounter(n)
    w, s = counter.launch()
    print(n, w, s, counter.act.cache_info().currsize, counter.nf.cache_info().currsize)
    require(s == {24: 4976834135139851983770702461510,
                  25: 18331020384079670248402935914632398705719086831056733}[n],
            "length")
    # Cross-check short open words under two binders against direct beta.
    # The neutral tail may contain different free indices and bound variables.
    for j in range(3):
        for letters in product("ABD", repeat=j):
            for tail in (1, 2, app(1, 2, ((2, 1),)), t):
                term = tail
                for a in reversed(letters):
                    term = {"A": (t, term), "B": ((1, lift(term)),), "D": (M, term)}[a]
                w = ''.join(letters)+("T" if tail == t else "N")
                p, q, r = counter.nf(w)
                b = len(encode(tail))
                c = 0 if tail == t else 1 if tail in (1, 2) else 3
                actual = len(encode(normalize(((term,),), fuel=500000)))-4
                require(actual == p*b+q*c+r, (w, actual, p*b+q*c+r))


def check27(t):
    # P(f) z = f (M z). X_k = T^[k] T.
    def pad(f):
        return ((lift(f), (M, 1)),)

    for i in range(6):
        u = 2
        for _ in range(i):
            u = pad(u)
        open_steps((u, 1), (2, power(M, i, 1)), i)
        for k in range(1, 6):
            x = power(t, k-1, t)
            u = t, x
            for _ in range(i):
                u = pad(u)
            open_steps((u, 1), pad((power(M, i, 1), x)), i+2)
        require(normalize((((power(M, i, 2), 1),),)) == ((power(2, 2**i, 1),),),
                "doubling")


def check29(t):
    # Verify contextual contractions with an arbitrary variable for x.
    def B(u):
        return ((1, (1, lift(u))),)

    def A(x):
        return t, x

    X = A(A(t))
    P = A(A(B(X)))
    x = 1
    u = contract(app(t, 2, 1), (0,))
    u = contract(u, ())
    u = contract(u, (0, 0))
    u = contract(u, (0,))
    require(u == B((2, 1)), "rule A")
    open_steps((B(2), 1), (1, (1, 2)), 1)
    # Verify each arrow to a subterm at the word level.
    def apply(u, v):
        if u == t:
            return A(v)
        if len(u) == 1:
            # Opening the binder is one beta step.
            return contract((u, v), ())
        require(u[0] == t, "expected A")
        return B((u[1], v))

    def inside(term, goal):
        return term == goal or (isinstance(term, tuple) and any(inside(a, goal) for a in term))

    # L(A T) = B(A(B X)) by ordinary word application.
    q = A(t)
    require(apply(q, t) == B(q), "launch")
    v = apply(q, apply(q, q))
    require(v == B(A(B(X))), "L(A T)")
    # Each call X v gives B B A v.
    def call(v):
        return B(B(A(v)))

    y = A(B(B(A(x))))
    require(call(call(x)) == B(B(y)), "two X calls")
    require(inside(apply(B(B(y)), x), (x, B(y))), "x (B y)")
    require(inside(apply(B(B(P)), B(y)), (B(y), B(P))), "descent 1")
    require(inside(apply(B(y), B(P)), (B(P), y)), "descent 2")
    require(inside(apply(B(P), y), (y, P)), "descent 3")
    require(inside(apply(B(B(A(x))), P), (P, B(A(x)))), "successor")


def check():
    ledger = list(rows())
    for i, (rule, body) in BODIES.items():
        t = (((body,),),)
        L = (app(1, t, 1),)
        src = ((app(1, 1),), L)
        row = ledger[i-1]
        require(parse(row["source"]) == src and int(row["rule"]) == rule and
                len(encode(src)) == 57, "ledger")
        require(step(step(step(src))) == app(t, t, t, L), "launch")
        open_steps(app(t, 3, 2, 1), body, 3)
        if i in (24, 25):
            words(i, t)
        if i == 26:
            open_steps(app(t, t, t, L, 2, 1), (2, app(app(t, M, L), M, 1)), 6)
            open_steps(app(t, M, L, M), (L, app(M, M, M)), 3)
        if i == 28:
            open_steps(app(t, t, t, L, 1), app(L, app(t, M, M), 1), 6)
            sixteen = ((power(2, 16, 1),),)
            require(normalize(app(t, M, M)) == sixteen, "seed")
        if i == 27:
            check27(t)
        if i == 29:
            check29(t)
        if i in (24, 30):
            nodes = count_nodes(src)
            require(nodes == {24: 1185500467163903007496475501859, 30: 976462}[i], "count")
            print(i, "nodes", nodes)
    print("Rows 24-30 checked")


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    check()
