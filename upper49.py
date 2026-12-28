"""Source and finite reduction checks for reports 400–402."""
from verify_61 import M, app, encode, require, step
from power49 import D, I, B, prove, rows
from orbit49 import prove as bound

K = ((2,),)
A = (app(1, M, 1),)
F = (app(1, I, (M, 1)),)
G = (app(1, I, (1, (M, 1))),)
U = (app((D, (1, M)), 1),)
H = ((app(2, 1, (2, 2)),),)
J = (app(1, M, D, (2,)),)
L = (app(1, K, (1, (M, 1))),)
X = ((1, (app(1, B, 2, 1),)),)
REPEATED = {
    71: ((app(2, 1, 2, 2),),),
    72: ((app(2, (2, 1), 2),),),
    73: H,
}
PAIR = {
    86: ((app(2, M, 2, 1, 2),),),
    90: ((app(1, 2, (2, (M, 2))),),),
    92: ((app(2, 1, (2, (M, 2))),),),
    95: J,
    98: (app(1, ((app(1, (2, M)),),), 1),),
    99: L,
    100: X,
}
BOUNDED = {71, 72, 86, 98}
POWERS = {78, 80, 96, 101, 102}


def sources():
    out = {i: ((app(1, 1, M),), b) for i, b in REPEATED.items()}
    out.update({i: (D, b) for i, b in PAIR.items()})
    out[76] = ((app(1, (app(2, 2, 2),)),), A)
    out[79] = ((app(1, (app(2, (2, 2)),)),), A)
    out[77] = ((app(1, ((1, 2),)),), F)
    out[81] = ((app(1, (2,)),), U)
    out[82] = ((app(1, (2,)),), G)
    return out


def head(t, goal, gas=40):
    for _ in range(gas):
        if t == goal:
            return
        t = step(t)
    raise ValueError("missed head prefix")


def launches(s):
    head(s[73], app(M, (H, H), (M, M)))
    for i, t in ((76, app(A, A, A)), (79, app(A, (A, A)))):
        head(s[i], (t, (t,)))
    z = ((1, F),)
    head(s[77], (F, (M, z)))
    head(s[81], (U, (U,)))
    head(s[82], (G, ((G,), (M, (G,)))))
    require(prove((G, G)), 'inner power')
    head(s[95], app(J, M, D, (J,)))
    head(s[99], app(L, K, (L, (M, L))))
    head((L, (L,)), (L, ((L,), (M, (L,)))))
    head((X, B), M)
    head((X, M), (M, (app(1, B, M, 1),)))
    p = lambda t: (app(1, B, t, 1),)
    head(s[100], (p(X), p(p(X))))
    head((p(X), B), app(M, X, B))
    head((p(M), B), app(M, M, B))


def check():
    high = {i: t for i, t in rows() if i > 45}
    s = sources()
    require(len(high) == 20 and set(high) == s.keys() | POWERS, "partition")
    for i, t in s.items():
        require(t == high[i] and len(encode(t)) == 49, ("shape", i))
    launches(s)
    out = {}
    for i, t in high.items():
        if i in BOUNDED:
            require(bound(t), ("orbit", i))
            out[i] = "below"
        else:
            if i in POWERS:
                require(prove(t), ("power", i))
            out[i] = "diverges"
    return out


if __name__ == "__main__":
    print(check())
