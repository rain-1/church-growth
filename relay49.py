"""Case A, report 407. Replay a pure beta prefix into the word family."""
from verify_61 import app, closed, encode, parse, require

BITS = "0100010110101000000101110100101110000111100011010"
H = ((app(2, 1, app(2, ((3, (2,)),), 1)),),)


def lift(t, k=1, cutoff=0):
    if isinstance(t, int):
        return t + k if t > cutoff else t
    return tuple(lift(x, k, cutoff + (len(t) == 1)) for x in t)


def subst(t, x, depth=0):
    if isinstance(t, int):
        if t == depth + 1:
            return lift(x, depth)
        return t - (t > depth + 1)
    return tuple(subst(y, x, depth + (len(t) == 1)) for y in t)


def lam(t):
    return isinstance(t, tuple) and len(t) == 1


def pair(t):
    return isinstance(t, tuple) and len(t) == 2


def contract(t, path):
    if not path:
        require(pair(t) and lam(t[0]), "beta")
        return subst(t[0][0], t[1])
    i, rest = path[0], path[1:]
    require(isinstance(t, tuple) and i in range(len(t)), "path")
    return t[:i] + (contract(t[i], rest),) + t[i+1:]


def power(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def k(x):
    return (lift(x),)


def s(x):
    return ((lift(x), (lift(x), 1)),)


def r(x):
    return ((lift(x), (2,)),)


def body(w, x):
    for c in reversed(w):
        x = (H, x) if c == "h" else s(x)
    return x


def word(w):
    return (body(w, 1),)


F = word("hhhh")
C = power(H, 2, F)
U = r(F)
Q = r((H, U))
B = k(k(k(k(C))))


def spine(t):
    args = []
    while pair(t):
        args.append(t[1])
        t = t[0]
    return (t, *reversed(args))


# Bare n means n weak-head contractions. The path a.b means 0^a 1 b,
# where b is a possibly empty binary string. 0 enters a function or a
# lambda body. 1 enters the argument of an application.
CERT = """
3 0.0 0. 0.0 0.0 0. 0.0 0. 0.0000 0.000 0.00 0.00000 0.00000 0.0000 0.00000 0.0000
0.0000 0.0000 0.000 0.0000 0.000 0.0000 0.000 0.000 0.000 0.00 0.000 0.00 0.01000
0.0100 0.010 0.010000 0.010000 0.01000 0.010000 0.01000 0.01000 0.01000 0.0100
0.01000 0.0100 0.01000 0.0100 0.0100 0.0100 0.010 0.0100 0.010
2 0.0 0. 0.0 0.0 0. 0.0 0. 0.110 0.11 0.11 0.11000 0.1100 0.1100000 0.1100000
0.110000 0.1100000 0.110000 0.110000 0.110000 0.11000 0.110000 0.11000 0.110000
0.11000 0.11000 0.11000 0.1100 0.11000 0.1100 0.110 0.1101100 0.110110 0.110110000
0.110110000 0.11011000 0.110110000 0.11011000 0.11011000 0.11011000 0.1101100
0.11011000 0.1101100 0.11011000 0.1101100 0.1101100 0.1101100 0.110110 0.1101100
0.110110 0.11011
2 0.010 0.0101 0.010100 0.0101010
23 9.010 9.010 9.01000 9.01000 9.010010 9.010010 9.0
32 22.0 22.0 22. 22.0 22. 22. 22. 22. 22.00 22.0 22.0 22.0 22.0 22.0 22.000 22.00
22.00 22.000 22.00 22.00 22.00 22.00 22.0000 22.000 22.000 22.000 22.000 22.000
22.00000 22.0000 22.0000
5 22.10 22.1
129 63.0 63.0111 63.011100 63.0111010
"""


def replay():
    t = parse(BITS)
    require(t == ((app(1, 1, 1),), H) and encode(t) == BITS, "case A")
    heads = internal = 0
    for cmd in CERT.split():
        if "." in cmd:
            a, b = cmd.split(".")
            path = (0,) * int(a) + (1,) + tuple(map(int, b))
            t = contract(t, path)
            internal += 1
        else:
            for _ in range(int(cmd)):
                n = len(spine(t)) - 2
                require(n >= 0, "early weak head")
                t = contract(t, (0,) * n)
                heads += 1
    args = spine(t)
    require(args[:4] == (H, word("hhhs"), Q, B), "word seed")
    require(closed(t) and len(args) == 65 and len(encode(t)) == 108533, "output")
    require((heads, internal) == (196, 145), "trace length")
    print(f"{heads} head + {internal} internal beta, {len(args)-1} arguments")


def demo():
    # Literal beta instances of the two rules at a fresh free variable.
    t = s(k(1))
    require(contract(t, (0,)) == k(1), "s k")
    t = H, k(1)
    for p in ((), (0, 0), (0, 1, 0)):
        t = contract(t, p)
    require(t == s(1), "h k")
    # Keep words symbolic. Expansion duplicates syntax at every s.
    w = "hhhs"
    for i in range(8):
        v, h, tail = w.rpartition("h")
        c, j = w.count("h"), len(tail)
        require(c >= 2 and h and j >= 1, "word invariant")
        print(f"round {i}, length {len(w)}, h count {c}, trailing s count {j}")
        w = (v + "s") * (2**j)
        require(w.count("h") == 2**j * (c-1), "h recurrence")


if __name__ == "__main__":
    replay()
    demo()
