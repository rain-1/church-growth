"""Report 454. Replay the 69-bit launch and open identities by beta alone.

The very large iteration and comparison arguments are in the report.
No call to a finite evaluator on an enormous numeral is needed.
"""
from relay49 import contract, lam, power, spine
from verify_61 import M, T, app, closed, encode, parse, require, step

BITS = "010001011010011001101000010110000000010101101110110000001110011101010"
U = (app(1, T, 1),)
S = (app(1, T, M),)
R = app(T, T, M)
A = T, R
Y = U, U
L = app(T, M, T)
SOURCE = ((app(1, 1, (1, (1, 1))),), U)


def reference(copies):
    # Positive de Bruijn syntax from the wiki, preserving the 5.
    tick = (((app(1, 3, 2, 5),),),)
    body = (app(1, tick, 2),)
    return (app(1, *([1]*(copies-1)), body, 1),), M


def launch(bits=BITS):
    u = parse(bits)
    require(u == SOURCE and encode(u) == bits and len(bits) == 69, "literal")
    for _ in range(119):
        u = step(u)
    expect = app(M, *([M]*17), T, M, M, M, Y, A, M, M)
    require(u == expect, "launch")
    return u


def hstep(t):
    head, *args = spine(t)
    if not lam(head) or not args:
        return None
    return contract(t, (0,)*(len(args)-1))


def prefixes(t, fuel):
    for _ in range(fuel+1):
        yield t
        t = hstep(t)
        if t is None:
            return


def common(t, u, label, fuel=45):
    """Produce positive evidence by finding a common beta reduct."""
    left = {v: i for i, v in enumerate(prefixes(t, fuel))}
    for j, v in enumerate(prefixes(u, fuel)):
        if v in left:
            return left[v], j
    raise ValueError(label)


def compare():
    launch()
    require(M == ((app(2, (2, 1)),),) and T == (((app(1, 3, 2, M),),),),
            "definitions")
    for t in (M, T, S, R, U, A, Y, L):
        require(closed(t), "closed")
    for copies in (2, 3):
        term = reference(copies)
        code = encode(term)
        require(parse(code) == term and len(code) == 62+4*copies, "wiki")
        explicit = (app(1, T, M),)
        require(step(term) == app(M, *([M]*(copies-1)), explicit, M), "substitution")
        require(S == explicit and step(step(R)) == (app(1, T, M, M),), "S and R")
        print(len(code), code)

    # Free variables stand for arbitrary arguments. Equations hold under
    # every simultaneous substitution, including non-normalizing terms.
    p, f, x = 1, 2, 3
    for label, left, right in (
        ("T", app(T, p, f, x), app(x, p, f, M)),
        ("Y", Y, app(T, A, M)),
        ("L", (L, x), app(x, M, T, M)),
        ("R ((T p) M)", (R, app(T, p, M)), app((T, p), M, M, M, M)),
        ("L (T p)", (L, (T, p)), app((T, p), M, M, M)),
        ("A f M", app(A, f, M), (power(R, 2, f), M)),
        ("R (A f)", (R, (A, f)), app(power(R, 2, f), M, M, M)),
        ("R^2 (A f)", power(R, 2, (A, f)), app(power(R, 2, f), M, M, M, T, M, M)),
        ("Y A", (Y, A), app(power(R, 2, A), M, M)),
        ("R A", (R, A), app(power(R, 2, M), M, M)),
        ("Y x", (Y, x), app(x, A, M, M)),
    ):
        print(label, common(left, right, label))


if __name__ == "__main__":
    compare()
