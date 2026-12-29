"""Finite beta checks for the 43-, 44-, 46- and 48-bit score comparison.

The large indices stay symbolic. Run python3 -BO small43.py.
"""
from ascent53 import numeral
from relay49 import contract, power
from tick_census import normal, normalize
from verify_61 import M, app, closed, encode, parse, require, step

F = ((1, (app(1, M, 2),)),)
H = (app(1, M, 1),)
P43 = ((app(1, 1),), F)
P44 = ((app(1, 1, 1, 1),), H)
P48 = ((app(1, 1, 1, 1, 1),), H)
SOURCES = {
    43: (P43, "0100011010000110000101100000011100111010110"),
    44: (P44, "01000101011010101000010110000001110011101010"),
    46: ((P44,), "0001000101011010101000010110000001110011101010"),
    48: (P48, "010001010101101010101000010110000001110011101010"),
}


def reach(t, target):
    for i in range(101):
        if t == target:
            return i
        t = step(t)
    raise ValueError("missed head prefix")


def third_copy():
    # Report 462. T has a closed argument at each call here.
    def T(x):
        return (app(1, M, x),)

    for body in [app(1, 1, 1), (1, (1, 1))]:
        t = ((body,), F)
        bits = encode(t)
        require(len(bits) == 47 and parse(bits) == t, "three copies")
        print(47, bits)

    for n in (2, 4, 6, 8):
        p = (power(F, n, 1),)
        term = step(step((F, p)))
        require(term == power(F, n, T(p)), "take power")
        reach((F, T(p)), app(p, *([M, p]*4)))
        # Under the outer binder compose two or three copies of p.
        for r in (2, 3):
            u = step((numeral(r), p))
            for j in range(r):
                u = contract(u, (0,) + (1,)*(j*n))
            require(u == (power(F, n*r, 1),), "multiply power")


def check():
    for n, (t, bits) in SOURCES.items():
        require(len(bits) == n and encode(t) == bits, "literal size or spelling")
        require(closed(t) and parse(bits) == t, "closed source")
        print(n, bits)
    third_copy()
    pairs = app(F, *([M, F]*4))
    tower = app(M, *([M]*7), F, M, F, M, F)
    print("43 head steps to four pairs, then tower", reach(P43, pairs), reach(pairs, tower))
    # Each left-associated H spine starts with H H -> H M H -> M M M H.
    for n, t in [(4, P44), (5, P48)]:
        require(step(t) == app(H, *([H]*(n-1))), "left spine")
        require(reach(t, app(M, M, M, *([H]*(n-1)))) == 3, "H launch")
    require(normalize(app(M, M, M)) == numeral(16), "initial index")

    for n in range(1, 11):
        c = numeral(n)
        p = (app(1, *([M, c]*n)),)
        require(normalize((F, c)) == p, "pair pusher")
        reach((F, p), app(c, *([M, c]*(5*n-1))))
        reach((H, c), app(c, M, c))
        for op, size in [(F, (n+56)*2**(n-1)-24), (H, 22*2**n-18)]:
            nf = normalize((c, op), fuel=500000)
            require(normal(nf) and closed(nf), "full readout")
            require(len(encode(nf)) == size, "unshared size")
    print("Pair counts and both readouts checked at indices 1 through 10.")


if __name__ == "__main__":
    check()
