"""Report 460. Replay the 68-bit source, the seed and two open reductions."""
from feedback69 import T, M, common, prefixes
from relay49 import contract, power
from verify_61 import app, closed, encode, parse, require, step

BITS = "01000101100110000101101010000000010101101110110111100000011100111010"
F = (app(1, 1, 1),)
E = app(T, T, T)
TICK = (((app(1, 3, 2, 4),),),)
SOURCE = (app(1, (1, F), TICK),), M


def w(i):
    return power(T, i, T)


def z(i, h):
    return app(w(i), h, M, M)


def r(h):
    return app(T, (T, h), M, M)


def inner(h):
    return h, app(T, h, M)


def out(h, x):
    return app(h, x, M)


def head(t, n):
    for i, u in enumerate(prefixes(t, n)):
        if i == n:
            return u
    raise ValueError("premature weak head normal form")


def opening(bits=BITS):
    t = parse(bits)
    require(t == SOURCE and closed(t) and encode(t) == bits and len(bits) == 68,
            "literal")
    t = step(t)
    require(t == app(M, (M, F), T), "shared M")
    t = head(t, 4)
    require(t == power(F, 2, app(M, F, T)), "outer squaring")
    t = contract(contract(t, (1, 1, 0)), (1, 1))
    require(t == power(F, 4, T), "four copies")
    return t


def check():
    opening()
    require(contract(power(F, 2, T), (1,)) == (F, E), "F T")
    require(step((F, E)) == app(E, E, E), "F E")
    require(head((E, E), 14) == z(2, M), "E E")
    require(head((E, T), 3) == (E, M), "E T")
    seed = app(M, *([M]*17), T, M, M, M)
    require(head(z(2, M), 73) == seed, "first numeral")
    require(head(app(E, E, E), 87) == (seed, E), "first numeral acting on E")
    require(head(power(E, 2, T), 90) == (seed, M), "second numeral")
    require(common(power(E, 2, T), (z(2, M), M), "second seed") == (27, 10),
            "E^2 T common reduct")

    # Free indices 1 and 2 allow arbitrary operands, including open ones.
    h, b = 1, 2
    require(head(app(T, h, M, T), 3) == app(T, h, M, M), "last T")
    require(head(app(T, h, b, M), 5) == app(h, (h, b), M), "descent")
    require(head(z(1, h), 5) == r(h), "entry")
    require(head(r(h), 10) == out(h, inner(h)), "focus")
    for j in (1, 2):
        h = w(j), b
        require(head(r(h), 10) == out(h, inner(h)), "focus instance")
        if j == 1:
            require(head(inner(h), 22) == app(r(b), b, M, M, b, M), "peel")
        else:
            require(head(inner(h), 11) == app(r(h), b, M), "recur")
    print(len(BITS), BITS)
    print("Source, two launch spines, open descent, peel and recursive copy checked.")


if __name__ == "__main__":
    check()
