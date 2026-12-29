"""Report 469. Literal and schematic head steps for the blocked feedback term."""
from relay49 import contract, power
from verify_61 import app, M, T, encode, parse, require

BITS = "0100011010000101100110000000010101101110110000001110011101010"
L = (app(1, (1, T), 1),)
R = T, T
E = app(T, R, T)


def V(x):
    return app(T, (T, x), M)


def d(x):
    return [x, M, T, x, M, M]


def reach(t, end):
    for i in range(250):
        if t == end:
            return i
        h, path = t, ()
        while len(h[0]) == 2:
            h, path = h[0], path + (0,)
        t = contract(t, path)
    raise ValueError("missed target")


def check():
    src = ((app(1, 1),), L)
    print(encode(src))
    require(parse(BITS) == src and len(BITS) == 61, "source")
    high = app(M, *([M]*17), T, *([M]*5))
    print("launch", reach(src, app(high, *(d(T)*3), T, M, (L, T), L)))
    print("base", reach(app(V(T), T, T, M, M), high))
    print("first", reach((E, M), V((R, T))))
    # One free variable replaces the whole lower level.
    x = 1
    v = V((R, x))
    end = app(V(x), T, x, M, M)
    print("turn", reach(app(v, R), app(end, *(d(x)*3))))
    print("drop", reach((v, T), app(end, *d(x))))
    p = lambda i: power(T, i+1, x)
    print("middle", reach(app(p(2), E, L), app(p(0), p(0), M, M, p(0), M, M, E, M)))
    print("third", reach((E, p(1)), app(p(0), (p(0), R), M, M)))


if __name__ == "__main__":
    check()
