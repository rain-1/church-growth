"""Report 465b. Verify the 60-bit launch and small-index readouts."""
from relay49 import contract, power
from tick_census import normal, normalize, tick
from verify_61 import M, app, closed, encode, parse, require, step

T = tick(1)
I = ((1, T),)


def source(k):
    u = ((1, ((app(1, 2, 4),),)),)
    return ((app(1, *([1]*(k-1)), u, 1),), M)


def tower(k):
    return app(M, *([M]*(k-1)))


def check():
    for k in range(1, 11):
        t = source(k)
        bits = encode(t)
        require(len(bits) == 48 + 4*k and closed(t) and parse(bits) == t, "source")
        require(step(t) == app(tower(k), I, M), "substitution")
        if k <= 3:
            print(len(bits), bits)
            u = step(t)
            goal = app(M, *([T]*(2, 4, 16)[k-1]))
            # First read back the small clock under the operator.
            u = app(normalize(u[0][0]), I, M)
            u = step(step(u))
            for j in range((2, 4, 16)[k-1]):
                u = contract(u, (0,)*j)
            require(u == goal, "clock expansion")

    for n in range(2, 9):
        c = ((power(2, n, 1),),)
        z = step((c, T))
        require(z == (power(T, n, 1),), "power")
        require(step((z, T)) == power(T, n, T), "tower of operators")
        nf = normalize(z)
        require(normal(nf) and closed(nf), "normal form")
        require(len(encode(nf)) == 4+25*n, "length")


if __name__ == "__main__":
    check()
