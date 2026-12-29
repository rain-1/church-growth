"""Finite checks for the self-application ladder in report 466.

Run python3 -BO ladder51.py. All terms have positive de Bruijn indices.
"""
from relay49 import contract, power
from tick_census import normal, normalize
from verify_61 import M, app, closed, encode, parse, require, step, trees

H = ((app(1, M, 2, 1),),)


def layer(depth, base):
    return power(H, depth, base)


def compose(t, n):
    return (power(t, n, 1),)


def capped(t):
    # min(C_i(j),65537). See the proof of the cutoff in report 466.
    if t == 1:
        return 0
    i, j = map(capped, t)
    if i == 0:
        return min(j+1, 65537)
    return 65536 if i == 1 and j == 0 else 65537


def opening():
    # Three leaves contract to M M M M H H. Track the prefix by Church
    # exponentiation rather than building a 1.8-million-bit tree.
    q = app(H, H, H)
    for _ in range(6):
        q = step(q)
    require(q == app(M, M, M, M, H, H), "initial spine")
    i = 2
    for _ in range(3):
        i = 2**i
    require(i == 65536, "first index")


def examples():
    # Check the cost of both normal bodies by full reduction.
    for seed, base in [(H, 33), (M, 16)]:
        for i in range(21):
            t = layer(i, seed)
            u = normalize(t)
            require(normal(u) and closed(u), "readout")
            require(len(encode(u)) == base+28*i, "size")

    for i in range(5):
        for j in range(5):
            for left in (M, H):
                for right in (M, H):
                    a, b = layer(i, left), layer(j, right)
                    # All four applications reduce by the same two steps.
                    require(step(step((layer(i+1, left), b))) == app(b, M, a, b),
                            "ladder crossover")
                    for n in range(1, 6):
                        z = compose(b, n)
                        require(step(step((layer(i+1, left), z))) == app(z, M, a, z),
                                "composed crossover")
                        require(step((z, M)) == power(b, n, M), "apply composition")
                        # M doubles the length of a unary composition.
                        u = step((M, z))
                        u = contract(u, (0,))
                        u = contract(u, (0,) + (1,)*n)
                        require(u == compose(b, 2*n), "base multiplication")


def search():
    seen = set()
    for n, expected in enumerate([1, 2, 5, 14, 42], 2):
        bodies = list(trees([1]*n))
        require(len(bodies) == expected, "tree coverage")
        high = 0
        for t in bodies:
            s = ((t,), H)
            bits = encode(s)
            require(parse(bits) == s and closed(s) and len(bits) == 35+4*n, "literal")
            require(bits not in seen, "duplicate")
            seen.add(bits)
            high += capped(t) == 65537
        spine = app(*([1]*n))
        require(bodies[-1] == spine, "last tree must be the left spine")
        print(35+4*n, len(bodies), high, encode(((spine,), H)))
    require(len(seen) == 64, "total")


if __name__ == "__main__":
    opening()
    examples()
    print("bits shapes above-65536 left-spine")
    search()
