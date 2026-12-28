"""Finite checks for report 392. Run with an optional candidate list from latent49.cpp."""
from pathlib import Path
import argparse
from tick_census import normalize
from verify_61 import M, app, closed, encode, parse, require, step

CASES = {
    "A": ("0100010110101000000101110100101110000111100011010", 158),
    "B": ("0100011010000001011100101110001011000011100111010", 96),
    "C": ("0100011010000101011000001010000111000011100111010", 9),
    "D": ("0100011010000110000111000010111100010011100111010", 144),
    "E": ("0100011010000110011001100000011100111001111000110", 120),
}

I = (1,)
Z = (I,)
K = ((2,),)
DELTA = ((1, 1),)


def it(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def church(n):
    return ((it(2, n, 1),),)


def builder(r):
    # lambda x. x^[r] (lambda f y. f (f (x (lambda z. y))))
    return (it(1, r, ((it(2, 2, (3, (2,))),),)),)


def repeat_binder(n, x):
    for _ in range(n):
        x = (x,)
    return x


def length(r):
    t = 2 ** (r * 2**r) - 1
    return (2*r + 3)*t + 25 - 2*r


def verify():
    terms = {}
    for case, (bits, _) in CASES.items():
        t = parse(bits)
        require(len(bits) == 49 and closed(t) and encode(t) == bits, "source " + case)
        require(encode(M) not in bits, "literal two")
        terms[case] = t
    ha = ((app(2, 1, app(2, ((3, (2,)),), 1)),),)
    hb = ((app(2, app(2, I, 2), (it(2, 2, 1),)),),)
    wc = (app(1, Z, 1, ((2, (it(2, 2, 1),)),)),)
    wd = ((1, ((2, (app(3, I, it(2, 2, 1)),)),)),)
    require(terms["A"] == ((app(1, 1, 1),), ha), "A spelling")
    for case, kernel in zip("BCDE", [hb, wc, wd, builder(3)]):
        require(terms[case] == (DELTA, kernel), case + " spelling")
        require(step(terms[case]) == (kernel, kernel), case + " start")
    require(normalize(((ha, (K, 1)),)) == M, "A latent two")
    require(normalize((hb, I)) == M and normalize((wd, I)) == M, "B/D latent two")
    require(normalize((wc, Z)) == I and normalize((wc, I)) == M, "C seed steps")
    for n in (1, 2, 3):
        q = church(n)
        require(normalize((hb, q), 2_000_000) == church(2*n**n), "B arithmetic")
        require(normalize((wc, q)) == church(2*n), "C arithmetic")
        require(normalize((wd, q), 2_000_000) == church((2*n)**n), "D arithmetic")
    v = ((it(2, 2, (K, 1)),),)
    for r in range(1, 7):
        w = builder(r)
        require(normalize(((w, (K, 1)),)) == I, "E constant")
        if r <= 2:
            require(normalize((w, M), 5_000_000) == normalize((it(v, 2**r, 1),), 5_000_000),
                    "E power")
        require(normalize((it(v, r, v))) == repeat_binder(2**r, 2**r), "E constant tower")
    for r, size in [(1, 37), (2, 769)]:
        nf = normalize((DELTA, builder(r)), 5_000_000)
        require(len(encode(nf)) == size, "E small examples")
    require(length(3) == 150994954, "E arithmetic")
    print("Five source spellings checked. E has", length(3), "normal-form bits by the formula.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidates", type=Path, nargs="?")
    parser.add_argument("--sweep", action="store_true", help="check the public 27,085-row screen")
    args = parser.parse_args()
    path = args.candidates
    if args.sweep:
        require(path is not None, "pass the public probe results")
    if path:
        rows = [(bits, int(n)) for bits, n in map(str.split, path.read_text().splitlines())]
        if args.sweep:
            from hashlib import sha256
            expected = "0e06b178f572e891d2f0fcb0edee603e7c160cee60caf8bdf24eaa4c03de2c33"
            require(len(rows) == 32 and sha256(path.read_bytes()).hexdigest() == expected,
                    "different sweep results")
            require(set(CASES.values()) <= set(rows), "missing case")
        else:
            require(rows == list(CASES.values()), "different probe outputs")
    verify()
