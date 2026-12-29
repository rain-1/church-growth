"""Report 471b. Check the exact input and open identities of rule 3."""
import csv
from pathlib import Path
from relay49 import contract, lift, pair
from verify_61 import M, app, encode, parse, require, step

T = (((app(1, (2, 3), M),),),)
J = T, T
Z = app(J, T, T)
A = app(M, J, T)
R = T, J
L = ((1, (1, T)),)
SOURCE = ((app(1, 1),), L)


def K(x):
    return (app(1, lift(x), M),)


def head_to(u, goal):
    for i in range(80):
        if u == goal:
            return i
        h, path = u, ()
        while pair(h[0]):
            h, path = h[0], path + (0,)
        u = contract(u, path)
    raise ValueError("missed target")


def check():
    with (Path(__file__).resolve().parent/"results/orders60.tsv").open(encoding="utf-8") as file:
        row = list(csv.DictReader(file, delimiter="\t"))[1]
    require(row["rule"] == "3" and parse(row["source"]) == SOURCE and
            len(encode(SOURCE)) == 57, "row")
    arg = app(L, T, T, J)
    t = SOURCE
    for _ in range(6):
        t = step(t)
    require(t == (app(1, arg, M),), "outer binder")
    g = app(R, M, J, J, M)
    p = app(A, (A, M), J)
    print("launch", head_to(arg, app(p, g, M)))
    print("repeat", head_to(g, (p, M)))
    print("Z", head_to(Z, K((M, J))))
    print("A", head_to(A, K(Z)))
    print("double", head_to((K(Z), (K(Z), M)), app(Z, (Z, M), Z, M)))
    x = 1
    print("J", head_to((J, x), K((x, T))))
    print("K to T", head_to((K(x), T), K((M, x))))
    # Two J calls return K(K(M (x T))). Reduce the payload under K.
    first = K((x, T))
    u = K((first, T))
    for _ in range(3):
        h, path = u[0][0][1], (0, 0, 1)
        while pair(h[0]):
            h, path = h[0], path + (0,)
        u = contract(u, path)
    require(u == K(K((M, (x, T)))), "J pair")


if __name__ == "__main__":
    check()
