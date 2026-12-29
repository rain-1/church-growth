"""Report 472b. Literal and schematic contractions for 57-bit row 5."""
from pathlib import Path
import csv

from relay49 import contract, pair, power
from verify_61 import M, app, encode, parse, require, step

T = (((app(2, M, 1, 3),),),)
D = T, T
A = T, D
B = A, T
X = ((1, (1, T)),)
TABLE = Path(__file__).parent / "results" / "orders60.tsv"


def head(t):
    path = ()
    while pair(t[0]):
        path += (0,)
        t = t[0]
    return path


def reach(t, goal):
    for i in range(250):
        if t == goal:
            return i
        t = contract(t, head(t))
    raise ValueError("missed target")


def check():
    with TABLE.open() as f:
        row = list(csv.DictReader(f, delimiter="\t"))[4]
    src = ((app(1, 1),), X)
    require(row["rule"] == "54" and len(row["source"]) == 57 and
            parse(row["source"]) == src and encode(src) == row["source"], "row 5")
    h = step(step(step(src)))
    h = contract(contract(h, (0,)), (1, 0))
    require(h == (A, B), "common opening")
    u = step(step(h))
    require(u == (app(B, M, 1, D),), "under one binder")
    prefix = app(M, M, M, T, M, T, M, T, 1, T, D)
    print("under binder", reach(u[0], prefix))

    # Use free variables for the payloads and operands.
    for n in range(2, 20):
        endpoint = app(2, M, M, 1, *([M, 1]*(n-2)), 3, 1)
        require(reach((power((T, 1), n, 2), 3), endpoint) == 3*n, "copies")
    print("positive", reach(app(T, 1, M, M), app(M, M, M, 1)))
    print("second T", reach(app(T, M, M, 1), app(M, M, 1, M)))
    print("first T", reach(app(T, 1, (T, 2), 3), app(M, M, 3, 2, 1)))
    print("neutral", reach(app(T, 1, 2, 3), app(2, M, 3, 1)))


if __name__ == "__main__":
    check()
