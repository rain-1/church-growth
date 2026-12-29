"""Report 473. Replay the eight launches, plus schematic applications."""
import csv
from pathlib import Path
from relay49 import contract, power
from verify_61 import M, app, closed, encode, parse, require, step

TEMPLATE = {
    16: (0, (1, (2, (3, M)))),
    17: (10, (1, (3, (2, M)))),
    18: (3, app(1, (2, 3), M)),
    19: (5, (1, (2, (M, 3)))),
    20: (8, app(1, (2, M), 3)),
    21: (9, app(1, 2, M, 3)),
    22: (13, app(1, (3, 2), M)),
    23: (16, (1, app(3, M, 2))),
}


def reach(t, goal):
    for i in range(250):
        if t == goal:
            return i
        t = step(t)
    raise ValueError("unreached launch")


def open_steps(t, expect, k):
    for _ in range(k):
        h, path = t, ()
        while len(h[0]) == 2:
            h, path = h[0], path + (0,)
        t = contract(t, path)
    require(t == expect, 'open step')


def launch(i, T, L):
    D = M, M
    if i < 18:
        return app(T, L, (T, (T, L)))
    if i == 18:
        return app(power(M, 4, T), M, power(M, 3, T), M, M, M)
    if i == 19:
        return app(T, (M, T), (T, power(M, 2, T)))
    if i == 20:
        return app(M, D, M, D, M, T)
    if i == 21:
        return app(M, M, M, M, T)
    if i == 22:
        A = T, M
        B = app(T, T, M)
        R = app(T, (T, T), M)
        S = app(T, R, M)
        G = app(R, (R, S), M)
        return app(M, *([D, M]*8), M, A, M, M, M, B, M, G, M)
    return app(T, (D, T), app(T, M, T))


def check():
    with (Path(__file__).parent / 'results/orders60.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for i, (rule, b) in TEMPLATE.items():
        T = (((b,),),)
        L = ((1, (T, 1)),) if i < 18 else (app(1, T, 1),)
        src = (((1, 1),), L)
        row = rows[i-1]
        bits = row["source"]
        require(len(bits) == 57 and int(row["rule"]) == rule, "row")
        require(closed(src) and parse(bits) == src and encode(src) == bits, "source")
        k = reach(src, launch(i, T, L))
        # Check each schematic T g f y rule with three distinct free variables.
        open_steps(app(T, 3, 2, 1), b, 3)
        print(i, rule, k, bits)


if __name__ == "__main__":
    check()
