"""Finite replay checks for the 35-bit arguments of report 485."""
import csv
from pathlib import Path

import blc
import ranges
from atlas import numeral
from blocks_bound import named
from shortlist35 import literal, nf

SOURCES = {
    4037259: r"\m.m D (\a.m (\b.b (\c.a)))",
    4037262: r"\m.m D (\a.m (\b.a (\c.b)))",
    4061488: r"\m.(\a.a (m a)) (\a.a (\b.a (\c.b)))",
    4069716: r"\m.(\a.m a a) (\a.a (\b.a (\c.b)))",
    5036679: r"\m.m (\a.a (\b\c.c (\d.b) b)) m",
    5036683: r"\m.m (\a.a (\b\c.b (\d.c) b)) m",
    5036830: r"\m.m (\a.a (\b.a (\c.c (\d.b)))) m",
    5036834: r"\m.m (\a.a (\b.a (\c.b (\d.c)))) m",
    5037008: r"\m.m (\a.a (\b.b a (\c\d.b))) m",
    5037272: r"\m.m (\a.a (\b.a (\c\d.b) b)) m",
    5041805: r"\m.m (\a.a m (\b\c\d.d b)) m",
    5466698: r"D (\m\a.m (a m) K)",
    5466914: r"D (\m\a.a m I (\b.m))",
}


def hit(rank, n):
    """Predicted literal index, or None for a miss under full beta."""
    if rank not in SOURCES or n < 0:
        raise ValueError((rank, n))
    if rank == 5037008:
        return n if n % 10 == 0 else None
    if rank == 5466914:
        return 0 if n == 1 or n > 0 and n % 3 == 0 else None
    if rank in (4061488, 4069716, 5466698):
        return None
    return 0 if n == 0 else None


def checks():
    folder = Path(__file__).parent / "results/round482"
    with (folder / "total.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f) if r["bits"] == "35"}
    for rank, s in SOURCES.items():
        t = named(s)
        assert blc.encode(t) == rows[rank]["program"] == ranges.program(35, rank), rank
        end = 3 if rank not in (5466698, 5466914) else 7
        for n in range(end):
            assert literal(nf((t, numeral(n)))) == hit(rank, n), (rank, n)
    k = named("K")
    t = named(r"\m\a.m (a m) K")
    y = [k]
    for _ in range(6):
        y.append((t, y[-1]))
    for a in y[1:]:
        for b in y:
            assert nf((a, b)) == nf((k, k))
    print("New bounds relative to round 482")
    for rank, s in SOURCES.items():
        print(rank, rows[rank]["bound"], "-> below_L", blc.encode(named(s)))


if __name__ == "__main__":
    checks()
