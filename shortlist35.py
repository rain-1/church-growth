"""Reproduce the shortlist entries and beta checks from report 481.

The rank is only a key into the archive. Build each source independently
from a named term. Finite reductions check the small cases and induction
identities. The tail claims are hand proofs, never timeout classifications.
"""
import csv
from pathlib import Path

import blc
import ranges
from atlas import numeral
from blocks_bound import named
from last_loss import contract
from symbolic import app, lam

BODIES = {
    4440164: r"m (\a\b.b a b) m D",
    4594194: r"m (\a.m (a R)) (\a.m)",
    4594715: r"m (\a.m a R) (\a.m)",
    4706286: r"m (\a\b.a a b (\c.b)) I",
    4707035: r"m (\a.a (\b\c.a c b)) I",
    5029547: r"m (\a\b\c.a (a c) b) m",
    5029627: r"m (\a\b\c.a a c b) m",
    5036625: r"m (\a.a (\b\c.b c (\d.b))) m",
    5036643: r"m (\a.a (\b\c.a c (\d.c))) m",
    5037073: r"m (\a.a (\b.a m (b b))) m",
    5041462: r"m (\a.a a (\b\c.b (c c))) m",
    5048872: r"m (\a.a (\b\c\d.b c) a) m",
    5169788: r"m (\a\b\c.a c b) I m",
    5199727: r"m (\a.a (a R)) m m",
    5200156: r"m (\a.a a R) m m",
}


def source(rank):
    return named("\\m." + BODIES[rank].replace("R", r"(\b\c.c b)"))


def hit(rank, n):
    """Theorem of 481. Return numeral index or None on a miss of either kind."""
    if rank not in BODIES or n < 0:
        raise ValueError((rank, n))
    if rank == 5169788:
        return n if n % 2 == 0 else None
    if rank in (4594194, 4594715):
        return 1 if n == 1 else None
    if rank == 4707035:
        return 1 if n > 0 and n % 4 == 0 else None
    if rank in (4440164, 4706286, 5199727, 5200156):
        return None
    return 0 if n == 0 else None


def nf(t):
    for _ in range(12000):
        u = contract(t)
        if u is None:
            return t
        t = u
    raise RuntimeError("test exceeded reduction budget")


def literal(t):
    if not (lam(t) and lam(t[0])):
        return None
    z = t[0][0]
    k = 0
    while app(z) and z[0] == 1:
        k += 1
        z = z[1]
    return k if z == 0 else None


def checks():
    with (Path(__file__).parent / "results/partial37/next35.csv").open() as f:
        rows = {int(r["rank"]): r["program"] for r in csv.DictReader(f)}
    for rank in BODIES:
        t = source(rank)
        assert blc.encode(t) == rows[rank] == ranges.program(35, rank), rank
        end = 2 if rank in (4440164, 5037073, 5041462) else 3
        if rank in (4707035, 5169788, 5048872):
            end = 9
        for n in range(end):
            assert literal(nf((t, numeral(n)))) == hit(rank, n), (rank, n)

    # The open reversal identities and the four-state orbit.
    r = named(r"\b\c.c b")
    u = [r]
    for _ in range(7):
        u.append((r, u[-1]))
    for i, a in enumerate(u):
        for j, b in enumerate(u[:-1]):
            k = i-j if i > j else j-i+1
            assert nf((a, b)) == nf(u[k])
    f = named(r"\a.a (\b\c.a c b)")
    e = named(r"\b\c.b c")
    orbit = [r, (r, e), named(r"\c.c (\a\b.a b) (\a\b.a b)"), e]
    for a, b in zip(orbit, orbit[1:]+orbit[:1]):
        assert nf((f, a)) == nf(b)

    # Two triangular closures.
    p = named(r"\b\c.b c (\d.b)")
    k = named("K")
    a = p
    for _ in range(6):
        a = p, a
        assert nf((a, (k, (k, a)))) == nf((p, p))
    for i in range(1, 7):
        x = named(r"\b.b" + i * r" (\c.b)")
        assert nf((x, x)) == x
        a = x
        for _ in range(i):
            a = a,
            assert nf((x, a)) == x


if __name__ == "__main__":
    checks()
    print("BLC, small inputs and induction identities checked.")
    for row in BODIES:
        print(row, blc.encode(source(row)), [hit(row, n) for n in range(7)])
