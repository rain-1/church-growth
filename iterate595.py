"""Six numerical domains and a diagonal divergence rule. Report 595.

Only the diagonal family is inferred by prove(). The exact verdicts implement
the hand arguments. The replay checks syntax, earlier prover coverage, small
normal forms and the reductions before the giant output, without expanding it.
"""
import csv
from pathlib import Path

import blc
import ranges
from atlas import numeral
from blocks_bound import named
from last_loss import contract
from proof37 import homogeneous
from shortlist35 import nf, literal
from symbolic import D, K, app, lam

BODIES = {
    3997061: r"(\a.a (\b.a)) (m (\a.a m (\b.a)))",
    4593776: r"m (\a.a (\b.a (\c.c b))) (\a.m)",
    5031454: r"m (\a\b.a (a a b b)) m",
    5037222: r"m (\a.a (\b.b m b a)) m",
    5048879: r"m (\a.a (\b\c.c (b c)) a) m",
    5199322: r"m (\a\b.b a D) m m",
}


def source(rank):
    return named("\\m." + BODIES[rank])


def verdict(rank, n):
    """Exact numerical index, a normalizing miss, or kind of divergence."""
    if rank not in BODIES or n < 0:
        raise ValueError((rank, n))
    if rank == 3997061:
        return 0 if n == 0 else ("miss" if n % 3 else "wh-diverge")
    if rank == 4593776:
        return 1 if n == 1 else ("miss" if n < 4 else "wh-diverge")
    if rank == 5199322:
        return "miss" if n < 3 else "wh-diverge"
    if n < 2:
        return n if n == 0 else "miss"
    return "nf-diverge" if rank == 5031454 else "wh-diverge"


def prove(f):
    """Recognize X_h V with a homogeneous clock, seed and probe plus suffix.

    For each n >= 3, X_{i+1} b = b X_i [E]_d and E x = x [x]_r,
    where both d and r are positive. Report 595 proves WH divergence.
    """
    if not lam(f):
        return
    t = f[0]
    while app(t):
        head, probe = t
        t = head
        if not (homogeneous(probe) and app(head) and homogeneous(head[1])):
            continue
        top = head[0]
        if not (app(top) and homogeneous(top[0])):
            continue
        step = top[1]
        if not (lam(step) and lam(step[0])):
            continue
        body = step[0][0]
        if not (app(body) and lam(body[1])):
            continue
        e = body[1]
        v = e[0]
        if not app(v):
            continue
        while app(v) and v[1] == 0:
            v = v[0]
        while app(body) and body[1] == e:
            body = body[0]
        if v == 0 and body == (0, 1):
            return "diagonal-wh-3"


def checks():
    import round507
    import round514
    import round521

    with (Path(__file__).parent / "results/round488/open.csv").open() as f:
        rows = {int(r["rank"]): r["program"] for r in csv.DictReader(f)
                if r["bits"] == "35"}
    portfolio = round507.RULES | round514.RULES | round521.RULES
    for rank in BODIES:
        f = source(rank)
        assert blc.encode(f) == rows[rank] == ranges.program(35, rank)
        hits = [k for k, rule in portfolio.items() if rule(f)]
        assert bool(hits) == (rank != 5199322)
        assert bool(prove(f)) == (rank == 5199322)
        print(rank, *hits, prove(f) or "", [verdict(rank, n) for n in range(7)])
        for n in range(6):
            outcome = verdict(rank, n)
            if outcome in ("nf-diverge", "wh-diverge") or (rank, n) == (5199322, 2):
                continue
            y = nf((f, numeral(n)))
            assert literal(y) == (None if outcome == "miss" else outcome)
            if rank == 3997061 and n >= 2:
                assert y == nf((K, (K, numeral(n))))

    # Check X_1 Delta = C_4 Delta at n=2 and stop before expanding the
    # final four self-powers. Check both X_i X_i steps with a rigid seed.
    x = named(r"\a\b.b a D")
    m = numeral(2)
    assert nf(((x, m), D)) == nf((numeral(4), D))
    for j in (1, 2, 3):
        for d in (1, 2, 3):
            e = r" (\x.x" + " x" * j + ")"
            step = named(r"\a\b.b a" + e * d)
            term = named(r"\m.(m m) (\a\b.b a" + e * d + ") (m m) m I")
            assert prove(term) == "diagonal-wh-3"
            u = 0
            for _ in range(4):
                v = step, u
                z = u, u
                for _ in range(2 * d):
                    z = z, named(e)
                w = v, v
                for _ in range(4):
                    w = contract(w)
                assert w == z
                u = v
    for body in (r"m (\a\b.b a I) m m", r"m (\a\b.b a D I) m m",
                 r"m (\a\b.b a D) m Z", r"m (\a\b.a b D) m m"):
        assert not prove(named("\\m." + body))
    print("Source, normal form and diagonal checks passed.")


if __name__ == "__main__":
    checks()
