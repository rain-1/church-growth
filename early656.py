"""Pointwise comparison certificates for unplaced programs through 24 bits.

The generic rules accept unapplied composition powers only. The finite
exceptions are exact sources. See report 656 for their proofs.
"""

import csv
import gzip
from collections import Counter
from pathlib import Path

import blc
import positive
from partial29 import display

WINNER = "0001010110100001101010"
K = ((1,),)
DATA = Path("results/order32")


def app(t):
    return isinstance(t, tuple) and len(t) == 2


def lam(t):
    return isinstance(t, tuple) and len(t) == 1


def passive(t, env):
    """Synthesize a size-safe class for one update, or None.

    Z is neutral, P passive, V either with optional unused binders.
    N is a fixed tree of numerals. W adds a fixed numerical tree’s count of unused binders.
    E is just a normalizable inert argument.
    """
    if isinstance(t, int):
        return env[t]
    if lam(t):
        if not positive.free(t) and positive.affine(t):
            return "K" if t == K else "E"
        if 0 not in positive.free(t[0]):
            v = passive(t[0], (None,) + env)
            if v is not None:
                return "V" if v in ("Z", "P", "V") else "E"
        return
    f = passive(t[0], env)
    x = passive(t[1], env)
    if f is None or x is None:
        return
    if f in ("Z", "P"):
        return "Z"
    if f == "V":
        return "V"
    if f == "W" and x in ("Z", "P", "V"):
        return "V"
    if f == "N":
        return {"N": "N", "K": "W", "Z": "P", "P": "P", "V": "V"}.get(x)


def bare(t):
    if not lam(t):
        return
    u = t[0]
    env = ("N",)
    while lam(u):
        u = u[0]
        env = ("Z",) + env
    if not app(u):
        return
    op, f = u
    m = len(env) - 1
    if op == m and app(f) and f[0] == m:
        f = f[1]
    elif op not in (m, (m, m)):
        return
    if not lam(f):
        return
    if not positive.free(f) and positive.affine(f):
        return "affine"
    for targets in (("Z",), ("P", "Z"), ("V", "Z", "P")):
        # A neutral works in the P rule as well. If the result first
        # becomes a waiting passive context the same mode applies again.
        if all(passive(f[0], (q,) + env) in targets for q in targets):
            return "passive"
    return None


DIRECT = {
    "arrow": (
        "m(λab.b(am))",
        "m(λab.b(ma))",
        "m(λab.a(bm))",
        "m(λab.a(mb))",
        "m(λab.m(ba))",
        "m(λab.m(ab))",
        "m(λab.abm)",
        "m(λab.mba)",
        "m(λab.amb)",
        "m(λab.mab)",
        "m(λabc.c(ac))",
        "m(λabc.a(cc))",
        "m(λabc.acc)",
        "m(λab.b(a(λc.b)))",
        "m(λab.a(b(λc.b)))",
        "m(λab.ab(λc.b))",
        "m(λab.a(λc.b)b)",
    ),
    "seed": (
        "m(λab.ma)m",
        "m(λa.a(λbc.b))m",
        "m(m(λabc.a)m)",
        "m(λa.aa)m(λa.a)",
        "m(λabc.ac)m",
        "m(λab.a(λc.b))m",
        "m(λabc.a)mm",
    ),
    "power": (
        "m(m(λa.am)m)",
        "m(λa.am)(λab.b)",
        "m(λa.am)(mm)",
        "mm(λa.am)m",
        "m(λa.am)mm",
        "m(λa.am)(λab.a)",
        "m(λa.aa)(λab.m)",
    ),
}
SPECIAL = {"(λm." + body + ")": tag for tag, seq in DIRECT.items() for body in seq}
SPECIAL.update(
    {
        "(λma." + body + ")": "seed"
        for body in ("m(λb.ba)m", "m(λb.bb)(λb.a)", "m(λb.ba)(λb.b)")
    }
)


def classify(t):
    if positive.free(t):
        return None
    rule = bare(t)
    if rule:
        return rule
    if len(blc.encode(t)) <= 24:
        return SPECIAL.get(display(t))


def audit():
    with (DATA / "laws.csv").open() as f:
        laws = {r["law"]: r for r in csv.DictReader(f) if len(r["shortest"]) <= 24}
    top = laws["6338"]
    assert top["shortest"] == WINNER and top["period"] == "1"
    assert all(
        max(map(int, r["branch_ranks"].split())) < int(top["branch_ranks"])
        for r in laws.values()
        if r != top
    )
    counts = Counter()
    seen = set()
    lengths = Counter()
    leaders = []
    with gzip.open(DATA / "programs.csv.gz", "rt") as f:
        for r in csv.DictReader(f):
            bits = r["program"]
            if len(bits) > 24:
                continue
            assert bits not in seen and blc.encode(blc.parse(bits)) == bits
            seen.add(bits)
            lengths[len(bits)] += 1
            if r["law"]:
                assert r["law"] in laws
            if r["law"] == "6338":
                leaders.append(bits)
            if r["domain"] == "finite" or r["law"]:
                continue
            rule = classify(blc.parse(bits))
            if not rule:
                raise ValueError(bits, display(blc.parse(bits)))
            counts[len(bits), rule] += 1
    for n in range(4, 25):
        assert lengths[n] == blc.count("bits", n)
    assert leaders == [WINNER]
    return counts, leaders


if __name__ == "__main__":
    print(audit())
