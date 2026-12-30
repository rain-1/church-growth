"""Audit right/arrow proofs for fast growth, reports/491-reset.md."""
from collections import Counter
import csv
import gzip
from pathlib import Path

import arrows41
import blc
from blocks_bound import named
from clocks34 import tree
from ranges import program
from symbolic import I, app, free, lam, replace
from tier35 import simplify
import word_budget33

R = named(r"\m.m (\a\b\c.c a b c) m m m")
RESET = named(r"\m.m (\a\b\c.c a b m) m m m")
H = named(r"\a\b\c.c a b c")
Z = ((0,),)
N, P, T = range(3)


def check_type(t, env, target):
    """Fixed expressions on numbers, routines and transformers of routines."""
    if type(t) == int:
        return env[t] in (N, target)
    if lam(t):
        return target > N and check_type(t[0], (target-1,) + env, target-1)
    if target > N and check_type(t, env, N):
        return True
    a, b = t
    if target < T and check_type(a, env, target+1) and check_type(b, env, target):
        return True
    # Positive iteration of one fixed step. The carried state is below target.
    if target > N and check_type(a, env, N) and check_type(b, env, target):
        return True
    # A numeral repeating a constant can discard even an untyped operand.
    if app(a) and lam(a[1]) and not free(a[1][0]) and check_type(a[0], env, N):
        return check_type(a[1][0], (None,) + env, target)
    return False


def unpack(t):
    while app(t) and tree(t[0]):
        t = t[1]
    return t


def lower(t, allow_cut=True):
    """Assume m=C_n for n >= 2. Return a first-order numerical recipe or None."""
    if not (app(t) and tree(t[1])):
        return
    left = unpack(t[0])
    if not (app(left) and app(left[0])):
        return
    (loop, base), seed = left
    step = unpack(loop)
    if allow_cut and step != loop and lam(step) and not free(step[0]):
        cut = replace(step[0], base)
        # One call erases the seed and the result is independent of every later call.
        # Only strip this exact outer context.
        if left == t[0] and lam(cut):
            short = simplify(((cut, seed), t[1]))
            if app(short) and tree(short[1]) and lower(short[0], allow_cut=False):
                return "erase"
    if step == loop or not lam(step) or not lam(step[0]):
        return
    if not (tree(base) or base in (I, Z)) or not check_type(seed, (N,), P):
        return
    body = step[0][0]
    if step == H and (seed == I or seed == (1,)) and tree(base):
        return "stable-seed"
    if app(body) and body[0] == 1 and check_type(body[1], (P, None, N), P):
        return "precompose"
    if check_type(body, (None, T, N), P):
        return "constant"


def classify(f):
    g = simplify(f)
    if g == R:
        return "R"
    if g == RESET:
        return "reset"
    for t in (f, g):
        if lam(t) and (proof := lower(t[0])):
            return proof
    for t in (f, g):
        for right in (False, True):
            def ok(parity):
                return arrows41.prove(t, right=right, max_order=1, parity=parity)
            if ok(None) or ok(0) and ok(1):
                return "first-order"
        if word_budget33.prove(t, pack=True) or word_budget33.prove(t):
            return "word"


def rows(bits):
    path = Path(__file__).parent / "results" / str(bits) / "proofs.csv.gz"
    with gzip.open(path, 'rt') as stream:
        for r in csv.DictReader(stream):
            if r["proof"] not in ("arrow", "right"):
                continue
            assert r["always"] == "yes"
            assert program(bits, int(r["rank"])) == r["source"]
            f = blc.parse(r["source"])
            yield r, f, classify(f)


def audit():
    counts = {}
    exceptional = {}
    for bits, expected in zip(range(41, 45), (16, 32, 114, 250)):
        seen, count = set(), Counter()
        for row, f, proof in rows(bits):
            rank = int(row["rank"])
            assert rank not in seen and proof, (bits, rank)
            seen.add(rank)
            count[proof] += 1
            if proof in ("R", "reset"):
                exceptional[bits, rank] = proof
        assert len(seen) == expected
        counts[bits] = count
    assert exceptional == {(41, 212276627): "R", (44, 1381181561): "reset"}
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for bits, count in audit().items():
        print(bits, count)
