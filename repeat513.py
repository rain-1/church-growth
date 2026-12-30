"""Collapse a word generated inside an append loop. See report 513."""
import argparse
import csv
from math import lcm

import blc
from clear511 import prove as clear
from frames502 import split, join
from last_loss import contract
from negative42 import free as open_term
from orbit510 import analyze, prove as orbit
from peel508 import prove as peel
from residue509 import prove as phase
from round507 import ROOT, BASE, publish
from screen37 import simplify
from symbolic import app, lam, free, replace, small, I


class Stop(Exception):
    pass


def clock(t, d=0):
    return t == d or app(t) and clock(t[0], d) and clock(t[1], d)


def normal(t):
    # The input is an uninterpreted free variable throughout both orbits.
    for _ in range(120):
        if not small(t, 180):
            raise Stop
        v = contract(t)
        if v is None:
            return t
        t = v
    raise Stop


def cycle(seed, word):
    x = normal(seed)
    seen = []
    for _ in range(13):
        if x in seen:
            return tuple(seen[seen.index(x):]), seen.index(x)
        seen.append(x)
        x = normal(join(x, word))
    raise Stop


def fold(t):
    if not (app(t) and app(t[0]) and clock(t[0][0])):
        return
    (_, step), seed = t
    if not (lam(step) and app(step[0]) and step[0][0] == 0
            and not free(step[0][1])):
        return
    b = replace(step[0][1], I)
    if not (lam(b) and lam(b[0])):
        return
    h, args = split(b[0][0])
    if h != 1 or len(args) < 2 or args[0] != 0:
        return
    if any(free(w, 1) for w in args[1:]):
        return
    word = tuple(replace(replace(w, I, 1), b) for w in args[1:])
    j = 0
    while lam(seed):
        seed = seed[0]
        j += 1
    if j > 12 or not clock(seed, j):
        return
    # j erasures and three B's. Both remaining counts reach the cycles.
    inner, skip = cycle((b, b), word)
    outer = [cycle(x, (b,)) for x in inner]
    period = lcm(len(inner), *(len(xs) for xs, _ in outer))
    # If both clocks are n, retain their phase relation exactly.
    if seed == j and t[0][0] == 0 and period <= 120:
        result = []
        for n in range(period):
            xs, pre = outer[(n-skip) % len(inner)]
            result.append(xs[(n-j-3-pre) % len(xs)])
        return True, result
    return False, sorted({x for xs, _ in outer for x in xs}, key=repr)


def variants(t):
    if v := fold(t):
        yield v
    if app(t):
        a, b = t
        for exact, xs in variants(a):
            yield exact, [(x, b) for x in xs]
        for exact, ys in variants(b):
            yield exact, [(a, y) for y in ys]


def judge(t):
    # 'm' means no hit (or a proved bottom), 'n' means the original input.
    # '?' denotes a computable upper bound with unknown exact score.
    verdict = analyze((t,))
    if verdict == [(0, 1, "n")]:
        return "n"
    if verdict in ([(0, 1, "miss")], [(0, 1, "bottom")]):
        return "m"
    if not open_term(t):
        return "?"
    if app(t) and clock(t[0]) and lam(t[1]):
        body = t[1][0]
        if split(body)[0] == 0:
            return "m"  # on a fresh variable keeps a variable head
        if lam(body):
            h, args = split(body[0])
            if h == 1 and all(not free(a, 1) for a in args):
                if len(args) > 1 or len(args) == 1 and lam(args[0]):
                    return "m"
                return "?"  # at most one occurrence of the first parameter
    if any(solver((t,)) for solver in (clear, peel, orbit, phase)):
        return "?"


def prove(b):
    if open_term(b):
        raise ValueError("closed sources only")
    for x in dict.fromkeys((b, simplify(b))):
        if lam(x):
            try:
                for exact, xs in variants(x[0]):
                    proof = {u: judge(u) for u in set(xs)}
                    if not all(proof.values()):
                        continue
                    if exact:
                        word = "".join(proof[t] for t in xs)
                        for i in range(1, len(word)+1):
                            if word[:i] * (len(word)//i) == word:
                                return "period-" + word[:i]
                    return f"cycles-{len(xs)}"
            except (Stop, RecursionError):
                continue


def run(write):
    results = []
    for n in range(38,42):
        residual, solved = [], []
        with (ROOT / "round507" / f"open{n}.csv").open() as f:
            rows = csv.reader(f)
            if tuple(next(rows)) != BASE:
                raise ValueError("bad header")
            for row in rows:
                if label := prove(blc.parse(row[1])):
                    print(n, row[0], label, row[2])
                    solved.append([n, *row, label])
                else:
                    residual.append(row)
        print(n, len(residual), "open")
        results.extend(solved)
        if solved:
            publish(f"after513-{n}", BASE, residual, write)
    publish("proofs513", ("bits", *BASE, "label"), results, write)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    run(p.parse_args().write)
