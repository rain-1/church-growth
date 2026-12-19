"""Replayable searches on distinct open reducts. See reports 94–96."""

import csv
import signal
import sys
from collections import Counter
from multiprocessing import Pool

import blc
import dag38
import numerals
import tier35
from census40 import WORK, out
from prove44 import stop


def cases():
    cases = {}
    for n in range(39, 45):
        with (out(n) / "frontier.csv").open() as f:
            for row in csv.DictReader(f):
                b = row["program"]
                if n < 41:
                    key = blc.encode(tier35.simplify(blc.parse(b)))
                else:
                    key = row["reduct"]
                cases.setdefault(key, b)
    return cases


def points(f):
    for n in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14):
        if numerals.concrete(f, n, 450) is False:
            return "no", "spine450", n
    for cap, mod in ((8, 12), (5, 2), (18, 6)):
        for n in (4, 3, 2, 1, 0, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18):
            if dag38.classify(f, n, cap, mod, 350) == "-":
                return "no", f"point-{cap}-{mod}", n


def clocks(f):
    # For 4^4, keep the full height and then compress larger numbers.
    for n, cap in ((4, 257), (3, 28), (2, 5), (5, 126), (6, 37), (8, 65), (10, 101)):
        if dag38.classify(f, n, cap, 12, 400000) == "-":
            return "no", f"clock-{cap}", n


def attempt(job):
    name, bits = job
    f = blc.parse(bits)
    try:
        signal.signal(signal.SIGVTALRM, stop)
        # Decline large searches on hard terms. Never infer from timeout.
        signal.setitimer(signal.ITIMER_VIRTUAL, limits[name] if len(bits) > 40 else 1.0)
        try:
            return searches[name](f)
        finally:
            signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    except (TimeoutError, RecursionError, OverflowError):
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def forget(f):
    import forget44

    for n in (0, 1, 2, 3, 4, 5):
        if numerals.concrete(f, n, 300) is True:
            continue
        if rule := forget44.prove(f, n):
            return "no", rule, n


def structural(f):
    import pairs44

    if (rule := pairs44.decide(f)) and all(
        numerals.concrete(f, n, 10000) is True or dag38.classify(f, n, 40) == "+" for n in (0, 1)
    ):
        return "yes", rule, 2


def raw(f):
    import atlas
    import forget44
    import tail_flow

    for n in (0, 1, 2, 3, 4):
        if numerals.concrete(f, n, 300) is True:
            continue
        if rule := forget44.prove(f, n):
            return "no", "raw-" + rule, n
        for mode, depth in [(1, 3), (3, 2), (2, 2)]:
            if tail_flow.analyze((f, atlas.numeral(n)), depth, 2500, mode):
                return "no", f"raw-context-{mode}-{depth}", n
        break


def contexts(f):
    import atlas
    import tail_flow

    for n in (0, 1, 2, 3, 4, 5):
        if numerals.concrete(f, n, 360) is True or dag38.classify(f, n, 8, 12, 500) == "+":
            continue
        for mode, depth in [(1, 5), (3, 4), (1, 8), (2, 5), (0, 3)]:
            if tail_flow.analyze((f, atlas.numeral(n)), depth, 4500, mode):
                return "no", f"raw-context-{mode}-{depth}", n
        break


def slice_term(f, n, k):
    import atlas
    from symbolic import app, replace, small

    t = f, atlas.numeral(n)
    args = []
    for _ in range(k):
        while app(t):
            t, x = t
            args.append(x)
        if not args:
            return
        t = replace(t[0], args.pop())
        if not small(t, 140):
            return
    while args:
        t = t, args.pop()
    if small(t, 180):
        return t


def peel(f):
    import tail_flow

    for n in (0, 1, 2, 3, 4, 5, 6):
        if numerals.concrete(f, n, 450) is True or dag38.classify(f, n, 10, 12, 1200) == "+":
            continue
        for k in (3, 1, 7):
            t = slice_term(f, n, k)
            if t:
                for mode, depth in [(1, 3), (3, 3), (1, 6)]:
                    if tail_flow.analyze(t, depth, 3000, mode):
                        return "no", f"raw-slice-{k}-{mode}-{depth}", n
        break


def early(f):
    return folding(f, 2)


def folding(f, mode=1):
    name = "early" if mode == 2 else "fold"
    for cap, mod in ((4, 2), (6, 6), (8, 12), (16, 12)):
        for n in range(cap + mod):
            z = dag38.classify(f, n, cap, mod, 3500, mode)
            if z == "-":
                return "no", f"{name}-{cap}-{mod}", n
            if z != "+" and (n >= cap or numerals.concrete(f, n, 1500) is not True):
                break
        else:
            return "yes", f"{name}-{cap}-{mod}", cap


def later(f):
    import atlas
    import tail_flow

    # Prefer the last small inputs, bypassing expensive results at two.
    for n in (3, 4, 5, 6, 2, 1, 0):
        if dag38.classify(f, n, 12, 12, 800) == "+" or numerals.concrete(f, n, 350) is True:
            continue
        for mode, depth in [(1, 3), (3, 3), (1, 5)]:
            if tail_flow.analyze((f, atlas.numeral(n)), depth, 2200, mode):
                return "no", f"raw-context-{mode}-{depth}", n


def deeper(f):
    import atlas
    import tail_flow

    for n in (0, 1, 2, 3, 4):
        if numerals.concrete(f, n, 600) is True or dag38.classify(f, n, 16, 12, 1500) == "+":
            continue
        for mode, depth in [(1, 10), (3, 6), (0, 6), (1, 6)]:
            if tail_flow.analyze((f, atlas.numeral(n)), depth, 14000, mode):
                return "no", f"raw-context-{mode}-{depth}", n
        break


def suffix(f):
    for cap in (4, 6, 8):
        if not all(dag38.classify(f, n, cap, 2, 2000, 3) == "+" for n in (cap, cap + 1)):
            continue
        if all(
            numerals.concrete(f, n, 1200) is True
            or dag38.classify(f, n, 32, 12, 10000, 2) == "+"
            or dag38.classify(f, n, cap, 2, 2000, 3) == "+"
            for n in range(cap)
        ):
            return "yes", "suffix", cap


def obstruction(f):
    for cap in (4, 6, 8):
        for n in (cap, cap + 1, 3, 2):
            if dag38.classify(f, n, cap, 2, 1400, 3) == "-":
                return "no", f"obstruction-{cap}", n


limits = {
    "obstruction": 0.012,
    "suffix": 0.012,
    "early": 0.015,
    "later": 0.028,
    "deeper": 0.05,
    "folding": 0.025,
    "peel": 0.028,
    "contexts": 0.028,
    "raw": 0.023,
    "structural": 0.04,
    "forget": 0.012,
    "points": 0.012,
    "clocks": 0.020,
}
searches = {
    "obstruction": obstruction,
    "suffix": suffix,
    "early": early,
    "later": later,
    "deeper": deeper,
    "folding": folding,
    "peel": peel,
    "contexts": contexts,
    "raw": raw,
    "structural": structural,
    "forget": forget,
    "points": points,
    "clocks": clocks,
}


def read(path):
    with path.open() as stream:
        return {b: (t, r, int(k)) for b, t, r, k in csv.reader(stream)}


def phase(name, todo, pool):
    file = WORK / f"round5-{name}"
    if not file.exists():
        tmp = file.with_suffix(".tmp")
        counts = Counter()
        with tmp.open("w") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            jobs = (
                (
                    name,
                    reps[b] if name in ("raw", "contexts", "peel", "later", "deeper") else b,
                )
                for b in todo
            )
            for i, (b, v) in enumerate(
                zip(todo, pool.imap(attempt, jobs, chunksize=8), strict=True), 1
            ):
                if v:
                    writer.writerow((b, *v))
                    counts[v[0]] += 1
                if i % 4000 == 0:
                    print(name, i, counts, flush=True)
        tmp.replace(file)
    done = read(file)
    print(name, len(done), Counter(v[1] for v in done.values()), flush=True)
    return [b for b in todo if b not in done]


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    WORK.mkdir(exist_ok=True)
    reps = cases()
    todo = sorted(reps, key=lambda b: (len(b), b))
    with Pool(5, initializer=sys.setrecursionlimit, initargs=(10000,)) as pool:
        for name in sys.argv[1:]:
            todo = phase(name, todo, pool)
