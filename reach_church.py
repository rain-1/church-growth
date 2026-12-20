"""Independent strict numericality tests on the original 41-bit list and larger reducts."""

import argparse
import csv
import resource
import signal
import sys
from collections import Counter, defaultdict
from multiprocessing import Pool
from pathlib import Path
from time import process_time_ns

import arrows41
import balance41
import blc
import blocks41
import compose41
import dag38
import dag41
import demand_table
import drain41
import forcing41
import guard41
import hybrid41
import induct41
import levels41
import nested41
import numerals
import odd41
import oddloop41
import orbit41
import packets41
import parity41
import pull41
import returns41
import reversal41
import round6
import spine41
import stacks41
import stages41
import strict41
import transform41
import wordrank41

ROOT = Path("results")
OUT = ROOT / "reach"
YES, NO = "yes", "no"


def panels():
    with (ROOT / "cases41.csv").open() as f:
        for r in csv.DictReader(f):
            yield "41", r["reduct"], r["always"], r["case"]
    groups = defaultdict(list)
    for i in range(10, 17):
        with (ROOT / f"round{i}.csv").open() as f:
            for r in csv.DictReader(f):
                b = r["reduct"]
                if 42 <= len(b) <= 44:
                    groups[r["proof"], r["always"]].append(b)
    for (proof, truth), bs in sorted(groups.items()):
        for b in sorted(bs, key=lambda x: (-len(x), x))[:3]:
            yield "larger", b, truth, proof


def prefix(g, k=2):
    return all(round6.point(g, n) for n in range(k))


def hybrid(g):
    for k, m in ((4, 2), (6, 6), (10, 12)):
        if prefix(g, k) and all(
            dag38.classify(g, n, k, m, 4200, 4) == "+" for n in range(k, k + m)
        ):
            return YES


def dag(g):
    for n in range(2, 6):
        for c, m, o, b in [
            (8, 12, 8, 6000),
            (32, 12, 8, 6000),
            (4, 2, 4, 4200),
            (6, 6, 4, 4200),
            (10, 12, 4, 4200),
            (28, 12, 2, 30000),
            (40, 12, 6, 12000),
            (257, 12, 6, 12000),
            (512, 12, 6, 30000),
            (65537, 12, 6, 12000),
        ]:
            v = dag38.classify(g, n, c, m, b, o)
            if v in ("-", "div"):
                return NO
            if v == "+":
                break


def observation(g, split):
    for k in (2, 4, 3, 6):
        if prefix(g, k) and induct41.decide(g, k, split):
            return YES


def methods():
    def positive(test, k=2):
        return lambda g: YES if test(g) and prefix(g, k) else None

    def negative(test):
        return lambda g: NO if test(g) else None

    def variable(test):
        def run(g):
            p = test(g)
            if p and prefix(g, p[0]):
                return YES

        return run

    def mixed(test):
        def run(g):
            p = test(g)
            if p and (p[0] == NO or prefix(g, p[-2])):
                return p[0]

        return run

    def arrow(g, right):
        return arrows41.prove(g, right=right) or all(
            arrows41.prove(g, 2, a, right) for a in (0, 1)
        )

    return {
        "countdown": positive(stacks41.decide),
        "hybrid": hybrid,
        "observe": lambda g: observation(g, False),
        "observe_split": lambda g: observation(g, True),
        "concrete": negative(
            lambda g: any(numerals.concrete(g, n, 5000) is False for n in range(2, 10))
        ),
        "dag": dag,
        "wide": negative(
            lambda g: any(
                dag41.classify(g, n, 1000, 12, 120000, 2) in ("-", "div")
                for n in range(2, 10)
            )
        ),
        **{
            f"force{p}": negative(
                lambda g, p=p: any(
                    forcing41.forces(g, n, 15000, m, p)
                    for n in range(2, 6)
                    for m in (1, 0, 2)
                )
            )
            for p in (0, 1, 2)
        },
        "odd": negative(odd41.rejects),
        "reversal": lambda g: (
            YES
            if reversal41.decide(g)
            and all(dag38.classify(g, n, 20, 12, 12000, 6) == "+" for n in range(16))
            else None
        ),
        "table": negative(
            lambda g: any(demand_table.decide(g, n) is not None for n in (2, 3, 4))
        ),
        "drain": positive(drain41.decide),
        "levels": mixed(levels41.decide),
        "eta": negative(odd41.eta_obstruction),
        "strict": negative(strict41.decide),
        "spine": negative(spine41.decide),
        "parity": positive(parity41.decide),
        "arrow": positive(lambda g: arrow(g, False)),
        "right": positive(lambda g: arrow(g, True)),
        "pull": positive(pull41.decide),
        "nested": negative(nested41.decide),
        "wordrank": negative(wordrank41.decide),
        "guard": negative(guard41.decide),
        "compose": positive(compose41.decide),
        "mixed": positive(hybrid41.decide, 4),
        "balance": positive(balance41.decide),
        "orbit": positive(orbit41.decide),
        "transform": variable(transform41.decide),
        "stages": variable(stages41.decide),
        "packets": mixed(packets41.decide),
        "returns": lambda g: (
            YES if any(prefix(g, k) for _, k in returns41.towers(g)) else None
        ),
        "history": positive(returns41.history),
        "feedback": negative(oddloop41.reject),
        "forced": negative(returns41.forced),
        "blocks": positive(blocks41.family),
    }


class Expired(BaseException):
    pass


active = False


def expire(*_):
    if active:
        raise Expired


def init():
    sys.setrecursionlimit(3000)
    signal.signal(signal.SIGPROF, expire)
    resource.setrlimit(
        resource.RLIMIT_AS, (950 * 1024**2, resource.getrlimit(resource.RLIMIT_AS)[1])
    )


def row(job):
    global active
    source, seconds = job
    panel, b, truth, _ = source
    g = blc.parse(b)
    cost = Counter()
    out = []
    for name, fn in methods().items():
        start = process_time_ns()
        try:
            active = True
            signal.setitimer(signal.ITIMER_PROF, seconds)
            ans = fn(g)
        except Expired:
            ans = "?"
        except (MemoryError, RecursionError, OverflowError):
            ans = "!"
        finally:
            active = False
            signal.setitimer(signal.ITIMER_PROF, 0)
        cost[panel, name] = process_time_ns() - start
        if ans not in (truth, None, "?", "!"):
            raise ValueError((b, name, truth, ans))
        out.append("1" if ans == truth else ans or "0")
    return [*source, *out], cost


def run(workers, seconds, retry):
    stem = "retry" if retry else "church"
    if retry:
        with (OUT / "church.csv").open() as f:
            header, *rows = csv.reader(f)
        assert header[4:] == list(methods())
        data = [r[:4] for r in rows if "1" not in r[4:]]
    else:
        data = list(panels())
    assert len({b for _, b, _, _ in data}) == len(data)
    print(Counter((s, t) for s, b, t, _ in data), flush=True)
    OUT.mkdir(exist_ok=True)
    cost = Counter()
    with (
        Pool(workers, init, maxtasksperchild=25) as pool,
        (OUT / f"{stem}.csv").open("w") as f,
    ):
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["panel", "bits", "truth", "tag", *methods()])
        for r, c in pool.imap(row, ((x, seconds) for x in data)):
            w.writerow(r)
            f.flush()
            cost.update(c)
    with (OUT / f"{stem}_cpu.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["panel", "method", "cpu_ns"])
        w.writerows((s, k, v) for (s, k), v in sorted(cost.items()))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("-j", type=int, default=2)
    p.add_argument("--seconds", type=float, default=0.1)
    p.add_argument("--retry", action="store_true")
    args = p.parse_args()
    run(args.j, args.seconds, args.retry)
