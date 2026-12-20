"""Cross-check the pinned AIT inventory and the tractable source examples."""

import csv
from pathlib import Path
import sys

from ait_import import inventory, source
from atlas import numeral
import blc
import tromp_ladder


def output(term, *inputs, limit=25_000_000):
    """Read an exact numeral or I by full beta observation at rigid variables."""
    for n in inputs:
        term = term, numeral(n)
    t, env = term, ()
    args = []
    depth = count = 0
    for _ in range(limit):
        if type(t) == int:
            if t >= 0:
                t, env = env[t]
            elif depth == 1 and t == -1 and not args:
                return "I"
            elif depth == 2 and t == -1 and len(args) == 1:
                count += 1
                t, env = args.pop()
            elif depth == 2 and t == -2 and not args:
                return count
            else:
                raise ValueError("unexpected head or arity")
        elif len(t) == 2:
            args.append((t[1], env))
            t = t[0]
        else:
            if args:
                v = args.pop()
            elif depth < 2:
                depth += 1
                v = -depth, ()
            else:
                raise ValueError("extra binder")
            t, env = t[0], (v,) + env
    raise TimeoutError("no verdict")


def hydra_state(f, n, m):
    """The source's state (0,n,m), before the optional final false."""
    t = f, (0,)
    for _ in range(n):
        t = t, ((1,),)
    for _ in range(m):
        t = t, numeral(0)
    return t, (((0,),),)


def check_hydra(root):
    f = source(root / "hydra.lam", "f")
    # One token left gives I. No tokens leaves a lambda with an infinite
    # rigid branch. Applying false discards that branch. See note 164.
    for n, m, expected in [(1, 0, 0), (2, 1, 0), (2, 0, "I"), (3, 1, "I"), (5, 1, 0)]:
        t = hydra_state(f, n, m)
        if blc.run(t, 1000, 80000).status != "halt":
            raise ValueError(f"no weak head for {(n,m)}")
        if expected == 0 and output(t) != "I":
            raise ValueError(f"unexpected terminal value for {(n,m)}")
        if output((t, numeral(0))) != expected:
            raise ValueError(f"failed sentinel repair for {(n,m)}")
    print("hydra weak heads and repaired full outputs match on 5 starts")


def check(root):
    with open(Path(__file__).parent / "results/ait.csv") as f:
        rows = csv.reader(f)
        next(rows)
        if list(rows) != [list(map(str, row)) for row in inventory(root)]:
            raise ValueError("inventory differs from the pinned revision")
    print("35 files match, 26 closed BLC round trips")

    def verify(file, expected, binding=None, inline=False):
        t = source(root / (file + ".lam"), binding, inline=inline)
        for args, value in expected.items():
            got = output(t, *args)
            if got != value:
                raise ValueError((file, args, value, got))
        print(file, binding or "main", len(expected), "checks")
        return t

    if source(root / "wCubed.lam", "H", inline=True) != tromp_ladder.H:
        raise ValueError("wrong transformer")
    verify("ackermann", {(0,): "I", (1,): 1})
    verify("gAckerman", {(3, 2): 2048, (2, 3): 24, (3, 1): 2, (1, 0): 0})
    verify(
        "collatz", {(n,): ((3 * n + 1) // 2 if n % 2 else n // 2) for n in range(32)}
    )
    verify("goodstein", {(0,): "I", (1,): 2, (2,): 4, (3,): 6})
    verify("E0", {(0,): 0, (1,): 1})
    verify("BO", {(0,): "I", (1,): 1}, "E", True)
    # w1CK.O6 ignores the limit argument and then returns the numeral seven.
    verify("w1CK", {(0,): 7}, "O6", True)
    verify("erdos", {(0,): 0, (1,): 2, (3,): 8}, "erdos")
    # erdos starts at 2 2 2 = 16. Verify every omitted exponent above 8.
    for exponent in range(9, 16):
        v = 2**exponent
        while v and v % 3 != 2:
            v //= 3
        if not v:
            raise ValueError(f"skipped witness {exponent}")
    print("all seven skipped powers have a ternary digit 2")
    check_hydra(root)
    print("all source checks passed")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
