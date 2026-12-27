"""Three weak-head divergence certificates for the growth race. Note 268."""
from functools import lru_cache

from blocks_bound import named
import coupled41
from tier35 import simplify


# Common forward beta reducts only. The last number is a witness input.
PATTERNS = {
    simplify(named(r"\m.(\a.a a m a a) (\a\b.b m a)")): "coupled-builder-4",
    simplify(named(r"\m.(\a.a a) (m (\a.a (\b.a m a))) m")): "growing-power-2",
    simplify(named(r"\m.m (\a.a (\b\c.b c c) m) I m")): "triple-loop-4",
}


@lru_cache(maxsize=1)
def coupled():
    """Check all four moving rows in both input modes at offset 128."""
    step = coupled41.finite(q=256, long=65536)
    try:
        # Fill short columns first to keep the recursive call depth small.
        for i in range(1, 151):
            for j in (1, 2, 3):
                for power in (False, True):
                    step(i, j, power)
        rows = coupled41.induct(step, 2, 128, q=256, long=65536)
        return rows == {(0, 128): None, (127, 0): -1,
                        (128, 0): None, (0, 129): 128}
    except (coupled41.Outside, RecursionError):
        return False
    finally:
        step.cache_clear()


def prove(t):
    rule = PATTERNS.get(simplify(t))
    if rule == "coupled-builder-4" and not coupled():
        return None
    return rule


if __name__ == "__main__":
    import csv
    import blc

    with open("results/strict42-round5.csv") as stream:
        for r in csv.DictReader(stream):
            if r["bits"] == "42" and r["strict"] == "open":
                answer = prove(blc.parse(r["program"]))
                if answer:
                    print(r["row"], r["rank"], answer)
