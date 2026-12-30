"""Report 568. The rightmost argument may have been forwarded many times."""
from collections import Counter
import csv
from pathlib import Path

import blc
from sieve561 import lc
from zero572 import guarded


def classify(t):
    """Sufficient condition that closed t omits λx y.y x on all Church inputs."""
    if guarded(t, retain=True):
        return "last-relay"


def observes_swap(t, n, budget=400):
    """Finite control only. Does t C_n x y reach y with one operand reducing to x?"""
    stack = [("y", ()), ("x", ()), (lc.church(n), ())]
    env = ()
    seen_y = False
    for _ in range(budget):
        if type(t) is int:
            t, env = env[t]
        elif type(t) is str:
            if seen_y:
                return t == "x" and not stack
            if t != "y" or len(stack) != 1:
                return False
            t, env = stack.pop()
            seen_y = True
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        elif stack:
            t, env = t[0], (stack.pop(),) + env
        else:
            return False
    return None


def checks():
    # The rightmost variable of λy.y x is x, not the argument just supplied.
    swap = lc.lam(3, (0, 1))
    assert not classify(swap)
    assert observes_swap(swap, 2)
    # A prior application in a surrounding operand does not identify a
    # shadowed binder. The subterm λy.y x still fails the test.
    assert not classify(lc.lam(1, (0, lc.lam(2, (0, 1)))))
    # f x retains x in Church one. Deeper f calls use the two distinct
    # one-operand rules, including the innermost application.
    assert not guarded(lc.church(1))
    assert all(classify(lc.church(i)) for i in range(20))
    assert classify(((0, 0),))
    assert not classify(lc.lam(3, lc.app(2, 1, (2, 0))))
    # A separate bounded evaluator tests the stronger open-term consequence.
    counts = Counter()
    for bits in range(4, 21):
        for t in blc.generate("size", bits):
            proved = classify(t)
            counts["sources"] += 1
            counts["guarded"] += bool(proved)
            for n in range(5):
                result = observes_swap(t, n)
                if result:
                    assert not proved, (blc.encode(t), n)
                    counts["hits"] += 1
                elif result is None:
                    counts["timeouts"] += 1
    print("Through 20 bits", dict(counts))


def main():
    checks()
    counts = Counter()
    solved = set()
    with (Path(__file__).parent / "results/choice565/decisions.csv").open() as source:
        for row in csv.DictReader(source):
            t = blc.parse(row["program"])
            if classify(t):
                counts[int(row["bits"])] += 1
                if row["proof"] == "open":
                    print(row["rank"], row["program"])
                    solved.add(int(row["rank"]))
                for n in range(5):
                    assert observes_swap(t, n) is not True
    assert solved == {221744015, 221793017, 221828044, 221828067}
    assert counts == {40: 50, 41: 86}
    print("On all 501 incoming candidates", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
