"""Report 572. Exclude self-application by the origin of the final operand."""
import csv
from collections import Counter
from pathlib import Path

import blc
from observe565 import ATOM, head, lc, spine

D = ((0, 0),)


def guarded(t, *, retain=False):
    """Sufficient syntax test for omitting z z with z supplied externally.

    The initial probe z cannot still be on the stack when z becomes head.
    Search maximal application spines. Every earlier operand of such a spine
    is pushed onto a stack already carrying the last one.

    With retain=True also allow a binder which immediately pushes its own
    argument back in last position. This option is for the two-probe test
    of report 568 only. It does not by itself exclude self-application.
    In that mode a previous final operand may itself have been popped.
    The two one-operand tests then use the distinct-probe argument of
    report 568, in place of the bare-operator argument of report 572.
    """
    def visit(u, forced, direct=False):
        if type(u) is int:
            return True
        if len(u) == 1:
            return visit(u[0], {v+1 for v in forced}, direct=True)
        h, args = spine(u)
        r = args[-1]
        if len(args) == 1 and h in forced:
            # This operator already returned a lambda, so it cannot return bare z.
            pass
        elif type(r) is int:
            if r not in forced and not (retain and direct and r == 0):
                return False
        elif len(r) == 2:
            # For this operand to survive alone under a rigid head z,
            # the entire operator must return bare z. Then r has head z
            # with at least one argument if it shares that same operator.
            if len(args) != 1 or spine(r)[0] != h:
                return False
        if not visit(h, forced):
            return False
        guards = forced | {h} if type(h) is int else forced
        return all(visit(arg, guards) for arg in args)

    return visit(t, set())


def classify(t):
    # Unroll D once. Guardedness is tested on this β-equivalent source.
    u = (t[1], t[1]) if type(t) is tuple and len(t) == 2 and t[0] == D else t
    if guarded(u):
        for n in (0, 1):
            obs = head(t, lc.church(n), ATOM)
            if obs is None or obs == (ATOM, 1):
                return None
        return "last-operand"


def main():
    assert not guarded(D)
    assert guarded(D, retain=True)
    assert guarded(lc.church(1), retain=True)
    assert guarded(lc.church(2), retain=True)
    assert not guarded(lc.church(1))
    assert all(guarded(lc.church(n)) for n in range(2, 20))
    assert not classify((D,))  # constant function returning D
    assert classify(lc.I) == "last-operand"
    # x y (x a) does not meet the one-operand rule at its outer spine.
    assert not guarded(lc.lam(3, lc.app(2, 1, (2, 0))))
    # In x (λy.y x), x is already forced when its saved copy is reached.
    assert guarded((lc.app(0, ((0, 1),)),))
    # In x (λy.y y), the inner y is a different binder.
    assert not guarded((lc.app(0, ((0, 0),)),))
    with (Path(__file__).parent / "results/choice565/remaining.csv").open() as source:
        solved = []
        for row in csv.DictReader(source):
            t = blc.parse(row["program"])
            if classify(t):
                solved.append(int(row["rank"]))
                print(row["rank"], row["program"],
                      [head(t, lc.church(n), ATOM) for n in (0, 1)])
        assert 221744015 in solved
    with (Path(__file__).parent / "results/choice565/decisions.csv").open() as source:
        counts = Counter(row["bits"] for row in csv.DictReader(source)
                         if classify(blc.parse(row["program"])))
        assert counts == {"40": 6, "41": 16}
        print("On all 501 incoming candidates", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
