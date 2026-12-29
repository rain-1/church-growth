"""Report 452. Finite tests for the union of endomorphism types V.

No negative answer here is a divergence proof about a surrounding reader.
"""
from collections import Counter

from focus49 import IDENTITY, redex
from polar49 import discover, normal, reader, verify
from relay49 import contract, lam, lift, pair, power, spine
from verify_61 import app, closed, encode, require


def rigid(t, tests):
    """1,2 range over the old set. Higher free indices are rigid.

    Prove rigidity by bounded head computation and old facts. Demand
    normalization for every argument that the rigid head will retain.
    """
    budget = 100

    def go(t, want_rigid):
        nonlocal budget
        while budget > 0:
            budget -= 1
            f, *args = spine(t)
            if lam(f):
                if not args:
                    return not want_rigid and redex(t) is None and closed(t)
                t = contract(t, (0,)*(len(args)-1))
                continue
            if f in (1, 2):
                if not args:
                    return not want_rigid
                first = args.pop(0)
                if not (("P" in tests and first in (1, 2))
                        or ("I" in tests and first == IDENTITY)):
                    return False
            return all(go(a, False) for a in args)
        return False

    return go(t, True)


def induction(d, tests):
    """Close the old set under one layer of d. The old/new case follows
    from the new/new test and the old set's construction from rigids.
    """
    require(tests in ("I", "P", "IP") and closed(d), "induction")
    da = d, 1
    return (rigid((da, 3), tests)
            and ("I" not in tests or rigid((da, IDENTITY), tests))
            and ("P" not in tests or
                 (rigid((da, 2), tests) and rigid((da, (d, 2)), tests))))


def unary(d, mode):
    """Induct on one seed a. A is the fact a a rigid. K tests a(K a) r."""
    from relay49 import k
    require(closed(d) and mode in ("A", "K"), "unary")
    da = d, 1
    fact = (1, 1) if mode == "A" else app(1, k(1), 2)
    goal = (da, da) if mode == "A" else app(da, k(da), 2)

    # Use the induction hypothesis only on an exact head prefix.
    # Open a lambda on a rigid marker to test it for normalization.
    def go(t, want, fuel=60):
        if not fuel:
            return False
        head, *args = spine(t)
        if lam(head):
            if not args:
                return not want and go(contract((t, 3), ()), False, fuel-1)
            return go(contract(t, (0,)*(len(args)-1)), want, fuel-1)
        if head == 1:
            if not args:
                return not want
            count = len(spine(fact))-1
            if app(1, *args[:count]) != fact:
                return False
            args = args[count:]
        return all(go(t, False, fuel-1) for t in args)

    return go((da, 2), True) and go(goal, True)


def kloop(d):
    from relay49 import k
    if not closed(d) or not lam(d) or not lam(d[0]):
        return False
    da = d, 1
    s = da, k(da)
    if contract(power(d, 2, 1), ()) != (app(1, lift(s), 1),):
        return False
    t = s
    for _ in range(3):
        h, *args = spine(t)
        if not lam(h) or not args:
            return False
        t = contract(t, (0,)*(len(args)-1))
    return t == s


def obstruction(d):
    """Check a forced cycle in the second iterate, including its context."""
    if not closed(d) or not lam(d) or not lam(d[0]):
        return None
    if kloop(d):
        return "constant-loop"
    s = app(d, 1, (d, 1))
    after = contract(contract(s, (0,)), ())
    outer = contract(power(d, 2, 1), ())
    if after == (s, (1, 1)) and outer == (((1, 1), lift(s)),):
        return "head-loop"
    if after == ((1, 1), s) and outer == ((lift(s), (1, 1)),):
        return "operand-loop"
    return None


def prove(d, budget=4):
    require(closed(d), "open body")
    w = discover(encode(reader(d)), budget)
    if w is not None:
        return "arrow", w
    for tests in ("I", "P", "IP"):
        if induction(d, tests):
            return "tests", tests
    for mode in ("A", "K"):
        if unary(d, mode):
            return "unary", mode
    cycle = obstruction(d)
    if cycle:
        return "outside", cycle
    witness = baseline(d)
    if witness:
        return "recursive", witness
    return None


def replay(d, evidence):
    require(closed(d), "scope")
    kind, witness = evidence
    if kind == "arrow":
        verify(encode(reader(d)), witness)
    elif kind == "recursive":
        from semantic_check import replay as check
        check(encode(d), witness, iterate=True)
    elif kind == "unary":
        require(unary(d, witness), "unary observation")
    elif kind == "tests":
        require(induction(d, witness), "missing induction case")
    else:
        require(kind == "outside" and witness and witness == obstruction(d), "cycle")


def panel(limit=22, budget=4, verbose=False):
    counts = Counter()
    for n in range(2, limit+1):
        for d in normal(n):
            proof = prove(d, budget)
            if proof:
                replay(d, proof)
            if proof is None:
                key = "unknown"
            else:
                key = proof[0] if proof[0] in ("arrow", "recursive") else proof[1]
            counts[key] += 1
            if verbose and key != "arrow":
                print(n, encode(d), key)
    return dict(counts)


def baseline(t):
    from semantic_types import attempts
    result = next(attempts(t, iterate=True, passes=0), None)
    if result:
        return result[0]
    return None


def no_form(t):
    """Recognize nonnormalizing forests, optionally under leading binders."""
    while lam(t):
        t = t[0]
    if not pair(t):
        return False

    def copies(tree):
        if pair(tree):
            return copies(tree[0]) and copies(tree[1])
        return tree == 1

    def forest(tree):
        if pair(tree):
            return forest(tree[0]) and forest(tree[1])
        return lam(tree) and pair(tree[0]) and copies(tree[0])

    delay = (((2, 2),),)
    return t == (delay, delay) or forest(t)


def classify(t, fuel=40):
    """Classify V. Return the first failing positive index when known."""
    require(closed(t), "scope")
    for steps in range(fuel+1):
        if no_form(t):
            return 1, steps, "no-form"
        path = redex(t)
        if path is None:
            cert = prove(t)
            if cert is None:
                break
            replay(t, cert)
            if cert[0] == "outside":
                return 2, steps, cert[1]
            return 0, steps, cert[0]
        if steps < fuel and len(encode(t)) < 1024:
            t = contract(t, path)
        else:
            break
    return None, None, "unknown"


def universe(limit=23):
    from tick_census import contexts
    from verify_61 import parse
    for n in range(4, limit+1):
        for d in contexts(n, 0, 0):
            bits = encode(d)
            require(len(bits) == n and parse(bits) == d, "encoding")
            yield bits, classify(d)


def main():
    from semantic_check import replay as check
    print("normal through 22", panel())
    print("normal through 23", panel(23, verbose=True))
    for limit in (22, 23):
        old = 0
        for n in range(4, limit+1):
            for d in normal(n):
                witness = baseline(d)
                if witness:
                    check(encode(d), witness, iterate=True)
                    old += 1
        print("previous iterator solver on normal bodies through", limit, old)
    counts = Counter()
    for bits, (failure, steps, name) in universe():
        counts[failure, name] += 1
        if failure != 0:
            print(bits, steps, name, failure)
    print("all sources", sum(counts.values()), counts)


if __name__ == "__main__":
    main()
