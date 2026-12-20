"""Mix a finite orbit with a one-step induction, separately by input parity."""

import induct41 as m
from induct41 import ID, ZERO, N, X, const
from symbolic import lam


def patterns():
    for y in (N, ID, X, ZERO, const(N), m.power(X)):
        a = ("a", X, y)
        yield a
        yield "a", a, N
        yield "a", a, X
        yield "a", X, a


def branch(f, tower, odd, choice, short=False):
    target, d, op, seed = tower
    if d:
        return False
    body = m.substitute(f[0], target, 0)
    run, act, expand, clear = m.algebra({}, 4, odd)
    try:
        v = run(seed, (N,))
        step = run(op, (N,))
        if choice == -1:
            # From height two onward, every state must pass.
            v = act(step, act(step, v))
            seen = set()
            for _ in range(10):
                if not m.bounded(v):
                    return False
                if v in seen:
                    return True
                if not m.accepts(run, act, body, v):
                    return False
                seen.add(v)
                v = act(step, v)
            return False
        for _ in range(choice):
            v = act(step, v)
        if not m.bounded(v):
            return False
        inv = {}
        simple = (("a", X, y) for y in (N, ID, ZERO, const(N)))
        for pat in simple if short else patterns():
            try:
                result = expand(pat, v)
                if m.fixed(result) and m.bounded(result):
                    inv[pat] = result
            except (m.Limit, RecursionError):
                pass
    finally:
        clear()
    while inv:
        run, act, expand, clear = m.algebra(inv, 4, odd)
        try:
            new = act(step, X)
            keep = {}
            for pat, value in inv.items():
                try:
                    if expand(pat, new) == value:
                        keep[pat] = value
                except (m.Limit, RecursionError):
                    pass
            if len(keep) == len(inv):
                return m.accepts(run, act, body, X)
            inv = keep
        finally:
            clear()
    return False


def decide(f):
    if not lam(f):
        return
    for j, tower in enumerate(m.towers(f[0])):
        if tower[1]:
            continue
        ways = []
        for odd in (0, 1):
            for choice, short in [
                (-1, False),
                (0, False),
                (1, False),
                (2, False),
                (0, True),
                (1, True),
                (2, True),
            ]:
                try:
                    if branch(f, tower, odd, choice, short):
                        ways.append(choice)
                        break
                except (m.Limit, RecursionError):
                    pass
            else:
                break
        else:
            return j, *ways


def verify(f, params):
    """Replay the recorded branches without searching for earlier starts."""
    if len(params) != 3 or not lam(f):
        return False
    j, *choices = params
    towers = list(m.towers(f[0]))
    if not 0 <= j < len(towers) or not all(-1 <= a <= 2 for a in choices):
        return False
    for odd, start in enumerate(choices):
        # A speculative self-application can consume the whole search budget.
        # Retry simple applications alone before abandoning this start.
        for short in (False, True):
            try:
                if branch(f, towers[j], odd, start, short):
                    break
            except (m.Limit, RecursionError):
                pass
        else:
            return False
    return True
