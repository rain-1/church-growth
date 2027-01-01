"""Induction on a finite set of applications of the same state. Report 680."""
from symbolic import app, lam, replace, free

Q = ('n', 'rigid', None)
V = ('n', 'normal', None)
M = ('n', 'input', None)
X = ('n', 'state', None)


class Limit(Exception):
    pass


def expand(t, state):
    if t == X:
        return state
    if lam(t) or app(t):
        return tuple(expand(u, state) for u in t)
    return t


def little(t, cap=150):
    todo = [t]
    for _ in range(cap):
        if not todo:
            return
        u = todo.pop()
        if app(u) or lam(u):
            todo.extend(u)
    raise Limit


def induction(step, seed, question=X, *, weaken=False, bound=50):
    """step is closed. Seed and question may contain Q, question may contain X."""
    if not lam(step):
        return
    work = [question]
    seen = set()
    fuel = 6000

    def head(t):
        nonlocal fuel
        todo = []
        while True:
            fuel -= 1
            if fuel < 0:
                raise Limit
            if app(t):
                todo.append(t[1])
                t = t[0]
            elif lam(t) and todo:
                little(t)
                t = replace(t[0], todo.pop())
                little(t)
            else:
                return t, list(reversed(todo))

    def solve(t, base):
        h, args = head(t)
        if lam(h):
            solve(replace(h[0], Q), base)
        elif h == Q:
            for a in args:
                solve(a, base)
        elif h == M and not args:
            return
        elif h == V and not args:
            return
        elif h == X and not base:
            goal = X
            for a in args:
                goal = goal, shrink(a)
            little(goal, 60)
            work.append(goal)
        else:
            raise Limit

    def shrink(t):
        h, args = head(t)
        if h == Q or (weaken and lam(h)):
            solve(t, False)
            return Q if h == Q else V
        if lam(h):
            if not free(h[0]):
                return (shrink(replace(h[0], Q)),)
            return h
        for a in args:
            h = h, shrink(a)
        return h

    try:
        inc = replace(step[0], X)
        while work:
            goal = work.pop()
            if goal in seen:
                continue
            seen.add(goal)
            if len(seen) > bound:
                raise Limit
            for state, base in ((seed, True), (inc, False)):
                case = expand(goal, state)
                little(case, 500)
                solve(case, base)
        return len(seen)
    except (Limit, RecursionError):
        return None


def prove(t):
    from positive import free as indices
    if indices(t):
        return
    if not lam(t):
        return
    u, args = t[0], []
    while lam(u):
        u = replace(u[0], Q)
    while app(u):
        args.append(u[1])
        u = u[0]
    if u != 0 or not args:
        return
    step = args.pop()
    while app(step) and step[0] == 0:
        step = step[1]
    step = replace(step, M)
    args = [replace(a, M) for a in args]
    seed = args.pop() if args else Q
    question = X
    while args:
        question = question, args.pop()
    for weaken in (False, True):
        if z := induction(step, seed, question, weaken=weaken):
            return "weak" if weaken else "exact", z
