"""Prove numericality by induction on pairs of levels, plus two countdowns."""

from functools import cache
from itertools import product

from arithmetic import KM, D, I, M, R
from families40 import factors
from proof37 import homogeneous
from symbolic import app, lam

N = "N"
LOW = "low"
RIGHT = "right"
BASE = "base"


class Outside(Exception):
    pass


def apply(a, b, strong=False, induct=False):
    if a == N:
        return N if b == N else ("power", atom(b))
    if b == N:
        return N
    if isinstance(b, tuple) and not strong:
        raise Outside
    if induct and atom(a) == atom(b) == RIGHT:
        raise Outside
    return N


def atom(a):
    return a[1] if isinstance(a, tuple) else a


@cache
def constructor(op, numerical_seed, strong):
    """Check all applications needed by a single level update."""
    if not (lam(op) and lam(op[0])):
        return False

    def body(t):
        if type(t) == int:
            return (arg, prev, N)[t]
        if app(t):
            return apply(body(t[0]), body(t[1]), strong, True)
        raise Outside

    predecessors = (LOW, N) if numerical_seed else (LOW,)
    operands = (N, RIGHT, ("power", RIGHT)) if strong else (N, RIGHT)
    try:
        for prev, arg in product(predecessors, operands):
            if body(op[0][0]) != N:
                return False
    except (Outside, IndexError):
        return False
    return True


def paired(t, numerical_seed, strong):
    if t == M:
        return N
    if not numerical_seed and t == KM:
        return BASE
    if not app(t):
        raise Outside
    ns, op = factors(t[0])
    if ns and constructor(op, numerical_seed, strong):
        seed = paired(t[1], numerical_seed, strong)
        if seed == BASE or (seed == N and numerical_seed):
            return BASE
    if ns and op == D:
        x = paired(t[1], numerical_seed, strong)
        return apply(x, x, strong)
    a = paired(t[0], numerical_seed, strong)
    b = paired(t[1], numerical_seed, strong)
    return apply(a, b, strong)


def countdown(t):
    # X_{i+1} y = K(y X_i I), X_0 numerical.
    step = (((((1, 2), I),),),)
    if app(t) and homogeneous(t[1]):
        ns, x = factors(t[0])
        if ns and app(x) and x[0] == (M, step) and homogeneous(x[1]):
            return "wrappers"
    # X_{i+1} y = y X_i. Final operand appends at least h numerals.
    if app(t) and app(t[0]) and app(t[1]):
        (op, seed), (copies, append) = t
        if not (seed == KM or homogeneous(seed)):
            return
        if not (
            lam(append) and app(append[0]) and append[0][0] == 0 and homogeneous(append[0][1], 1)
        ):
            return
        ns, step = factors(op)
        if ns and step == R and homogeneous(copies) and (ns == [M] or ns == [copies]):
            return "descending"


def discard(t):
    # Under the two output binders, use the final K x to discard
    # the entire (possibly nonnormalizing) argument of the last call.
    if not (lam(t) and lam(t[0])):
        return False
    term = t[0][0]
    if not (app(term) and term[1] == (1,) and app(term[0])):
        return False
    op = term[0][0]
    found = False
    while app(op) and homogeneous(op[0], 2):
        found = True
        op = op[1]
    return found and lam(op) and lam(op[0]) and app(op[0][0]) and op[0][0][0] == 0


def decide(f):
    if not lam(f):
        return
    t = f[0]
    if discard(t):
        return "erase-last"
    if rule := countdown(t):
        return rule
    for use_n, strong in product((False, True), repeat=2):
        try:
            if paired(t, use_n, strong) == N:
                return "pairs-power" if strong else "pairs"
        except Outside:
            pass
