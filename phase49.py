"""Reports 443–444. Synthesize the phase wiring and replay its boundary.

The search covers finite deterministic wirings of the two cell equations.
Church/ForestPhase.lean proves the semantics of the minimal solution.
"""
from itertools import product

from focus49 import DELTA, IDENTITY, OMEGA, redex, trace
from ladder49 import source
from relay49 import contract
from semantic_check import balanced
from verify_61 import app, closed, encode, parse, require


def equations(pred):
    """Signed dependencies for a_i = [a_j; [O; a_i]],
    c_i = a_i union [a_j; c_j], with j = pred[i].
    """
    n = len(pred)
    require(n and all(type(j) is int and 0 <= j < n for j in pred), "wiring")
    rows = [[(j, 1), (i, 0)] for i, j in enumerate(pred)]
    tails = [[(i, 0), (j, 1), (n+j, 0)] for i, j in enumerate(pred)]
    return rows + tails


def even_cycles(pred):
    """Independent criterion. Follow the arrows until a vertex repeats."""
    for x in range(len(pred)):
        path = {}
        while x not in path:
            path[x] = len(path)
            x = pred[x]
        if (len(path) - path[x]) % 2:
            return False
    return True


def solutions(n):
    require(type(n) is int and 1 <= n <= 6, "small finite search")
    for pred in product(range(n), repeat=n):
        try:
            balanced(equations(pred))
        except ValueError as error:
            if str(error) != "negative recursive type":
                raise
            require(not even_cycles(pred), "rejected even wiring")
        else:
            require(even_cycles(pred), "accepted odd wiring")
            yield pred


def boundary():
    """A closed t in V outside the sufficient hypothesis of firstResidual."""
    # s = lambda u i. i delta delta, e = lambda w. w s, t = lambda z. e
    s = ((app(1, DELTA, DELTA),),)
    e = ((1, s),)
    t = (e,)
    # w = lambda z. r (z r I), with one free rigid r.
    w = ((2, app(1, 2, IDENTITY)),)
    require(closed(t) and parse(encode(t)) == t, "closed insertion")
    require(closed((w,)) and redex(t) is None and redex(w) is None, "normal")
    term = app(t, 1, w)
    paths = trace(term)
    require(paths is not None, "missing trace")
    for path in paths:
        term = contract(term, path)
    # An occurrence inside some other reduct could still be erased.
    require(term == (1, OMEGA), "must be exactly r Omega")
    return encode(t), paths


if __name__ == "__main__":
    source()
    for n in range(1, 6):
        hits = list(solutions(n))
        print(n, "phases:", len(hits), "of", n**n, "first", next(iter(hits), None))
    print("incompatible constant and paths", *boundary())
