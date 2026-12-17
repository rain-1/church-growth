"""Inductive classes of iterators on positive Church inputs. See note 19."""
import positive
from families import app, lam, number, REVERSE, PUSH, ETA_SQUARE, WRAP_TEST
from orbits import D, K
from closure import TEST
from words import word, W, MAP, N

PAIRS = ((0, (0, 1)), (0, (1, 0)), (1, (0, 0)),
         ((0, 0), 1), ((0, 1), 0), ((1, 0), 0))
COAT = ((((2, 1),),),)  # λx y z.x y
SWAP = ((((1, 2),),),)  # λx y z.y x


def iterate(t):
    if not app(t) or not app(t[0]) or not number(t[0][0]) or not number(t[1]):
        return
    step = t[0][1]
    while app(step) and number(step[0]):
        step = step[1]
    return step


def rule(f):
    if not lam(f):
        if f == (D, (((((0, 1), 0), 0),),)):
            return "numeral-thread"
        if f == (TEST, ((0, ((0, 0), 0)),)):
            return "constant-reset"
        return
    u = f[0]
    if not app(u):
        return
    a, b = u
    if number(a):
        step = b
        while app(step) and number(step[0]):
            step = step[1]
        if step == WRAP_TEST:
            return "wrapped-power"
        if step in ((((0, (0, (1, (2,)))),),), (((0, ((1, (2,)), 0)),),)):
            return "test-reset"
        if step == (((0, (1, (D,))),),):
            return "fixed-reset"
        if lam(b) and app(b[0]) and number(b[0][0], 1) and lam(b[0][1]):
            if word(b[0][1][0], (W, MAP, N)):
                return "nested-map"
        if iterate(b) in (COAT, TEST):
            return "constant-layers"
        it = iterate(b)
        if lam(it) and lam(it[0]) and word(it[0][0], (W, MAP, N)):
            return "map-power"
    if number(b):
        step = iterate(a)
        if step in (REVERSE, TEST, COAT, SWAP):
            return "final-numeral"
        if lam(step) and lam(step[0]) and step[0][0] in PAIRS:
            return "numeral-action"
    step = iterate(u)
    if step in (PUSH, ETA_SQUARE):
        return "repeat-number"
    if step in (((0, (PAIRS[0],)),), ((0, (PAIRS[4],)),)):
        return "rank"
    if step == ((0, (((1, 2),),)),):
        return "constant-swap"
    if step == ((0, (((2, 1),),)),):
        return "constant-coat"
    if step == ((0, ((0, K),)),):
        return "append-K"
    if app(a) and number(a[0]) and a[1] == D and b == (((2, 1),),):
        return "coat-square"


def prove(f):
    if positive.free(f):
        raise ValueError("closed program required")
    r = rule(f)
    if r:
        return dict(policy="rank", rule=r, judgments=1)
