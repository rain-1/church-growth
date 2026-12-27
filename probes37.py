"""Numeral tests with a safe orbit or a growing numerical orbit. See note 307."""

import signal

import blc
import dag38
import reject33
import rivals33
from partial37 import stop
from screen37 import bound, simplify
from symbolic import D, I


def contexts(f):
    m = 0
    x = f, m
    # In the first group the result index dominates k for k>=2, n>=2.
    for name, body in [
        ("outer", (m, x)), ("square", ((x, D), m)),
        ("self", (x, x)), ("two", (x, (((1, (1, 0)),),))),
        ("feedback", ((x, ((0, 1),)), m)),
    ]:
        yield name, (body,), True
    # The rest return M (or M M) on every literal C_k with k>=2.
    for name, body in [
        ("erase", ((x, (1,)), (D, D))),
        ("unit", (((x, D), I), m)),
        ("zero", (((x, ((0,),)), D), m)),
        ("trap", (((x, (I,)), (D, D)), m)),
        ("pass", (((x, I), I), m)),
        ("sandwich", (((x, D), I), (m, m))),
    ]:
        yield name, (body,), False


def prove(f):
    tests = []
    for name, t, grow in contexts(f):
        g = simplify(t)
        if grow and (why := bound(g)) != "open":
            return f"{name}-bound-{why}"
        tests.append((name, g))
    for name, g in tests:
        if why := rivals33.uniform(g):
            return f"{name}-{why}"
        for mode in (8, 0, 5):
            if all(dag38.classify(g, n, 6, 2, 1000, mode) in ("-", "div") for n in (6, 7)):
                return f"{name}-dag-{mode}"
    for k, mode in ((0, 0), (1, 0), (2, 1)):
        for name, g in tests:
            if why := reject33.flow(g, k, 3, 3000, mode):
                return f"{name}-flow-{k}-{mode}-{why}"


def search(bits):
    signal.signal(signal.SIGPROF, stop)
    signal.setitimer(signal.ITIMER_PROF, 1)
    try:
        try:
            return prove(blc.parse(bits))
        except (RecursionError, OverflowError, TimeoutError):
            return "resource"
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
