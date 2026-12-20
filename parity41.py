"""Two preceding levels and a constant argument. See report 117."""

from functools import cache

from levels41 import OLD, N, split
from proof37 import homogeneous
from symbolic import lam

# Lower case denotes one copy. Upper case denotes at least two.
# The order of columns is n, o, e, O, E.
TAGS = "noeOE"
ROWS = {
    "n": ("n", "O", "E", "O", "E"),
    "o": ("n", "nE", "n", "nE", "n"),
    "e": ("O", "O", "n", "O", "n"),
    "O": ("n",) * 5,
    "E": ("O",) * 5,
}


def act(a, b):
    return {z for x in a for y in b for z in ROWS[x][TAGS.index(y)]}


@cache
def check():
    # Powers of length >=2 are covered by two steps and closure under one more.
    for x in "oe":
        for y in TAGS:
            target = act(x.upper(), y)
            if not (act(x, act(x, y)) | act(x, target)) <= target:
                return False
    # T_1 b = b (K b) N. For b = T_j^p first compute b T_{j-1},
    # then apply T_j another p-1 times before the final numeral.
    for j, k in [("o", "n"), ("o", "e"), ("e", "o")]:
        for b in (j, j.upper()):
            v = act(b, k)
            if not act(j, v) <= v or not act(v, "n") <= {"n"}:
                return False
    # T_i b = b (b T_{i-2}) T_{i-1}.
    for i, k, l in [("e", "o", "n"), ("o", "e", "o"), ("e", "o", "e")]:
        for b in TAGS:
            if not act(act(b, act(b, l)), k) <= act(i, b):
                return False
    return True


def finish(t):
    if t == OLD:
        return "oe"
    if t == N:
        return "n"
    if t[0] == "a":
        return act(finish(t[1]), finish(t[2]))
    return ()


def decide(f):
    if lam(f):
        for j, ((_, step, seed), tail) in enumerate(split(f[0])):
            if (
                step == (((0, (1, (1,))), 1),)
                and homogeneous(seed)
                and check()
                and finish(tail) == {"n"}
            ):
                return (j,)
