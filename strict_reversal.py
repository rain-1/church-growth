"""Strict Church tests with reversal towers and a persistent head redex.

See notes 203–206. A programmer can submit terms without the census files.
"""
from functools import lru_cache

from atlas import numeral
from blocks_bound import named
from last_loss import contract
from proof37 import homogeneous
from reversal_table import Outside, replay, require
from strict39 import prefix
from symbolic import app, lam

R = named(r"\a\b.b a")
F = named(r"\a\b.a b (b (\z.z a))")
G = named(r"\a\b.a b (\z.z b) a")
DROP = named(r"(\a.a (a a)) (\a\b.a b (b (\z.z a)))")
SWAP = named(r"(\a.a (a a)) (\a\b.a b (\z.z b) a)")
FAILURE = {"two-combinators": 2, "return-pair": 0}


def read(s):
    return named(s.replace("R", r"(\x\y.y x)"))


TABLE = {
    read(r"\n.n R n n I Z"): "erase-pair",
    read(r"\n.D (n R n n) n"): "same-power",
    read(r"\n.(\a.a a n) (n R n n)"): "same-power",
    read(r"\n.(\a.a (a n)) (n (n R n))"): "twice-the-clock",
    read(r"\n.n (\a.a n a) (n R) n"): "double-height",
    read(r"\n.n R n (\a.a (a n)) n"): "second-step",
    read(r"\n.n (n R n) n (\a.n) n"): "wrap-orbit",
    read(r"\n.n (n R) n n (\a.n) n"): "wrap-square",
    read(r"\n.n n R n n (\a.n) n"): "wrap-self",
    read(r"\n.n R n n n (\a.n) n"): "wrap-third",
}

TAIL = {
    read(r"\n.n (n (\a.a n) (n R)) n"): "strip-first",
    read(r"\n.n R n (n (\a.a n)) n"): "strip-last",
    read(r"\n.n (n (\a\b.b (\c.a I)) I) n"): "constant-stair",
    read(r"\n.n (\a\b.a b n) n K n"): "consume-K",
    read(r"\n.n (\a\b.a (\c.c b) n) I n"): "strip-builder",
}
BUILD = named(r"\a\b.a (\c.c b) b")
OUTER = named(r"\a\b.b (a (\c.c b))")


def descending(t):
    """Recognize numerical trees as counters, seeds and final arguments."""
    if not lam(t):
        return
    b = t[0]
    while app(b) and homogeneous(b[1]):
        tower, arg = b
        if app(tower) and homogeneous(tower[1]):
            u = tower[0]
            while app(u) and homogeneous(u[0]):
                u = u[1]
            if u != tower[0] and u == BUILD:
                return "descending-map"
            if u != tower[0] and u == OUTER and b != t[0]:
                return "descending-extra"
        if app(tower) and homogeneous(tower[0]) and app(tower[1]):
            step, seed = tower[1]
            if homogeneous(seed) and app(step) and step[1] == BUILD and homogeneous(step[0]):
                return "descending-power"
        b = tower


@lru_cache(maxsize=1)
def enter():
    """Abstract the first four appends of F on R C_2. Note 206."""
    def pack(k):
        return k if k < 60 else 60 + k % 60

    def power(b, k):
        tag, v, j = b
        return tag, v, pack(j**k if tag=="N" else j*k)

    @lru_cache(maxsize=1000)
    def act(a,b):
        tag, v, k = a
        if tag=="N":
            return power(b,k)
        if k==1:
            if tag=="R":
                return act(b,v)
            if tag=="F":
                return "X",b,1
            require(tag=="X")
            return act(act(v,b), act(b,("R",v,1)))
        seen = {}
        for i in range(k if k<60 else 121):
            if b in seen:
                j = seen[b]
                p = i-j
                require(k<60 or (j<=60 and 60%p==0))
                return list(seen)[j+(k-j)%p]
            seen[b]=i
            b=act((tag,v,1),b)
        require(k<60)
        return b

    t = "R",("N",None,2),1
    trace = []
    for _ in range(4):
        t = act(t,("F",None,1))
        trace.append(t)
    require(t == ("N",None,76))
    return tuple(trace)


def returns(t, limit=80):
    """G a b diverges when a b reduces to G. Spare arguments are allowed."""
    while app(t):
        if app(t[0]) and t[0][0]==G:
            u = t[0][1],t[1]
            for _ in range(limit):
                if u==G:
                    return True
                u=contract(u)
                if u is None:
                    break
        t=t[0]
    return False


def prove(t):
    try:
        if t==SWAP or returns((t,numeral(0))):
            if t == SWAP:
                require(returns(((G, (G, G)), numeral(0))))
            return "no","return-pair"
        if t==DROP:
            enter()
            return "no","two-combinators"
        if t in TABLE:
            replay()
            label = TABLE[t]
        else:
            label = TAIL.get(t) or descending(t)
        if label and prefix(t):
            return "yes",label
    except (Outside, RecursionError):
        return None
