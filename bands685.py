"""Whole-size bounds for selected reset programs. Reports 684 and 685."""
from typing import NamedTuple

import blc
from blocks_bound import named
import mixed684
import ranges
from symbolic import app,lam
import witnesses655

PROGRAMS = {
    "B": witnesses655.PROGRAMS[34],
    "erase": named(r"\m.m (\x.x (\a\b.b x m)) m"),
    "identity": named(r"\m.m (\x.x (\a\b.b a m)) I"),
    "pair": witnesses655.PROGRAMS[37],
    "clock": named(r"\m.m m (\x.x (\a\b.b a m)) m"),
    "square": named(r"\m.m (m (\x.x (\a\b.b a m))) m"),
    "XX": named(r"\m.m (\x.x (\a\b.b a x x)) m"),
    "XM": mixed684.TERM,
}


# A simple tree in the input supplies its index by exponentiation.
def tree(t,n):
    if t == 0:
        return n
    if app(t):
        a,b = (tree(v,n) for v in t)
        if a is not None and b is not None:
            if a*b.bit_length() > 100000:
                return None
            return b**a


def clock(t,n,step=None):
    """Count outer updates by multiplying indices. Small n only."""
    if not lam(t) or not app(t[0]):
        return
    if step is None:
        if t[0][1] != 0:
            return
        step = PROGRAMS["B"][0][0][1]
    u = t[0][0]
    h = 1
    while app(u):
        k = tree(u[0],n)
        if k is None:
            return
        h *= k
        if h.bit_length() > 100000:
            return
        u = u[1]
    if u == step and h > 1:
        return h


class Band(NamedTuple):
    """P_level^[lo](n+left) < size < P_level^[hi](n+right), eventually."""
    level: int
    lo: int
    hi: int
    left: int = 0
    right: int = 0


def band(t,n):
    """A symbolic tail bound, not a numerical cutoff. Never constructs P_i."""
    if n < 17:
        return
    if h := clock(t,n):
        r = (h+1)//4 if n%2 else h//3
        return Band(2,r-1,r)
    if t == PROGRAMS["pair"]:
        return Band(2,1,3) if n%2 else Band(2,n//2,n//2+2)
    if t == PROGRAMS["identity"]:
        r = (n-3)//4 if n%2 else (n-4)//3
        return Band(2,r,r+1)
    if lam(t) and app(t[0]) and (v := tree(t[0][1],n)):
        for key in ("XX","XM"):
            if h := clock(t,n,PROGRAMS[key][0][0][1]):
                r = h//3
                if key == "XX":
                    return Band(4,r,r,v-n+1,v-n+3)
                return Band(3,r-1,2*r+1,v-n,v-n)


def duplicate_bits(s,phase):
    if s < 2 or phase not in (0,1,2):
        raise ValueError((s,phase))
    v = 5*s+6
    u = 4+s*(11+2*v)
    return (v,u,15+2*u+s*(10+2*v))[phase]


if __name__ == "__main__":
    for key,t in PROGRAMS.items():
        b = blc.encode(t)
        print(key,len(b),ranges.rank(b),b)
