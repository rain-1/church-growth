"""A bounded proof for the first open case, with no bound on numeral indices.

This is separate from the strict census. See report 239.
"""
import argparse
from functools import lru_cache
import sys

import blc
from negative42 import observe
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import simplify

SOURCE = '000100010110110100000010110110010111010110'
STEP = (((0,1), ((1,0),1)),)
SINGLE = False
LONG = True


def family(t):
    """Trees of M and X_h. Each has a full normal form for n>=2."""
    if t == 0:
        return True
    p = factor(t)
    if p and p[1] == STEP and p[2] == 0:
        return True
    return app(t) and family(t[0]) and family(t[1])


def total(t):
    f = simplify(t)
    return bool(lam(f) and family(f[0]) and
                all(type(observe(t,n,4096)) is int for n in (0,1)))


def transitions(parity):
    """Positive counts are 1 or >=n, the latter with the parity of n."""
    if parity not in (0, 1, None):
        raise ValueError(parity)

    @lru_cache(None)
    def call(i, many, j, power):
        # Working assumption n >= max(i,j,2).
        if i == 0:
            return (j,)
        if many:
            # The first iterate consumes the original multiplicity flag.
            # Every subsequent state consists only of long blocks.
            states = (j,)
            seen = {}
            while (states, power) not in seen:
                seen[states, power] = len(seen)
                states = tuple(sorted({z for s in states for z in call(i,SINGLE,s,power)}))
                power = LONG
            start = seen[states, power]
            period = len(seen) - start
            heights = set()
            for (values, _), k in seen.items():
                recurring = k >= start
                if not recurring and k < max(i,j,2):
                    continue
                if parity is not None and k%2 != parity and not (recurring and period%2):
                    continue
                heights.update(values)
            if not heights:
                raise ValueError('empty orbit')
            return tuple(sorted(heights))

        # X_i B = (B X_{i-1}) ((X_{i-1} B) X_{i-1}).
        child = i-1
        flag = LONG if child == 0 else SINGLE
        left = call(j,power,child,flag)
        inner = call(child,flag,j,power)
        right = {z for s in inner for z in call(s,LONG,child,flag)}
        return tuple(sorted({h for a in left for b in right for h in call(a,LONG,b,LONG)}))
    return call


def check(limit, parity):
    """Return first unresolved height, its overapproximation and number of pairs."""
    if limit < 2:
        raise ValueError(limit)
    call = transitions(parity)
    old_limit = sys.getrecursionlimit()
    try:
        # A chain of successively smaller pairs can descend the full tower.
        sys.setrecursionlimit(max(old_limit, min(10000, 8*limit + 128)))
        for i in range(1,limit+1):
            values = call(i,SINGLE,0,LONG)
            if values != (0,):
                return i, values, call.cache_info().currsize
        return None, (), call.cache_info().currsize
    finally:
        call.cache_clear()
        sys.setrecursionlimit(old_limit)


def replay(limit):
    t = blc.parse(SOURCE)
    x = ((0,(STEP,)),0)
    if simplify(t) != (((x,0),((0,x),0)),) or not total(t):
        raise ValueError('source or prefix mismatch')
    return [check(limit,p) for p in (0,1)]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=512)
    opts = parser.parse_args()
    print('Without parity',check(min(130,opts.limit),None))
    for p,result in enumerate(replay(opts.limit)):
        print('Parity',p,'first inconclusive height, possibilities, cached calls',result)
