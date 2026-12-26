"""Finite tests of the one-way diagonal condition of report 245."""
import argparse
import sys

from feedback42 import SINGLE, LONG, transitions, total, SOURCE
from blc import parse


def sufficient(single, long):
    """Sets of heights overapproximating the two kinds of diagonal.

    Even a missing singleton prediction is harmless if every long
    diagonal has positive height. An empty set never counts as a proof.
    """
    if not single or not long:
        return False
    if 0 not in long:
        return True
    return set(single) == set(long) == {0}


def check(limit, parity):
    """Search for a missing implication for n >= 2, i <= min(limit,n)."""
    if limit < 2:
        raise ValueError(limit)
    call = transitions(parity)
    old = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(old, min(10000, 8*limit + 128)))
        for e in range(2,limit-1,2):
            s = call(e,SINGLE,e,SINGLE)
            t = call(e,SINGLE,e,LONG)
            if not sufficient(s,t):
                return e,s,t
    finally:
        call.cache_clear()
        sys.setrecursionlimit(old)
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=128)
    opts = parser.parse_args()
    if not total(parse(SOURCE)):
        raise ValueError('prefix or source mismatch')
    for bit in (None,0,1):
        print('parity',bit,'through',opts.limit,'first inconclusive even diagonal',
              check(opts.limit,bit))
