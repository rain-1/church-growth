"""Cancellation under an unknown iteration count. See note 231."""
from collections import Counter

from levels41 import factor
from negative42 import observe
from proof37 import homogeneous
from symbolic import I, app, free, lam, replace
from tier35 import simplify

ZERO=(I,)
PRECOMPOSE=((1,((0,1),)),)


def pair(u):
    if not app(u) or u[0]!=u[1]:
        return False
    # S applied as a map, repeated by a product of positive numerals.
    v=u[0]
    while app(v) and homogeneous(v[0]):
        v=v[1]
    return v==(PRECOMPOSE,)


def appended(u):
    if not (part:=factor(u)):
        return False
    _,step,seed=part
    if not lam(step) or not lam(seed) or free(seed[0]):
        return False
    # Starting at K of the same powered appender.
    if replace(seed[0],I)!=u[0]:
        return False
    v=step[0]
    if not app(v) or v[1]!=I or v[0]==(1,0):
        return False
    while v!=(1,0):
        if not app(v) or not (v[1]==I or homogeneous(v[1],2)):
            return False
        v=v[0]
    return True


def diagonal(u):
    part=factor(u)
    if not part or part[1]!=(0,0):
        return
    levels,_,seed=part
    if lam(seed) and app(seed[0]):
        v,w=seed[0]
        if (w==((1,1),) and app(v) and homogeneous(v[1],1)
                and app(v[0]) and v[0][1]==0 and homogeneous(v[0][0],1)):
            return 'erased-diagonal'
    initial=factor(seed)
    if not initial:
        return
    counts,step,z=initial
    if step==((0,(2,)),):
        if z==ZERO and Counter(levels)==Counter(counts):
            return 'cancel-to-zero'
        if homogeneous(z) and Counter(levels)>=Counter(counts):
            return 'cancel-to-numeral'
    if (lam(step) and app(step[0]) and step[0][0]==(0,(2,))
            and homogeneous(step[0][1],2) and homogeneous(z)
            and Counter(levels)>=Counter(counts)):
        return 'cancel-three'


def classify(b):
    if pair(b) or (app(b) and pair(b[0]) and (b[1]==ZERO or homogeneous(b[1]))):
        return 'matched-reversals'
    if appended(b):
        return 'identity-word'
    return diagonal(b)


def prove(t):
    for f in dict.fromkeys((simplify(t),t)):
        if lam(f) and (rule:=classify(f[0])) and type(observe(t,0,budget=4096)) is int:
            return 'yes',rule
