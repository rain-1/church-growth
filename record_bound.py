"""Sufficient conditions for losing the eventual race with R, reports 264–266.

Only the index on a strict answer is bounded. No decision on literal shape.
"""
from functools import lru_cache

import blocks_bound
import positive42 as flow
from proof37 import homogeneous
from stack_round42 import split
from symbolic import app, lam
from tier35 import simplify
import word_bound


def sct(term, probes=0):
    """Call the source on the input, then append that same input probes times."""
    if probes:
        body=(term,0)
        for _ in range(probes):
            body=body,0
        term=(body,)
    for cut,mod,period in ((2,2,2),(1,2,2),(0,2,1),(0,2,2),(2,6,6)):
        try:
            cells=0
            for n in range(2,2+mod):
                table=flow.Flow(n,cut,mod,period,2)
                out=table.solve(term)
                if (not out or any(v[0]!=flow.N and v not in (flow.ID,('k',flow.ID,0))
                                   for v in out) or not flow.size_change(table)):
                    break
                cells+=sum(k[0]=='app' for k in table.values)
            else:
                return f'sct-{probes}-{cut}-{mod}-{period}-{cells}'
        except (flow.Outside,RecursionError):
            pass


def history(f):
    """Application words with either a delayed append or a wrapper offset."""
    if not lam(f):
        return
    for clocks,op,seed,tail in split(f[0]):
        if not homogeneous(seed) or not all(map(homogeneous,tail)):
            continue
        if not lam(op):
            continue
        b=op[0]
        # X' b = X (K^r b) X ... X
        k=0
        while app(b) and b[1]==1:
            b=b[0]
            k+=1
        if k and app(b) and b[0]==1:
            t=b[1]
            r=0
            while lam(t):
                r+=1
                t=t[0]
            if t==r and 0<r<=k:
                return 'skip-prefix'
        # X' b = X (λc. b (c X ... X) X ... X)
        b=op[0]
        if app(b) and b[0]==1 and lam(b[1]):
            u=b[1][0]
            while app(u) and u[1]==2:
                u=u[0]
            if app(u) and u[0]==1:
                v=u[1]
                while app(v) and v[1]==2:
                    v=v[0]
                if v==0:
                    return 'compose-append'


@lru_cache(maxsize=4096)
def classify(t):
    forms=tuple(dict.fromkeys((t,simplify(t))))
    for f in forms:
        if rule:=history(f):
            return rule
    for f in forms:
        if word_bound.conditional(f):
            return 'marked-map'
        e=blocks_bound.eta(f)
        if e!=f and word_bound.conditional(e):
            return 'eta-marked-map'
    for k in range(3):
        for f in forms:
            if rule:=sct(f,k):
                return rule
