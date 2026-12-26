"""A symbolic application interpreter for moving reversal heights. Note 235."""
from functools import lru_cache

from arithmetic import M, I, Z, KM, R
from levels41 import factor
from negative42 import observe
from reversal_table import Reversals, Outside, pack, require, probe, slide, moving
from symbolic import app, lam
from tier35 import simplify


def clock(counts):
    if counts==[M]:
        return 'n'
    if counts==[M,M]:
        return 'square'
    if counts==[(M,M)]:
        return 'self'
    raise Outside


def compile_term(t):
    if t==M:
        return 'M'
    if t==I:
        return 'I'
    if t==Z:
        return 'Z'
    if t==KM:
        return 'K'
    part=factor(t)
    if part and part[1]==R[0] and part[2]==M:
        return 'tower',clock(part[0])
    require(app(t))
    return 'call',compile_term(t[0]),compile_term(t[1])


class Evaluator:
    def __init__(self,n,mode):
        self.n=n
        self.mode=mode
        self.c=Reversals(pack(n))
        self.uncertain=False

    def tower(self):
        n=self.n
        if self.mode=='n':
            return n if n<24 else moving(n)
        if self.mode=='square':
            return n*n if n<6 else moving(30+n*n%3)
        return n**n if n<4 else moving(30+pow(n,n,3))

    def apply(self,x,y):
        c=self.c
        if x=='I':return {y}
        if x=='K':return {c.X(0)}
        if x=='Z':return {'I'}
        i,k=x
        if c.n==20 and type(i)==tuple and i[0]%3==1:
            # At residue 8, note 204 permits a non-deterministic reset.
            # A count n suffices on M up to height n, on K M up to n-1.
            cost=int(y=='K')
            if y in ('K',c.X(0)) and (k==16 and cost==0 or
                    k==20 and self.mode=='n' and i[0]<=self.n-cost):
                self.uncertain=True
                return {(0,16),(slide(i,-1),16)}
        if type(y)==str:
            return {probe(c,x,y)}
        return {c.predict(x,y)}

    def run(self,node):
        if node=='M':return {self.c.X(0)}
        if type(node)==str:return {node}
        tag,*args=node
        if tag=='tower':
            require(args==[self.mode])
            return {self.c.X(self.tower())}
        a,b=args
        left=self.run(a)
        # One derivation suffices for both copies of an identical subtree.
        if a==b:
            return {z for x in left for z in self.apply(x,x)}
        right=self.run(b)
        return {z for x in left for y in right for z in self.apply(x,y)}


def clocks(t):
    if type(t)==str:
        return set()
    if t[0]=='tower':
        return {t[1]}
    return clocks(t[1]) | clocks(t[2])


@lru_cache(maxsize=256)
def certificate(t):
    modes=clocks(t)
    require(len(modes)==1)
    mode,=modes
    rows=0
    used=False
    for n in range(2,36):
        ev=Evaluator(n,mode)
        try:
            values=ev.run(t)
            require(values and all(v=='Z' or type(v)==tuple and v[0]==0 for v in values))
            rows+=ev.c.verify()
            used |= ev.uncertain
        finally:
            ev.c.clear()
    return rows,used


def prefix(t):
    return all(type(observe(t,n,budget=4096)) is int for n in (0,1))


def prove(t):
    f=simplify(t)
    if lam(f):
        try:
            _,used=certificate(compile_term(f[0]))
            if prefix(t):
                return 'yes','correlated-reset' if used else 'moving-applications'
        except (RecursionError,Outside):
            pass
