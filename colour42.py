"""Saturate a finite relation on tower applications. See note 259."""
from functools import lru_cache

from correlated42 import prefix
from reversal_table import Outside, require
from tier35 import simplify
from tower_round42 import height, programs

# 0 = numeral, -1 = constant numeral, i>0 = a tower colour.
# The second component distinguishes one copy from a long composition.
N=(0,True)
K=(-1,True)


def pure(x):
    return x in ('A','B','M') or len(x)==2 and all(map(pure,x))


class Colours:
    def __init__(self,body,seed,n,d):
        self.body=body
        self.n=n
        self.d=d
        self.seed=N if seed=='M' else K
        self.columns=[N,K]+[(i,b) for i in range(1,d+1) for b in (False,True)]
        self.rules={(i,b):set() for i in range(1,d+1) for b in self.columns}
        self.cache={}

    def colour(self,h):
        return 1+(h-1)%self.d

    def power(self,i,b):
        if (i,b) in self.cache:return self.cache[i,b]
        v={b}
        for step in range(self.n):
            v={z for x in v for z in self.rules[i,x]}
        # A long count is n plus any even number of extra copies.
        while True:
            w={z for x in v for y in self.rules[i,x] for z in self.rules[i,y]}
            if w<=v:break
            v.update(w)
        self.cache[i,b]=v
        return v

    def apply(self,x,y):
        if x==N:return {(y[0],True)}
        if x==K:return {N}
        i,long=x
        return self.power(i,y) if long else self.rules[i,y]

    def derive(self,code,env):
        if type(code)==str:return {env[code]}
        left,right=(self.derive(x,env) for x in code)
        out=set()
        for u,r in left:
            for v,s in right:
                # For j >= i the bounds 0,1,2 mean below i, below j,
                # at most j. For j<i all subterms are already below i.
                require(max(r,s)<2 or min(r,s)==0)
                for z in self.apply(u,v):
                    bound=0 if z[0]<=0 else s if u==N else min(1,max(r,s))
                    out.add((z,bound))
        return out

    def saturate(self):
        for passes in range(80):
            self.cache.clear()
            changed=False
            for h in range(1,self.d+2):
                a=self.seed if h==1 else (self.colour(h-1),False)
                for b in self.columns:
                    env={'A':(a,0),'M':(N,0),'B':(b,2 if b[0]>0 else 0)}
                    target=self.rules[self.colour(h),b]
                    for z,r in self.derive(self.body,env):
                        require(r<2)
                        if z not in target:
                            target.add(z)
                            changed=True
            if not changed:
                require(all(self.rules.values()))
                return
        raise Outside


@lru_cache(None)
def search(body,seed,n,d):
    try:
        c=Colours(body,seed,n,d)
        c.saturate()
        return c
    except Outside:
        return None


def leaf(x):
    if x=='M':return N
    if len(x)==1:
        require(leaf(x[0])==N)
        return K
    require(len(x)==2 and all(leaf(v)==N for v in x))
    return N


def certify(p):
    counts,body,seed,tail=p
    require(seed in ('M',('M',)) and pure(body))
    suffix=list(map(leaf,tail))
    for n in range(4,8):
        if (n%2 and body==((('A','A'),'B'),'A') and seed=='M'
                and suffix[0]==K and all(x==N for x in suffix[1:])):
            continue  # Odd diagonal lemma, note 259
        h=1
        for t in counts:h=h*height(t,n)%4
        for d in (1,2,4):
            c=search(body,seed,n%2+4,d)
            if c is None:continue
            xs={(c.colour(h or 4),False)}
            for v in suffix:xs={z for x in xs for z in c.apply(x,v)}
            if xs=={N}:break
        else:raise Outside


def prove(t):
    for p in programs(simplify(t)):
        try:
            certify(p)
            import tower_round42
            for n in (2,3):tower_round42.audit(p,n,4)
            if prefix(t):return 'yes','finite-colours'
        except (Outside,RecursionError):
            pass
