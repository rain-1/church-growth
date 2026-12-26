"""Synthesize and check simultaneous inductions on pairs of tower levels."""
from functools import lru_cache

from correlated42 import prefix
from reversal_table import Outside, require, pack
from stack_round42 import split
from symbolic import I, app, lam, free, replace
from tier35 import simplify


def parse(t,env):
    if type(t)==int:
        return env[t]
    if t==I:
        return 'I'
    if app(t):
        return tuple(parse(x,env) for x in t)
    require(not free(t[0]))
    return (parse(replace(t[0],I),env),)


def run(code,env,call):
    if type(code)==str:
        return env[code]
    if len(code)==1:
        h,k,j=run(code[0],env,call)
        return h,k,j+1
    return call(*(run(x,env,call) for x in code))


def shift(x,d):
    h,k,j=x
    return ((h[0]+d,),k,j) if type(h)==tuple else x


def at(x,d):
    h,k,j=x
    return (h[0]+d,k,j) if type(h)==tuple else x


def maximum(row):
    return max((h[0] for h,k,j in row if type(h)==tuple),default=None)


class Table:
    def __init__(self,body,seed,n,d,cut=12):
        self.body=body
        self.env={'I':(-1,1,0),'M':(0,pack(n),0)}
        self.d=d
        self.cut=cut
        self.wait=set()
        self.done=set()
        self.work=20000
        self.flat=lru_cache(None)(self.flat)
        self.guess=lru_cache(None)(self.guess)
        self.seed=run(seed,self.env,self.flat)

    def close(self):
        self.flat.cache_clear()
        self.guess.cache_clear()

    def level(self,h):
        return (h,1,0) if h else self.seed

    def unfold(self,x,y,call):
        h,p,j=x
        if j:return h,p,j-1
        if h==-1:return y
        if h==0:
            a,b,c=y
            if c or a==-1:return y
            return a,pack(b**p if a==0 else p*b),0
        if type(h)==tuple:
            require(h[0]>1)
            child=self.level((h[0]-1,))
        else:
            child=self.level(h-1)
        path=[]
        for i in range(p if p<12 else 25):
            if y in path:
                a=path.index(y)
                period=i-a
                require(p<12 or a<=12 and 12%period==0)
                return path[a+(p-a)%period]
            path.append(y)
            y=run(self.body,dict(self.env,A=child,B=y),call)
        require(p<12)
        return y

    def flat(self,x,y):
        self.work-=1
        require(self.work>=0)
        return self.unfold(x,y,self.flat)

    def sample(self,row,offset):
        return self.flat(*(at(x,offset) for x in row))

    def guess(self,row):
        """One constant or slope-one output. Samples propose, never prove."""
        self.wait.add(row)
        a=self.sample(row,0)
        b=self.sample(row,self.d)
        if a==b:return a
        require(a[0]>0 and b==(a[0]+self.d,*a[1:]))
        return (a[0],),*a[1:]

    def request(self,x,y):
        row=x,y
        m=maximum(row)
        if m is None:return self.flat(x,y)
        d=self.d
        diff=self.cut+(m-self.cut)%d-m
        require(diff>=0)
        answer=shift(self.guess(tuple(shift(z,diff) for z in row)),-diff)
        for t in range(0,diff,d):
            require(at(answer,t)==self.sample(row,t))
        if type(answer[0])==tuple:
            require(0<answer[0][0]<=m)
        return answer

    def verify(self):
        # Induct on the moving maximum. At equal maximum require an
        # acyclic dependency graph, even if an operand is duplicated.
        edges={}
        while self.wait:
            row=self.wait.pop()
            if row in self.done:continue
            self.done.add(row)
            require(len(self.done)<=800)
            edges[row]=set()
            m=maximum(row)
            def call(x,y):
                a=maximum((x,y))
                if a is not None:
                    require(a<=m)
                    if a==m:edges[row].add((x,y))
                return self.request(x,y)
            require(self.unfold(*row,call)==self.guess(row))
        visited=set()
        def visit(row):
            if row in visited:return
            require(row in edges)
            for dep in edges.pop(row):
                visit(dep)
            visited.add(row)
        for row in self.done:visit(row)
        return len(visited)


def height(t,n):
    if t==0:return n
    a,b=(height(x,n) for x in t)
    # Exact below twelve, sufficient residues above.
    return pack(b**a)


def audit(program,n,d,reject=False):
    counts,body,seed,tail=program
    h=1
    for x in counts:
        h=pack(h*height(x,pack(n)))
    c=Table(body,seed,n,d)
    try:
        # The period must divide 12 so the actual height is covered.
        require(12%d==0)
        top=c.level(h if h<12 else (12+h%d,))
        for code in tail:
            if code=='neighbour':
                child=c.level(h-1 if h<12 else (11+h%d,))
                top=c.request(top,child)
            else:
                top=c.request(top,run(code,c.env,c.flat))
        require(top[0]==0 and (top[2]>0 if reject else top[2]==0))
        return c.verify()
    finally:
        c.close()


@lru_cache(None)
def certificate(program):
    rows=0
    for n in range(2,24):
        for d in (1,2,3,4,6,12):
            try:
                rows+=audit(program,n,d)
                break
            except (Outside,RecursionError):
                continue
        else:return None
    return rows


def programs(t):
    if not lam(t):return
    for counts,u,seed,tail in split(t[0]):
        if not lam(u) or not tail:continue
        try:
            body=parse(u[0],('B','A','M'))
            # X_h (G^[h]) = (G^[h] S) X_{h-1} if G a b = b S a.
            loop=(u,)
            for clock in reversed(counts):loop=(clock,loop)
            if tail[0]==loop and body==(('B',parse(seed,('M',))),'A'):
                suffix=('neighbour',)+tuple(parse(y,('M',)) for y in tail[1:])
            else:
                suffix=tuple(parse(y,('M',)) for y in tail)
            yield tuple(counts),body,parse(seed,('M',)),suffix
        except Outside:
            pass


@lru_cache(None)
def witness(program):
    for n in range(2,12):
        try:
            audit(program,n,4,True)
            return n
        except (Outside,RecursionError):
            pass


def prove(t):
    for p in programs(simplify(t)):
        size=certificate(p)
        if size is not None and prefix(t):
            return 'yes',f'tower-dag-{size}'
        if n:=witness(p):
            return 'no','extra-wrapper',n
