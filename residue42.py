"""Finite congruences for closure powers and literal output shape. Note 256."""
from functools import lru_cache

from correlated42 import prefix
from symbolic import I, free, app
from reversal_table import Outside, require

ONE = (((1,0),),)


class Machine:
    def __init__(self, budget=4000, modulus=12):
        require(modulus in (12,60))
        self.modulus=modulus
        self.ids = {}
        self.values = []
        self.remaining = budget
        self.call = lru_cache(None)(self.call)
        self.visit = lru_cache(None)(self.visit)

    def pack(self,n):
        return n if n<self.modulus else self.modulus+n%self.modulus

    def put(self,*v):
        if v not in self.ids:
            self.ids[v] = len(self.values)
            self.values.append(v)
        return self.ids[v]

    def tick(self):
        self.remaining -= 1
        require(self.remaining >= 0)

    def visit(self,t,env):
        self.tick()
        if type(t)==int:
            return env[t]
        if app(t):
            return self.call(self.visit(t[0],env),self.visit(t[1],env))
        if t==I:
            return self.put('I')
        if t==ONE:
            return self.put('N',1)
        if not free(t[0]):
            return self.put('K',self.visit(t[0],(None,)+env))
        # Expand a composition only when the prefix is independent of
        # the bound variable. A neutral f and lambda z.f z stay distinct.
        b=t[0]
        if app(b) and not free(b[0]):
            f=b[0]
            k=0
            while app(b) and b[0]==f:
                b=b[1]
                k+=1
            if b==0:
                g=self.visit(f,(None,)+env)
                return self.call(self.put('N',self.pack(k)),g)
        return self.put('L',t[0],tuple(v if free(t[0],i+1) else None for i,v in enumerate(env)))

    def call(self,x,y):
        self.tick()
        tag,*data=self.values[x]
        if tag=='I':
            return y
        if tag=='K':
            return data[0]
        if tag=='L':
            return self.visit(data[0],(y,)+data[1])
        if tag in ('f','x','word','bad'):
            if tag=='f' and self.values[y][0] in ('x','word'):
                return self.put('word')
            return self.put('bad')
        if tag=='N':
            k,=data
            op,*args=self.values[y]
            if op=='N':
                return self.put('N',self.pack(args[0]**k))
            if (k==1 and op in ('L','P')) or op in ('I','K'):
                return y
            if op=='P':
                return self.put('P',args[0],self.pack(args[1]*k))
            return self.put('P',y,k)
        if tag=='P':
            g,k=data
            path=[]
            cut=self.modulus
            for j in range(k if k<cut else 2*cut+1):
                if y in path:
                    a=path.index(y)
                    period=j-a
                    require(k<cut or (a<=cut and cut%period==0))
                    return path[a+(k-a)%period]
                path.append(y)
                y=self.call(g,y)
            require(k<cut)
            return y
        raise Outside

    def close(self):
        self.call.cache_clear()
        self.visit.cache_clear()

    def evaluate(self,t,n):
        require(n>=2)
        return self.call(self.visit(t,()),self.put('N',self.pack(n)))

    def check(self,t,n):
        x=self.evaluate(t,n)
        if self.values[x][0]=='N' or self.values[x]==('K',self.put('I')):
            return 'numeral'
        for marker in ('f','x'):
            if self.values[x][0] in ('f','x','word','bad'):
                return 'short'
            x=self.call(x,self.put(marker))
        return 'numeral' if self.values[x][0] in ('word','x') else 'shape'


def check(t,n,budget=4000,modulus=12):
    m=Machine(budget,modulus)
    try:
        return m.check(t,n)
    except (Outside,RecursionError):
        return None
    finally:
        m.close()


def prove(t):
    complete=True
    for n in range(2,24):
        # If completeness has been lost, still search for a witness.
        if not complete and n>12:
            break
        outcome=check(t,n)
        if outcome is None:
            fine=check(t,n,8000,60)
            if fine is not None and fine!='numeral':
                return 'no','fine-'+fine,n
            # A finer success below 12 still covers the entire singleton.
            if fine is None or n>=12:
                complete=False
        elif outcome!='numeral':
            return 'no','residue-'+outcome,n
    if complete and prefix(t):
        return 'yes','residue-closure'
