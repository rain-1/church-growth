"""Integrate new formulas into the record order. See report 56."""
from collections import Counter
from functools import cmp_to_key
from pathlib import Path
import hashlib
import blc
import clocks36
import feedback36
import finish34 as old
import integrate as i
import lift36
import order35
import phase36
import records as r
import scale as m
import strata as s
import towers as t

SRC = Path('results/36')
OUT = Path('results/records36')
SCALE = 10000
BR = {int(j):v for j,_,v in r.read(r.BASE/'branches.csv')}
FR = list(r.read(SRC/'frontier.csv'))


def finite(e):
    if e=='n':
        return m.X
    if type(e)==int:
        return m.const(e)
    if e[0]=='iter':
        _,k,z,x,body=e
        if body==('*','n',x):
            return m.mul(finite(z),m.power(m.X,finite(k)))
        if z=='n' and body in [('*',x,('*',x,'n')),('*',x,('*','n',x)),('*','n',('*',x,x))]:
            # Write x = n^u. The translated exponent u+1 doubles.
            return m.power(m.X,m.sub(m.times(m.power(m.const(2),finite(k)),2),m.ONE))
        raise m.Unknown
    if e[0] not in ('^','*','-','+'):
        raise m.Unknown
    return {'^':m.power,'+':m.add,'-':m.sub,'*':m.mul}[e[0]](finite(e[1]),finite(e[2]))


def orbit(k):
    try:
        e=old.parse(k)
        if '(1+1)' in k:
            e=t.rewrite(e,('+',1,1),2)
        a=order35.ordinary(k,e)
        if a:
            t.check(a)
            return a
    except (AttributeError,KeyError,ValueError,AssertionError,TypeError,SyntaxError,m.Unknown):
        return


def anchors():
    pool=dict(zip([454,460,469,491,492,494,542,608,611,863,1350,1636],
                  i.anchors.values(),strict=True))
    for j in range(452,2041):
        if j in pool:
            continue
        k=BR[j][3:-5]
        if j in (456,457,1122):
            pool[j]=i.ordinary()[k]
        elif a:=orbit(k):
            pool[j]=a
    for a in pool.values():
        t.check(a)
    return pool


def relation(a,b):
    if a.speed!=b.speed:
        return t.compare(a.speed,b.speed),'speed'
    if t.separation(a,b,6):
        return 1,'separate'
    if t.separation(b,a,6):
        return -1,'separate'
    for x,y,sign in [(a,b,1),(b,a,-1)]:
        p=t.conjugacy(x,y)
        if p:
            return sign*p[0],'conjugate'
    # Different coordinates can conjugate BOTH sides to the same orbit.
    def root(v):
        if v.finish!='x' or v.step[:2]!=('^','x'):
            return
        z=v.step[2]
        if type(z)==tuple and z[:2]==('^','x') and t.height(z[2])<0:
            p=t.compound(z[2],t.N)
            return p,t.power(t.compound(v.seed,t.N),p)
    if (u:=root(a)) and (v:=root(b)) and a.clock==b.clock:
        p,x=u
        q,y=v
        for _ in range(max(0,a.offset-b.offset)):
            x=t.power(x,x)
        for _ in range(max(0,b.offset-a.offset)):
            y=t.power(y,y)
        if x==y:
            return t.compare(q,p),'common power'
    if t.separation(a,b,10):
        return 1,'long reserve'
    if t.separation(b,a,10):
        return -1,'long reserve'
    return None,'unknown'


# Holes in the reference grammar. Values give the lower neighbor, note 56.
HOLES={
    'iter(n, 1, x0 -> (n^((x0*x0)*x0)))':467,
    '(n^iter((n-2), n, x0 -> (x0^(x0*x0))))':467,
    'iter((n-1), n, x0 -> (x0^(x0*x0)))':467,
    '(n^(iter((n-2), n, x0 -> (x0^(x0*x0)))^n))':467,
    '5*n^(2^(2*n)) + 6':62, '(n^(n^(n-1)))':65,
    '5*n^(n^n + n + 1) + 6':72, '5*n^(n^n + n^2) + 6':72,
    '5*n^(2*n^n + 1) + 6':76, '((n*(n*(1+1)))^(n^n))':77,
}


class Placement:
    def __init__(self):
        self.labels={j*SCALE:v for j,v in BR.items()}
        self.rank={v:j for j,v in self.labels.items()}
        self.rank['5*g1^n + 6']=494*SCALE
        self.keys={}
        self.method={}
        self.expr={}
        self.proof={}
        self.forms={}
        self.edges=[]
        self.slots=Counter()

    def add(self,k,left):
        self.slots[left]+=1
        assert self.slots[left]<1000
        key=left*SCALE+self.slots[left]+(9000 if left==65 else 0)
        self.labels[key]=self.forms.get(k,'5*('+k+') + 6')
        return key

    def prepare(self):
        for file,digest in [('bounds','1a3784e3d88afb82f95d612095c6c5d14ca7d4e79953baa82cb5fd76d6ed79ea'),
                            ('frontier','37083fffc7342976cd5db5de248c8a02f1fef63f5bdfcd6469c9359bff4356cb')]:
            assert hashlib.sha256((SRC/(file+'.csv')).read_bytes()).hexdigest()==digest
        bounds={b:(j,blc.parse(g)) for j,b,g,_,_ in r.read(SRC/'bounds.csv')}
        fs={}
        os={}
        for j in range(1,441):
            try:
                fs[j]=s.law(finite(old.parse(BR[j])))
            except (SyntaxError,AssertionError,m.Unknown):
                pass
        for b,d,j,k in FR:
            if d=='profile':
                vs=s.profile(blc.parse(b))
                ks=tuple(map(s.render,vs))
                assert ' ; '.join(ks)==k
                self.keys[b]=ks
                for v,x in zip(vs,ks):
                    if x not in self.rank:
                        assert s.kind((v,))!='iterated growth'
                        self.forms[x]=x
                        fs[x]=v
                continue
            if d=='missing':
                case,g=bounds[b]
                assert case==j
                ks,self.proof[b]=lift36.branches(g,j)
                if not ks:
                    continue
            else:
                ks=(k,)
            self.expr[b]=' ; '.join(ks)
            self.keys[b]=ks
            for k in ks:
                try:
                    fs[k]=i.score(finite(old.parse(k)))
                except m.Unknown:
                    if a:=orbit(k):
                        os[k]=a
        return fs,os

    def merge(self,pool,guess,prove,tag):
        # Sorting only proposes a chain. Prove both boundaries of each gap,
        # plus every internal edge. Never bridge a skipped old rank by sorting.
        order=sorted(pool,key=cmp_to_key(lambda a,b:guess(pool[a],pool[b])))
        bounds=[j for j,k in enumerate(order) if type(k)==int]
        assert [order[j] for j in bounds]==sorted(k for k in pool if type(k)==int)
        for l,h in zip(bounds,bounds[1:]):
            left,right=order[l],order[h]
            prev=left
            chain=[]
            for k in order[l+1:h]:
                a,why=prove(pool[prev],pool[k])
                if a==0:
                    chain.append((k,prev,why))
                    continue
                c,how=prove(pool[k],pool[right])
                if c==0:
                    self.rank[k]=right*SCALE
                    self.method[k]=tag+' alias'
                    self.edges.append((k,'=',right,how))
                elif a==-1 and c==-1 and (right==left+1 or k in HOLES):
                    chain.append((k,None,why))
                    self.edges.extend([(prev,'<',k,why),(k,'<',right,how)])
                    if right!=left+1:
                        gap=HOLES[k]
                        self.edges.extend([(gap,'<',k,'cut'),(k,'<',gap+1,'cut')])
                    prev=k
            for k,alias,why in chain:
                if alias is None:
                    self.rank[k]=self.add(k,HOLES.get(k,left))
                    self.method[k]=tag
                else:
                    self.rank[k]=alias*SCALE if type(alias)==int else self.rank[alias]
                    self.method[k]=tag+' alias'
                    self.edges.append((k,'=',alias,why))

    def solve(self):
        fs,os=self.prepare()
        self.merge(fs,s.compare,lambda a,b:(s.compare(a,b),'scale'),'finite')
        refs=anchors()
        pool={**refs,**os}
        def guess(a,b):
            return t.compare(a.speed,b.speed) or t.compare(t.probe(a,6),t.probe(b,6))
        self.merge(pool,guess,relation,'orbit')
        races=feedback36.models(BR,(x for keys in self.keys.values() for x in keys if x not in self.rank))
        self.merge(races,feedback36.guess,lambda a,b:feedback36.compare(a,b,relation),'feedback')
        self.successors()
        clocks36.install(self,SCALE)
        phase36.insert(self,refs,SCALE)
        phase36.aliases(self)
        phase36.concatenate(self,refs,SCALE)
        return self

    def successors(self):
        # Each of these cuts is after the last finite insertion in its slot.
        for j,k in [(103,'((1+n)^(n^(n*n)))'),(110,'(n^((1+n)^(n*n)))'),
                    (147,'(n^((1+n)^(n^n)))')]:
            assert self.slots[j]=={103:3,110:1,147:0}[j]
            self.rank[k]=self.add(k,j)
            self.method[k]='successor base'
            self.edges.append(('#'+str(self.rank[k]-1),'<',k,'successor base'))
            self.edges.append((k,'<',j+1,'successor base'))


if __name__=='__main__':
    p=Placement().solve()
    print(Counter(p.method.values()))
    print({j:n for j,n in p.slots.items() if j in set(r.CUT.values())|{55,67,137}})
    print(Counter(d for b,d,j,k in FR if b not in p.keys or not all(x in p.rank for x in p.keys[b])))
