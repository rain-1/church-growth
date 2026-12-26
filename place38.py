"""Insert 38-bit index laws in the 37-bit chain by two proved inequalities."""
from collections import Counter
from functools import cache
from pathlib import Path

import blc
import feedback36
import finish34
import higher38
import heights37
import monomial38
import phase36
import place36 as p
from place37 import ERR, finite_form, race
import rally37
from records import read
import runs37
import strata
import window38

S = 10**10
OLD = Path('results/records37')
SRC = Path('results/38')
REF = {int(j):v for j,v in read(OLD/'branches.csv')}
FR = dict(enumerate(read(SRC/'frontier.csv'),1))
SIZE = 'size '


def label(k):
    if type(k)==int:
        return REF[k]
    return k[len(SIZE):] if k.startswith(SIZE) else '5*('+k+') + 6'


def index(k):
    if type(k)!=int:
        return k
    v=REF[k]
    return v[3:-5] if v.startswith('5*(') and v.endswith(') + 6') else SIZE+v


def attempt(f,*x):
    try:
        return f(*x)
    except ERR:
        return None


def prepare():
    extra=higher38.solve()
    keys={}
    finite={}
    peaks={b:int(peak) for b,_,_,peak in read(SRC/'exceptions.csv')}
    for i,(b,d,j,k) in FR.items():
        if d=='missing':
            ks=extra.get(b,())
        elif d=='profile':
            vs=strata.profile(blc.parse(b))
            assert k==' ; '.join(map(strata.render,vs))
            ks=tuple(SIZE+strata.render(v) for v in vs)
            for a,v in zip(ks,vs):
                if strata.kind((v,))!='iterated growth':
                    finite[a]=v
        else:
            assert d=='expr'
            ks=(k,)
        if ks:
            if b in peaks:
                ks=(str(peaks[b]),)
            keys[i]=tuple(SIZE+str(5*int(x)+6) if isinstance(x,str) and x.isdigit() else x for x in ks)
    return keys,finite


class Chain:
    def __init__(self):
        self.keys,self.finite=prepare()
        self.rank={SIZE+v:j for j,v in REF.items()}
        self.rank.update({index(j):j for j in REF})
        self.rank.update({'n':9*S,SIZE+'5*g1^n + 6':494*S})
        self.ids={}
        for i,ks in self.keys.items():
            for k in ks:
                if type(k)==int:
                    assert k in REF
                    self.rank[k]=k
                self.ids.setdefault(k,i)
        self.edges=[]
        self.gaps={}
        self.bounds={}
        self.order=list(REF)

    def todo(self):
        return [k for k in self.ids if k not in self.rank]

    def rows(self):
        return [i for i in FR if i not in self.keys or any(k not in self.rank for k in self.keys[i])]

    def insert(self,low,high,tag,model,prove):
        l0=self.order.index(low*S)
        h0=self.order.index(high*S)+1
        for k in self.todo():
            v=model(k)
            if v is None:
                continue
            l,h=l0-1,h0
            left=right=None
            while l+1<h:
                mid=(l+h)//2
                for pos in sorted(range(max(l+1,mid-128),min(h,mid+129)),key=lambda i:abs(i-mid)):
                    j=self.order[pos]
                    w=model(j)
                    if w is None:
                        continue
                    d,why=attempt(prove,v,w) or (None,'')
                    if d is None:
                        continue
                    if d==0:
                        self.rank[k]=j
                        self.edges.append((k,'=',j,why))
                    elif d>0:
                        l,left=pos,why
                    else:
                        h,right=pos,why
                    break
                else:
                    break
                if k in self.rank:
                    break
            if k in self.rank:
                continue
            if h!=l+1 or l<l0 or h==h0:
                self.gaps[k]=(tag,*[self.ids.get(a,a) for a in self.order[max(l,l0):min(h+1,h0)]])
                lo,why,hi,how=self.bounds.get(k,(None,None,None,None))
                if left and (lo is None or self.order.index(lo)<l):
                    lo,why=self.order[l],left
                if right and (hi is None or self.order.index(hi)>h):
                    hi,how=self.order[h],right
                self.bounds[k]=lo,why,hi,how
                continue
            self.edges.extend(((self.order[l],'<',k,left),(k,'<',self.order[h],right)))
            self.order.insert(h,k)
            h0+=1
            self.rank[k]=k
        print(tag,len(self.todo()),flush=True)

    def fuse(self):
        for f in (phase36.canonical,phase36.concat):
            known={}
            for k in [*self.order,*self.todo()]:
                e=index(k)
                if 'iter' not in e or e.startswith(SIZE):
                    continue
                z=attempt(lambda: f(finish34.parse(e)))
                if z is None:continue
                if type(k)==int or k in self.rank:
                    assert known.setdefault(z,k)==k,(k,known[z],z)
                elif z in known:
                    self.rank[k]=known[z]
                    self.edges.append((k,'=',known[z],'fuse'))

    def solve(self):
        @cache
        def finite(k):
            e=index(k)
            if e in self.finite:
                return self.finite[e]
            if e.startswith(SIZE):
                return attempt(lambda: strata.law(p.finite(finish34.parse(e[len(SIZE):]))))
            return finite_form(e) or attempt(lambda:p.i.score(monomial38.eliminate(finish34.parse(e))))
        self.insert(1,440,'finite',finite,lambda a,b:(strata.compare(a,b),'scale'))
        anchors={j*S:v for j,v in p.anchors().items()}
        @cache
        def model(k):
            s=index(k)
            v=anchors.get(k) or p.orbit(s) or attempt(lambda:monomial38.flat(finish34.parse(s)))
            w=attempt(runs37.model,s,v)
            if v or w:return v,w
        def compare(a,b):
            if a[0] and b[0]:
                r=p.relation(a[0],b[0])
                if r[0] is not None:return r
            if a[1] and b[1]:
                return runs37.compare(a[1],b[1])
        self.fuse()
        self.insert(452,2040,'orbit',model,compare)
        @cache
        def bracket(k):
            s=index(k)
            a,w=model(k) or (None,None)
            a=a or attempt(window38.normalized,k,s)
            low,high=(a,a) if a else attempt(window38.endpoints,s) or (None,None)
            slope=window38.height(k) or (low.speed if low else attempt(window38.layers,w))
            if slope is not None:
                return low,high,slope
        self.insert(452,2024,'bracket',bracket,window38.compare)
        @cache
        def clock(k):
            e=attempt(finish34.parse,index(k))
            if e and attempt(heights37.layers,e):
                return e
        self.insert(2024,2041,'clock',clock,heights37.compare)
        races={j*S:a for j,a in feedback36.models(p.BR,[]).items()}
        @cache
        def round_model(k):
            s=index(k)
            if k in races:
                return races[k],attempt(rally37.compile,races[k].tree)
            if 'x1' in s:
                v=race(s)
                w=rally37.build(s)
                if v or w:return v,w
        def compare_round(a,b):
            if a[0] and b[0]:
                r=feedback36.compare(a[0],b[0],p.relation)
                if r[0] is not None:return r
            if a[1] and b[1]:
                return rally37.compare(a[1],b[1])
        self.insert(2060,2202,'race',round_model,compare_round)
        self.fuse()
        import cuts38
        cuts38.apply(self,FR,SRC/"frontier.csv",S)
        import synchronize38
        synchronize38.install(self,index,S)
        return self

    def report(self):
        print(len(self.rows()),Counter(FR[i][1] for i in self.rows()))
        print(Counter(self.gaps.get(k,('?',))[0] for k in self.todo()))
        with open('work/todo38','w') as f:
            for k in self.todo():
                print(self.ids[k],*self.gaps.get(k,['?']),k,file=f)

if __name__=='__main__':
    Chain().solve().report()
