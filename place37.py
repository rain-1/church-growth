"""Compare symbolic laws with the pinned record atlas. All IDs in frontier order."""
from collections import Counter,defaultdict
from functools import cmp_to_key
import hashlib

import blc
import feedback36
import finish34
import lift36
import place36 as p
import records
import scale
import strata
import tier35
import towers as t
from growth37 import OUT,OLD,read

S=10**6
REF={int(j):v for j,v in read(OLD/'branches.csv')}
assert hashlib.sha256((OUT/'frontier.csv').read_bytes()).hexdigest()==(
    '9bfdd90e84d9e72fb935a41dd3db6c5cbc4d8e57b12635fc9c54713145d459fa')
FR=dict(enumerate(read(OUT/'frontier.csv'),1))
BOUND={b:(j,r,x) for j,b,g,r,x in read(OUT/'bounds.csv')}


def prepare():
    keys={}
    finite={}
    for i,(b,d,j,k) in FR.items():
        if d=='missing':
            c,r,x=BOUND[b]
            assert c==j
            f=tier35.simplify(blc.parse(b))
            ks,_=lift36.branches(f,'')
            if not ks and r in ('closed-I','observations'):
                ks=(x or 'n',)
        elif d=='profile':
            vs=strata.profile(blc.parse(b))
            ks=tuple(map(strata.render,vs))
            assert k==' ; '.join(ks)
            for a,v in zip(ks,vs):
                if strata.kind((v,))!='iterated growth':
                    finite[a]=v
        else:
            ks=(k,)
        if ks:
            keys[i]=ks
    return keys,finite


ERR=(ValueError,AssertionError,TypeError,KeyError,AttributeError,IndexError,SyntaxError,scale.Unknown)


def index(j):
    v=REF[j]
    return v[3:-5] if v.startswith('5*(') and v.endswith(') + 6') else v


def finite_form(k):
    try:
        v=p.finite(finish34.parse(k))
        return p.i.score(v)
    except ERR:
        return


def race(k):
    try:
        return feedback36.compile_race(finish34.parse(k))
    except ERR:
        return


class Ledger:
    def __init__(self):
        self.keys,self.finite=prepare()
        self.rank={v:j for j,v in REF.items()}
        self.rank.update({index(j):j for j in REF if index(j)!=REF[j]})
        self.rank['5*g1^n + 6']=494*S
        self.rank['n']=9*S
        self.rank['0']=S
        self.edges=[]
        self.slots=defaultdict(list)
        self.gaps={}
        self.ids={}
        for i,ks in self.keys.items():
            for k in ks:
                self.ids.setdefault(k,i)

    def todo(self):
        return [k for k in self.ids if k not in self.rank]

    def merge(self,models,guess,prove,lo,hi,tag):
        # A probe can propose a chain, never certify it.
        order=sorted(models,key=cmp_to_key(lambda a,b:guess(models[a],models[b])))
        old=[j for j in REF if lo<=j<=hi]
        pos={a:i for i,a in enumerate(old)}
        bounds=[j for j,k in enumerate(order) if type(k)==int]
        refs=[order[j] for j in bounds]
        assert refs==sorted(refs),[(a,b) for a,b in zip(refs,refs[1:]) if a>b]
        for l,h in zip(bounds,bounds[1:]):
            a,b=order[l],order[h]
            prev=a
            for k in order[l+1:h]:
                x,why=prove(models[prev],models[k])
                y,how=prove(models[k],models[b])
                if x==0 or y==0:
                    same=prev if x==0 else b
                    self.rank[k]=same if type(same)==int else self.rank[same]
                    self.edges.append((k,'=',same,why if x==0 else how))
                elif x==-1 and y==-1 and pos[a]+1==pos[b]:
                    self.slots[a].append(k)
                    self.rank[k]=(a,k)
                    self.edges.extend([(prev,'<',k,why),(k,'<',b,how)])
                    prev=k
                else:
                    self.gaps[k]=(tag,a,b,x,y)
        print(tag,len(models),len(self.todo()),flush=True)

    def solve(self):
        old={}
        for j,v in REF.items():
            if j>440*S:break
            try: old[j]=strata.law(p.finite(finish34.parse(v)))
            except ERR:pass
        for k in self.todo():
            if k not in self.finite and (v:=finite_form(k)):
                self.finite[k]=v
        self.merge({**old,**{k:self.finite[k] for k in self.todo() if k in self.finite}},
                   strata.compare,lambda a,b:(strata.compare(a,b),'scale'),S,440*S,'finite')
        refs={j*S:a for j,a in p.anchors().items()}
        for j in REF:
            if 452*S<=j<=2040*S and j not in refs and (a:=p.orbit(index(j))):
                refs[j]=a
        orbits={**refs,**{k:a for k in self.todo() if (a:=p.orbit(k))}}
        def guess(a,b):
            return t.compare(a.speed,b.speed) or t.compare(t.probe(a,6),t.probe(b,6))
        self.merge(orbits,guess,p.relation,452*S,2040*S,'orbit')
        races={j*S:a for j,a in feedback36.models(p.BR,[]).items()}
        for j in REF:
            if 2064*S<=j<=2162*S and j not in races and (a:=race(index(j))):
                races[j]=a
        races.update({k:a for k in self.todo() if 'x1' in k and (a:=race(k))})
        self.merge(races,feedback36.guess,lambda a,b:feedback36.compare(a,b,p.relation),
                   2064*S,2162*S,'race')
        import switch37
        switch37.insert(self,orbits)
        import rally37
        rally37.install(self)
        return self

    def report(self):
        print(len(self.rank),len(self.edges),len(self.todo()))
        print(Counter(x[0] for k,x in self.gaps.items() if k not in self.rank))
        print(Counter(d for i,(b,d,j,k) in FR.items() if i not in self.keys or any(x not in self.rank for x in self.keys[i])))
        with open('work/todo37','w') as f:
            for k in self.todo():
                print(self.ids[k],*self.gaps.get(k,['?']),k,file=f)

if __name__=='__main__':
    Ledger().solve().report()
