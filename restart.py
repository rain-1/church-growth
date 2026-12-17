"""Certificates for feedback loops and for changes of inner operation (notes 47–48)."""
from dataclasses import dataclass
from functools import cmp_to_key

import races
import towers as t


def shift(e):
    """Move an available first step from the seed into a shortened loop."""
    inner=races.inner(e)
    _,k,s,w,g=inner
    if type(k)==tuple and k[0]=='-' and k[2]==1:
        for seed in (e[3],'n'):
            if s==t.rewrite(g,w,seed):
                return t.rewrite(e,inner,('iter',k[1],seed,w,g))
    return e


def decoration(a,b):
    """Compare a final power with one step already absorbed in the seed."""
    def split(e):
        h=races.inner(e)
        _,count,s,w,g=h
        if h==e[4]:
            for seed in ('n',e[3]):
                if s==t.rewrite(g,w,seed):
                    return ('iter',count,seed,w,g),t.rewrite(g,w,'out')
        return h,t.rewrite(e[4],h,'out')
    (h,f),(k,g)=map(split,(a,b))
    if races.normal(h)!=races.normal(k):
        return
    for chain in [('out',('^','n','out'),('^','x0','out')),
                  ('out',('^','out','n'),('^','out','x0'))]:
        if f in chain and g in chain:
            return chain.index(f)-chain.index(g)


def band(e):
    """Admissible clock classes in the pinned inventory, in eventual order."""
    k=races.inner(e)[1]
    if type(k)==tuple and k[0]=='-':
        k=k[1]
        if k==('^','x0','x0'):
            return 3
    if k in ('x0',('*',2,'x0')):
        return 0
    if k[0]=='*':
        return 1
    if k==('^','x0','n'):
        # n-powers with the F seed have a different second-step comparison.
        return 4 if races.inner(e)[4]==('^','x1','x1') else 2
    assert k in [('^','n','x0'),('^','x0','x0')]
    return 5


def feedback(pool):
    """Order a ledger of x-dependent loops. Cross-band lemmas are in note 47."""
    pool={j:shift(e) for j,e in pool.items()}
    for e in pool.values():
        k=races.inner(e)[1]
        if k==('*',2,'x0') or type(k)==tuple and k[0]=='-':
            k=k[1] if k[0]=='-' else k
            if k==('*',2,'x0'):
                k='x0'
            # Validate the underlying schema after stripping a bounded offset.
            inner=races.inner(e)
            tree=t.rewrite(e,inner,('iter',k,*inner[2:]))
            for base in ('x0','x1'):
                tree=t.rewrite(tree,('^',('^',base,'x1'),'x1'),('^',base,('*','x1','x1')))
            races.validate(tree)
        else:
            races.validate(e)
    first={k:races.initial(e) for k,e in pool.items()}
    level={}
    r=0
    for k,d,why in t.chain(first):
        r+=bool(d)
        level[k]=r
    def cmp(a,b):
        return (band(pool[a])-band(pool[b]) or level[a]-level[b] or
                t.compare(races.clock(pool[a]),races.clock(pool[b])) or
                t.compare(races.prefix(pool[a])[0],races.prefix(pool[b])[0]))
    prev=None
    for j in sorted(pool,key=cmp_to_key(cmp)):
        if prev is None:
            yield j,-1,'start'
        else:
            a,b=pool[prev],pool[j]
            if band(a)!=band(b):
                yield j,-1,('band',band(a),band(b))
            elif level[prev]!=level[j]:
                sign,proof=t.relation(first[prev],first[j])
                assert sign==-1
                yield j,-1,('first',proof)
            elif races.normal(a)==races.normal(b):
                yield j,0,'normalized identity'
            elif (d:=decoration(a,b)) is not None:
                assert d<=0
                yield j,-int(d<0),'final power'
            else:
                yield j,*races.tied(a,b)
        prev=j


@dataclass(frozen=True)
class Phase:
    """Initial orbit and total number of exponential layers over all phases."""
    start: t.Orbit
    layers: int

    @classmethod
    def plain(cls,orbit):
        return cls(orbit,t.plus(orbit.speed,t.const(orbit.remainder)))

    def prefix(self,k):
        h=t.height(self.start.step)
        assert h>0
        x=t.run(self.start.step,self.start.seed,k)
        assert t.compare(x,t.D)>=0
        return x,t.operate('-',self.layers,t.const(h*k))


def phase_order(a,b,k=7):
    """Sufficient test given the envelope hypotheses in note 48."""
    x,r=a.prefix(k)
    y,s=b.prefix(k)
    delta=t.operate('-',r,s)
    terms=dict(t.nodes[delta])
    d=terms.pop(t.ZERO,0)
    if terms:
        return t.compare(t.pack(terms),t.ZERO),'height polynomial'
    def beats(x,y,d):
        return t.compare(t.tower(max(d,0),x),
                         t.power(t.tower(max(-d,0),t.power(y,t.D)),t.D))>0
    if beats(x,y,d):
        return 1,('prefix',k,d)
    if beats(y,x,-d):
        return -1,('prefix',k,d)


def phased(e):
    """Compile a sequence of power loops with seeds and final decorations."""
    if not list(t.loops(e)):
        return
    if type(e)==tuple and e[0]=='iter':
        _,count,seed,w,step=e
        if list(t.loops(count)) or list(t.loops(step)):
            raise ValueError('nonstationary clock or body')
        g=t.rewrite(step,w,'x')
        assert t.height(g)>0
        if (prior:=phased(seed)) is None:
            return Phase.plain(t.orbit(e))
        height=t.mul(t.compound(count,t.N),t.const(t.height(g)))
        return Phase(prior.start,t.plus(prior.layers,height))
    loop,=set(t.loops(e))
    prior=phased(loop)
    h=t.height(t.rewrite(e,loop,'x'))
    assert h>=0
    return Phase(prior.start,t.plus(prior.layers,t.const(h)))


def block(e):
    """First block and the height polynomial of a frozen-parameter loop."""
    _,outer,seed,x,g=e
    (_,count,s,y,step)=h=races.inner(e)
    assert x=='x0' and y=='x1' and seed=='n' and x not in str(count)
    first=races.initial(('iter','n',seed,x,g))
    # The first block starts at n. Later blocks start above every fixed tower.
    # Measure the first inner update at that state separately from later ones.
    def height(z):
        return t.height(t.rewrite(z,x,'x'))
    entry=height(t.rewrite(step,y,s))
    body=t.height(t.rewrite(t.rewrite(step,x,'n'),y,'x'))
    finish=t.height(t.rewrite(t.rewrite(g,x,'n'),t.rewrite(h,x,'n'),'x'))
    assert body>0 and entry>=0 and finish>=0
    cost=t.plus(t.mul(t.compound(count,t.N),t.const(body)),t.const(entry-body+finish))
    extra=t.mul(t.operate('-',t.compound(outer,t.N),t.ONE),cost)
    return Phase(first,t.plus(Phase.plain(first).layers,extra))


def checkpoint(a,b,k=7):
    """Test two frozen blocks on a common input above every fixed tower.

    Require equal inner counts and elementary steps satisfying note 48.
    This compares blocks. The caller must separately justify reaching an
    ordered pair of states and the treatment of the final block.
    """
    x,y='x0','x1'
    def state(e):
        _,count,seed,w,g=races.inner(e)
        assert w==y and e[3]==x
        # A variable exponent that is constant in y can change the height
        # after a restart. Use the change of coordinates for those instead.
        def valid(f):
            if f in (x,y,'n'):
                return True
            op,l,r=f
            return (op in ('*','^') and valid(l) and valid(r) and
                    (op!='^' or y in str(r)))
        if not valid(g):
            raise ValueError('requires a different coordinate')
        _,z,h=races.prefix(e,k)
        rate=t.height(t.rewrite(t.rewrite(g,x,'n'),w,'x'))
        return z,t.plus(t.mul(t.compound(count,t.N),t.const(rate)),t.const(h-rate*k))
    u,r=state(a)
    v,s=state(b)
    D=t.power(t.STATE,t.const(10))
    assert min(t.compare(u,D),t.compare(v,D))>0
    delta=dict(t.nodes[t.operate('-',r,s)])
    d=delta.pop(t.ZERO,0)
    assert not delta
    if t.compare(t.tower(max(-d,0),v),
                 t.power(t.tower(max(d,0),t.power(u,D)),D))>0:
        return -1,('restart',k,d)


def coordinate(loop):
    """Infer p and the recurrence for z=y^p. No roots or logarithms in the proof.

    Factors of y in the exponent contribute by addition to p. Reject all
    exponents containing the moving variable except in a base y.
    """
    _,count,seed,y,step=loop
    if type(step)!=tuple or step[0]!='^':
        return
    def exponent(e):
        if e==y:
            return 1
        if type(e)!=tuple:
            return
        op,a,b=e
        if op=='^' and a==y and y not in str(b):
            return b
        if op=='*':
            u,v=exponent(a),exponent(b)
            if u is not None and v is not None:
                return u+v if type(u)==type(v)==int else ('+',u,v)
    p=exponent(step[2])
    if p is None:
        return
    base=step[1]
    if base==y:
        z='z'
    elif y not in str(base):
        z=('^',base,p)
    else:
        return
    return p,('iter',count,('^',seed,p),'z',('^',z,'z'))
