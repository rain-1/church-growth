"""Recognize repeated rank constructors and bound their diagonal degree (note 78)."""
from dataclasses import dataclass

from symbolic import lam,app
from arithmetic import KM
import blc
import tier35
from place37 import FR

# With b the right argument and a the predecessor, the two possible
# contractions around (b a) either apply a once or use the result as
# an iteration count starting at one copy of a.
CONTRACTION={((1,(0,1)),0):0,(((0,1),1),0):1}


@dataclass(frozen=True)
class Degree:
    extra:int
    skip:int
    clock_power:int

    def level(self,n):
        m=n**self.clock_power-self.skip
        if m<1:raise ValueError
        return 1+m*(m-1)//2+self.extra*(m-1)

    def certificate(self):
        m='n' if self.clock_power==1 else f'n^{self.clock_power}'
        if self.skip:m=f'({m}-1)'
        return f'1+{m}*({m}-1)/2'+(f'+({m}-1)' if self.extra else '')


def infer(f):
    if not (lam(f) and app(f[0]) and f[0][1]==0 and app(f[0][0])):return
    op,seed=f[0][0]
    if seed not in (KM,0):return
    k=0
    while app(op) and op[0]==0:
        k+=1
        op=op[1]
    if k and lam(op) and lam(op[0]):
        delta=CONTRACTION.get(op[0][0])
        if delta is not None:return Degree(delta,int(seed==KM),k)


def check_triangle(m,delta):
    """Replay the degree calculation without materializing numerical indices."""
    levels={}
    cost={}
    for i in range(1,m+1):
        levels[i]=1 if i==1 else cost[i-1,i-1]+delta
        for j in range(1,i+1):
            for a,b in ((j,i),(i,j)):
                d=(levels[b]+1 if a==1 else
                   max(cost[b,a-1]+1,cost[a-1,a-1]+delta,cost[a-1,b]+1))
                assert d<=levels[i]+j
                if a<=b:assert d==levels[b]+a
                cost[a,b]=d
    return levels[m]


def install(c):
    cert={}
    for i,(b,_,case,_) in FR.items():
        if i in c.p.keys:continue
        if law:=infer(tier35.simplify(blc.parse(b))):
            cert[case]=law
    assert len(cert)==2 and all((v.clock_power,v.skip)==(1,1) for v in cert.values())
    order=sorted(cert,key=lambda case:cert[case].extra)
    assert [cert[k].extra for k in order]==[0,1]
    c.after(2222.000011,*order,before=c.cases['G634'],rule='quadratic rank')
    return [(case,cert[case].extra,cert[case].certificate()) for case in order]
