"""Additional numerical growth families. See notes 36 and 38."""
import higher as h
import integrate as i
import towers as t
from arithmetic import D,I,M,P,R,Z,it,KM,KKM,diagonal

SELF = h.SELF
A = 'a(J^n(1))'
B = 'a(J^n(n))'
C = 'a(J^(a(1))(1))'
DPOWER = 'a(L^n(1))'


def model(f):
    """Exact from eight, including the four self-application laws."""
    if len(f)!=1:
        if h.contract(f)==I:
            return 'n'
        return
    b=f[0]
    if b==(it(D,SELF),M):
        return DPOWER
    if b in ((it(SELF,SELF),M), (((((1,0),0),),SELF),M)):
        return A
    if b in (( (D,(M,SELF)), M), ((((0,0),1),),(M,SELF))):
        return B
    if b in ((((((0,0),0),),SELF),M), (((((0,0),0),1),),SELF)):
        return C
    if b==((it(R,1,1),Z),) or b in (it(((0,it(h.K,I,a)),),M) for a in [0,1]):
        return '0'
    p=h.family(f)
    if p and p[1] in ('peel','reverse','fixed-I'):
        if b==(it(R,KM),h.KZ):
            return '0'
        if b in (((it(R,I),KM),M),((it(h.APP,KKM),M),M)):
            return 'n^n'
        return 'n'


def flatten(k):
    for clock,count in [('n',t.N),('(n*n)',i.square),('(n^n)',i.P)]:
        for body,step in [('x1^x1',i.F),('n^x1',i.E),
                          ('x1^(x1*x1)',i.anchors[5655].step),
                          ('x1^(x1^x1)',i.anchors[5664].step)]:
            if k in (i.inner(clock,'x0',body),
                     f'iter({clock}, n, x0 -> iter(n, x0, x1 -> ({body})))'):
                return i.loop(step,t.mul(count,t.N))
    if k==i.inner('n','(x0^x0)','x1^x1'):
        return i.loop(i.F,t.plus(i.square,t.N))


def extend(rows,seen):
    """Lift an ordered family to a common longer clock."""
    def put(before,keys):
        at=next((j for j,(g,_) in enumerate(rows) if before in g),len(rows))
        assert before is None or at<len(rows)
        rows[at:at]=[([k],i.display(k)) for k in keys if k in seen or k in (A,B,C,DPOWER)]
    def same(clock):
        return [s.replace('iter(n, n, x0',f'iter({clock}, n, x0') for s in i.high()[5:]]
    put(i.high()[0],same('(n-1)'))
    leaders=[k for j,b,k in i.read('leaders')]
    put(leaders[1],[A,B]+same('(n*n)'))
    put(leaders[0],same('(n^n)'))
    put(None,[C,DPOWER])
