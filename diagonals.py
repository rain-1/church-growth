"""Index extraction when a program builds an input-dependent number of maps."""
from dataclasses import dataclass
from arithmetic import D, diagonal
from higher import shapes, DOUBLE, LEFT


@dataclass(frozen=True)
class Map:
    level: str
    seed: str
    copies: str = '1'


@dataclass(frozen=True)
class Lift:
    copies: str = '1'


def product(a,b):
    return b if a=='1' else a if b=='1' else f'({a}*{b})'


def apply(a,b):
    # Strings represent numerical indices. Lift is the operator B itself.
    if isinstance(a,str):
        if isinstance(b,str):
            return f'({b}^{a})'
        count=product(b.copies,a)
        return Lift(count) if isinstance(b,Lift) else Map(b.level,b.seed,count)
    if isinstance(a,Lift):
        if isinstance(b,str):
            return Map(a.copies,b)
        if isinstance(b,Map) and b.copies=='1':
            i,j=sorted((b.level,a.copies),key=lambda k:k=='1')
            return Map(f'({i}+{j})',b.seed)
    if isinstance(a,Map) and isinstance(b,str):
        # Fuse adjacent applications of exactly the same map.
        key=f'h[{a.level},{a.seed}]'
        if b==key+'(x)' and a.copies=='x':
            return key+'^(x+1)(x)'
        if a.copies=='1' and b==key+'^x(x)':
            return key+'^(x+1)(x)'
        count='' if a.copies=='1' else '^'+a.copies
        return key+count+'('+b+')'
    raise ValueError('outside the map calculus')


def execute(tree,t,x):
    if tree in (0,1):
        return (x,t)[tree]
    if len(tree)!=2:
        raise ValueError('expected an application tree')
    return apply(*(execute(a,t,x) for a in tree))


def compile_self(f):
    """Compile (λx.x x) (λt a.body) on a numerical input, n >= 2."""
    if len(f)!=2 or f[0]!=D or type(f[1])!=tuple or len(f[1])!=1:
        return
    inner=f[1][0]
    if type(inner)!=tuple or len(inner)!=1:
        return
    try:
        step=execute(inner[0],Map('i','u'),'x')
        result=execute(inner[0],Lift(),'n')
    except ValueError:
        return
    if isinstance(step,str) and isinstance(result,str):
        return step,result


RULES={
    '(x^(h[i,u]^x(x)^x))':'U',
    '(x^h[i,u]^x((x^x)))':'V',
    '(x^h[i,u]^(x^x)(x))':'B',
    '(x^(x^h[i,u]^x(x)))':'W',
    '(x^h[i,u]^(x+1)(x))':'R',
    'h[i,u]^x(x)':'G',
}


def classify(f):
    compiled=compile_self(f)
    if compiled and compiled[0] in RULES:
        step,output=compiled
        return output.replace('h[',RULES[step]+'[')
    if len(f)==1:
        for name,op in [('G',diagonal(((0,1),0))),('T',DOUBLE),('S',LEFT)]:
            if f[0] in shapes(op):
                j=shapes(op).index(f[0])
                ans=('h[n,n]^n(n)','h[n,(n^n)](n)','(n^h[n,n](n))','h[(n^n),n](n)')[j]
                return ans.replace('h[',name+'[')


# Increasing. A slot denotes an exact recurrence, independent of the spelling.
ORDER = (
    '(n^S[n,n](n))','S[n,(n^n)](n)',
    '(n^G[n,n](n))','G[n,(n^n)](n)',
    '(n^W[n,n](n))','V[n,(n^n)](n)',
    '(n^T[n,n](n))','T[n,(n^n)](n)',
    'S[n,n]^n(n)','G[n,n]^n(n)','U[n,n]^n(n)','T[n,n]^n(n)',
    'R[(n+1),n](n)',
    'G[(n^n),n](n)','T[(n^n),n](n)','B[(n^n),n](n)',
)


@dataclass(frozen=True)
class TreeClock:
    leaves: int
    accepts_zero: bool
    index: object  # towers.compound expression for the count

    def compare(self,other):
        """Eventual sign of the output difference, including exact ties."""
        import towers as t
        return t.compare(t.compound(self.index,t.N),t.compound(other.index,t.N))


def tree_clock(f):
    """Recognize D (λt a.Q(a) t a a) for any application tree Q. Note 42."""
    if len(f)!=2 or f[0]!=D:
        return
    body=f[1]
    for _ in range(2):
        if type(body)!=tuple or len(body)!=1:
            return
        body=body[0]
    for arg in (0,0,1):
        if type(body)!=tuple or len(body)!=2 or body[1]!=arg:
            return
        body=body[0]

    def visit(q):
        if q==0:
            return TreeClock(1,False,'n')
        if type(q)==tuple and len(q)==2:
            a,b=map(visit,q)
            if a and b:
                # At zero the tree returns I iff left is Z or right is I.
                return TreeClock(a.leaves+b.leaves,not a.accepts_zero or b.accepts_zero,
                                 ('^',b.index,a.index))
    return visit(body)
