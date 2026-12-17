"""Symbolic comparison rules for the last record frontier (notes 59–62)."""
from dataclasses import dataclass
import blc
import arithmetic as ar
import towers as t
import races
import restart
import place36
import phase36
import records


def clock(tree):
    """A nonempty application tree of positive numerals on the tail."""
    if tree == 0:
        return 'n'
    if not (type(tree) == tuple and len(tree) == 2):
        raise ValueError
    a, b = map(clock, tree)
    return f'({b}^{a})'


def multiplicity(f):
    """Extract the variable lower row of a right-rank iteration."""
    if not ar.lam(f) or not ar.app(f[0]):
        return
    loop, arg = f[0]
    if not ar.app(loop) or not ar.app(loop[0]):
        return
    (count, step), seed = loop
    if step != ((0, (((0,1),0),)),) or seed not in (ar.M,ar.KM):
        return
    try:
        clock(arg)
        return lower_row(clock(count),seed == ar.KM)
    except ValueError:
        return


def lower_row(k, strip):
    return f'g[2*{k}-{4 if strip else 2}](n)'


def counter(f):
    """Infer a scalar update and consumer for composition powers.

    The clock and the repeated numeral may independently be any nonempty
    application tree on the input. See note 61 for the arithmetic.
    """
    if not ar.lam(f) or not ar.app(f[0]):
        return
    loop, end = f[0]
    if not ar.app(loop) or not ar.app(loop[0]):
        return
    (count,step), seed = loop
    try:
        k = clock(count)
    except ValueError:
        return
    if not ar.lam(step) or not ar.app(step[0]) or step[0][1]!=0:
        return
    left = step[0][0]
    double = left == (0,0)
    if not (ar.app(left) and left[0]==0):
        return
    if seed == ar.D:
        if double or end != ar.KM:
            return
        try:
            base = clock(down(left[1]))
        except ValueError:
            return
        return k, 'j*F^j('+base+')', 'F^(j-1)(n)'
    if not (ar.lam(seed) and ar.app(seed[0]) and seed[0][0]==0):
        return
    base = seed[0][1]
    if not double and left[1]!=base:
        return
    if end not in (ar.KM,ar.I):
        return
    try:
        u = clock(down(base))
    except ValueError:
        return
    if end==ar.KM and u!='n':
        return
    return k, 'j*T_'+u+('(2*j-1)' if double else '(j)'), 'T_'+u+'(j-1)'


def down(t):
    if type(t)==int:
        if t<1:
            raise ValueError
        return t-1
    return tuple(map(down,t))


@dataclass(frozen=True)
class Restart:
    """An n-step increasing block from the previous outer state."""
    step: tuple
    seed: str

    @classmethod
    def parse(cls,e):
        _,outer,z,x,body=e
        _,k,seed,y,step=body
        if (e[0],outer,z,x,body[0],k,y)!=('iter','n','n','x0','iter','n','x1'):
            return
        if seed not in ('n',x):
            return
        # The grammar guarantees positivity, monotonicity and a uniform
        # bound by E^h(y^4) once y>=x. The first update reaches x.
        def depth(g):
            if g==y:
                return 0
            if not isinstance(g,tuple):
                raise ValueError
            op,a,b=g
            if a not in (x,'n'):
                raise ValueError
            if op=='^':
                return 1+depth(b)
            if op=='*' and b==y:
                return 0
            raise ValueError
        try:
            if not 1<=depth(step)<=2:
                return
        except ValueError:
            return
        if seed=='n' and x not in str(step):
            return
        return cls(step,seed)

    def tree(self):
        return ('iter','n','n','x0',('iter','n',self.seed,'x1',self.step))

    def compare(self,other):
        # At the first block both x and n equal n. On all later inputs
        # x dominates every fixed tower. Compare from a common restart.
        a,b=self.tree(),other.tree()
        initial=lambda s:t.rewrite(s.step,'x0','n')
        if initial(self)!=initial(other):
            return
        for left,right,sign in [(a,b,-1),(b,a,1)]:
            if restart.checkpoint(left,right):
                return sign


def verify(p):
    """Replay independent arithmetic and syntax checks. Return proven edges."""
    bounds={j:blc.parse(g) for j,b,g,*_ in records.read(place36.SRC/'bounds.csv')}
    def term(i):
        return bounds[p.inputs[i][2]]
    assert multiplicity(term(102))=='g[2*n-4](n)'
    words={i:full_layers(term(i)) for i in (111,112,113)}
    for i,j in [(112,113),(113,111)]:
        k,u=words[i]
        l,v=words[j]
        assert k==l and layer_compare(u,v)==-1
        assert p.laws[i][0]<p.laws[j][0]
        yield i,'full layers '+u+' below '+v,j
    schema = {
        81: ('n','j*T_n(2*j-1)','T_n(j-1)'),
        82: ('n','j*F^j(n)','F^(j-1)(n)'),
        83: ('n','j*T_n(j)','T_n(j-1)'),
    }
    for i,expected in schema.items():
        assert counter(term(i))==expected,(i,counter(term(i)))
    for i in (81,82,83,102):
        yield i,'schema',str(counter(term(i)) or multiplicity(term(i)))
    for i in (79,80,87,89,94,95,103,107,108,116,121,125):
        law=lists(term(i))
        assert law is not None,i
        yield i,'two-step list',law.display()
    def expr(i):
        return place36.old.parse(p.inputs[i][-1])
    for i,(method,_,_) in p.methods.items():
        if method=='commute':
            j=next(j for j in p.methods if j<i and p.laws[i]==p.laws[j])
            assert phase36.canonical(expr(i))==phase36.canonical(expr(j))
            yield i,'same as',j
    for i,j in [(47,41),(41,46),(52,50)]:
        a,b=map(lambda i: Restart.parse(expr(i)),(i,j))
        assert a.compare(b)==-1
        yield i,'restart below',j
    # Phase bounds use the envelope conditions of notes 48 and 62.
    anchors=place36.anchors()
    def old(key):
        if not key%10000 and key//10000 in anchors:
            return restart.Phase.plain(anchors[key//10000])
        return phase36.model(p.labels[key*100][3:-5])
    for i in (9,10,14,15,16,18,20,23,24,28,29,32,35,36,38,41,44,46,47,50,52,53,54):
        key,=p.methods[i][1]
        a=phase36.model(p.inputs[i][-1])
        for sign in (-1,1):
            neighbor=min((j for j in p.reference if (j-key)*sign>0),key=lambda j:abs(j-key))
            b=old(neighbor//100)
            if not b:
                continue
            proof=restart.phase_order(a,b)
            if proof:
                assert proof[0]==-sign,(i,neighbor,proof)
                yield i,'above' if sign<0 else 'below',neighbor


@dataclass(frozen=True)
class ListLaw:
    copies: int
    fixed: bool
    count: int
    seed: str
    skip: int
    end: str

    def display(self):
        """m counts steps after the optional erasure. H advances by two."""
        a=self.copies
        step=f'T({a}*x^{a})' if self.fixed else f'U(x,(x+{a})*x^{a}-2,x)'
        # A fixed list always contains M. A moving list contains C_x.
        u='n' if self.fixed else 'x'
        k=f'x^{a}'
        even,odd={
            'M': ('n^x',f'U({u},{k},n)'),
            'P': ('P^x',f'U({u},{k},P)'),
            'Z': ('0',f'U({u},{k}-2,{u})'),
            'I M': ('n',f'n^U({u},{k}-1,{u})'),
            'K M; M': ('n',f'n^U({u},{k}-1,n)'),
            'repeat': ('n^(x^n)',f'U({u},n*{k},n)'),
        }[self.end]
        return (f'm=n^{self.count}-{self.skip}, H(x)={step}, '
                f'x=H^floor(m/2)({self.seed}), even m: {even}, odd m: {odd}')


def lists(f):
    """Recognize any positive stack of identical left applications.

    Peel an arbitrary number of outer n-iterators, then interpret the
    accumulator through two updates, including the special seed I.
    """
    if not ar.lam(f) or not ar.app(f[0]):
        return
    root,last=f[0]
    options=[]
    if last==ar.M and ar.app(root):
        if root[0]==ar.M:
            options.append((root[1],'repeat'))
        if root[1] in (ar.KM,ar.I):
            options.append((root[0],'I M' if root[1]==ar.I else 'K M; M'))
    if last in (ar.M,ar.P,ar.Z):
        options.append((root,{ar.M:'M',ar.P:'P',ar.Z:'Z'}[last]))
    for loop,end in options:
        if not ar.app(loop):
            continue
        op,seed=loop
        count=0
        while ar.app(op) and op[0]==ar.M:
            count+=1
            op=op[1]
        if not count or not ar.lam(op):
            continue
        t=op[0]
        copies=0
        while ar.app(t) and t[0]==0:
            copies+=1
            t=t[1]
        if not copies or t not in (((0,1),),((0,2),)):
            continue
        fixed=t==((0,2),)
        if seed in (ar.KM,(ar.M,ar.KM)):
            s,skip='n',1
        elif seed==ar.M:
            s,skip='n',0
        elif fixed and seed in (ar.I,(ar.M,ar.I)):
            s,skip='1',0
        else:
            continue
        return ListLaw(copies,fixed,count,s,skip,end)


def full_layers(f):
    """Recognize a compositional word with only full-height letters.

    h is the previous map, B raises the input of this level to the
    accumulator, F is self-power. Return the level clock and the word
    in execution order. At level zero h denotes identity.
    """
    if not ar.lam(f) or not ar.app(f[0]) or f[0][1]!=0:
        return
    loop=f[0][0]
    if not ar.app(loop) or loop[1]!=ar.I or not ar.app(loop[0]):
        return
    count,op=loop[0]
    if not ar.lam(op) or not ar.lam(op[0]):
        return
    def word(g):
        if g==0:
            return ''
        if not ar.app(g):
            raise ValueError
        a,b=g
        if a==1:
            return word(b)+'h'
        if a==b:
            return word(a)+'F'
        if b==0:
            return word(a)+'B'
        raise ValueError
    try:
        return clock(count),word(op[0][0])
    except ValueError:
        return


def layer_compare(left,right):
    """Prove an order for two words at any common level >= 2.

    A prefix of the actual execution is forced for every such level.
    The tests below require exactly one new power per level update.
    """
    a,b=left,right
    if a==b:
        return 0
    if any(w.count('h')<2 or len(w)!=w.count('h')+1 or
           not set(w)<={'F','B','h'} for w in (a,b)):
        return
    if len(a)!=len(b):
        return (len(a)>len(b))-(len(a)<len(b))
    def prefix(w):
        # Leading F at every level forces repeated self-powers. If it
        # occurs first, at level 2 the whole word also consists of F's.
        x=t.N
        for op in w:
            x=t.power(t.N if op=='B' else x,x)
        return x
    x,y=prefix(a),prefix(b)
    for u,v,sign in [(x,y,1),(y,x,-1)]:
        if t.compare(u,t.power(v,t.const(3)))>0:
            return sign
