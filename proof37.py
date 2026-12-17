"""Inference rules for the 37-bit strict census. See notes 63–65."""
from arithmetic import I, K, KM, M, P, D, R, it, diagonal
from symbolic import app, lam
import power35


def homogeneous(t, leaf=0):
    if t==leaf:
        return 1
    if app(t):
        a,b=(homogeneous(x,leaf) for x in t)
        if a and b:
            return a+b
    return 0


def diagonal_failure(f):
    """Build X_{i+1} b = Q(b) X_i. Nonlinear Q forces a strict loop."""
    if not lam(f) or not app(f[0]):
        return
    x,end=f[0]
    if not (homogeneous(end) and app(x) and homogeneous(x[1])):
        return
    top=x[0]
    if not (app(top) and homogeneous(top[1]) and app(top[0])):
        return
    count,op=top[0]
    if not (homogeneous(count) and lam(op) and lam(op[0])):
        return
    b=op[0][0]
    if app(b) and b[1]==1 and homogeneous(b[0])>=2:
        return 3


def squared_failure(f):
    """Iterate X_{i+1} b = b (b X_i). An odd count leaves a map."""
    if not lam(f) or not app(f[0]) or f[0][1]!=M:
        return
    g=f[0][0]
    if app(g) and g[0]==M:
        g=(g[1],M)
    if app(g) and g[1]==M and app(g[0]) and g[0][1]==M and app(g[0][0]):
        count,op=g[0][0]
        if op==diagonal((0,(0,1))) and homogeneous(count):
            return 3


def residue(g):
    """The 'large' numerals of power35 denote entire congruence classes."""
    for cap,mod in ((5,2),(8,6),(12,12)):
        for n in range(2,cap+mod):
            a=power35.abstract(g,n,cap,mod)
            if not a or a[0]!='N':
                break
        else:
            return f'{cap} {mod}'


def compose_word(f):
    """An element is either a numeral or a nonempty composition word.

    Products are powers or fold the left word over the right. The four
    cross applications all stay in these two classes.
    """
    def value(t):
        if t==M:
            return 'N'
        if t in (diagonal((1,(2,0))),diagonal((2,(1,0)))):
            return 'W'
        if not app(t):
            return
        x,y=t
        if x==(M,D):
            return value(y)
        if x==(M,((0,1),)):
            return 'N' if value(y) else None
        if value(x):
            return value(y)
    return lam(f) and value(f[0])=='N'


def pair_map(f):
    """Prove Y N and Y (Y^k) numerical by simultaneous induction.

    X is the old map and Y the new one. XX includes arbitrary nonempty
    powers of X acting on one another. Refuse any unproved application.
    """
    if not lam(f):
        return
    e=f[0]
    finish='N'
    if not app(e) or not homogeneous(e[1]):
        return
    e=e[0]
    if app(e) and e[1] in (KM,I) and app(e[0]) and app(e[0][0]) and not homogeneous(e[0][0]):
        finish='K' if e[1]==KM else 'I'
        e=e[0]
    if not (app(e) and e[1] in (M,P,KM) and app(e[0])):
        return
    count,op=e[0]
    while app(op) and op[0]==M:
        op=op[1]
    if not (homogeneous(count) and lam(op) and lam(op[0])):
        return
    body=op[0][0]
    # X^s, Y^s are generic positive powers. A single fresh Y is expanded
    # by reduce(), with its input assigned the indicated abstract value.
    def reduce(argument,known):
        def visit(t):
            if type(t)==int:
                if t not in (0,1,2):
                    raise ValueError
                return (argument,'X','N')[t]
            if not app(t):
                raise ValueError
            a,b=map(visit,t)
            if a=='N' and b in ('N','X','Y'):
                return b
            if a=='K':
                return 'N'
            if a=='I':
                return b
            if (a,b) in known:
                return 'N'
            raise ValueError
        try:
            return visit(body)
        except ValueError:
            return None

    known={('X','X'),('X','N')}
    for arg in ('N','X','Y'):
        if reduce(arg,known)=='N':
            known.add(('Y',arg))
    if not {('Y','N'),('Y','Y')}<=known:
        return
    # A final application to a numeral also consumes a power of X or Y.
    if finish=='N' or reduce(finish,known) in ('N','X','Y'):
        return True


def buried_loop(f):
    """A four-step constructor at n=4, under two successive constant probes."""
    step=diagonal((((1,(0,1)),(1,)),0))
    if not lam(f):
        return
    x=f[0]
    # Additional operands cannot make a weak-head diverger converge.
    while app(x):
        if x==(((it(step,M),((2,),)),KM),M):
            return 4
        x=x[0]


def infer(g):
    for name,test in [('forced-diagonal',diagonal_failure),
                      ('odd-square',squared_failure),('buried-loop',buried_loop)]:
        if n:=test(g):
            return 'no',name,n,''
    for name,test in [('word',compose_word),('pair-map',pair_map),('residue',residue)]:
        if detail:=test(g):
            return 'yes',name,2,'' if detail is True else detail
