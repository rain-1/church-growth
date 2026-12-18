"""Keep the multiplicity in the pair-map rule of proof37. See note 79."""
from symbolic import app,lam
from arithmetic import KM
from place37 import FR
import blc
import tier35


def compile_pair(f):
    if not lam(f) or not app(f[0]) or f[0][1]!=0:return
    node=f[0][0]
    if not app(node) or node[1]!=KM or not app(node[0]) or node[0][0]!=0:return
    op=node[0][1]
    if not lam(op) or not lam(op[0]):return
    body=op[0][0]

    def many(name,r,w):
        if r=='1':return w
        return f'{name}^[{r}-1]({w})'

    def reduce(arg):
        def visit(t):
            if t==0:return arg
            if t==1:return 'X','1'
            if not app(t):raise ValueError
            a,j=visit(t[0])
            b,k=visit(t[1])
            if a=='N':
                if b=='N':return 'N',f'({k}^{j})'
                return b,j if k=='1' else f'({k}*{j})'
            if b=='N':
                return 'N',f'{a}^[{j}]({k})'
            if a=='X' and b=='X':
                return 'N',many('X',j,f'q({k})')
            if a=='Y' and b=='X' and arg[0]=='Y':
                return 'N',many('Y',j,'m' if k=='1' else reduce(('X',k)))
            raise ValueError
        a,v=visit(body)
        if a!='N':raise ValueError
        return v
    try:return reduce(('N','x')),reduce(('X','1')),reduce(('Y','s'))
    except ValueError:return


def certificates(c):
    for case in ('C132','C133','C134','C136'):
        b=FR[c.cases[case]][0]
        v=compile_pair(tier35.simplify(blc.parse(b)))
        assert v,case
        yield case,*v
