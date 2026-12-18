"""Two-step list rules with an arithmetic clock and a numerical consumer."""
from dataclasses import dataclass
import blc
import tier35
from symbolic import app,lam
from cuts37 import ref
from place37 import FR,REF


def numeral(t):
    if t==0:return 'n'
    if app(t):
        a,b=map(numeral,t)
        if a and b:return f'({b}^{a})'


@dataclass(frozen=True)
class Law:
    clock:str
    seed:str
    step:str
    even:str
    odd:str


def derive(f):
    """Solve a single alternating subterm below any numeral application tree."""
    if not lam(f):return
    def loop(t):
        if not app(t):return
        a,b=t
        seed=numeral(b)
        skip=b==(1,)
        if not seed and not skip:return
        clock=[]
        while app(a):
            k=numeral(a[0])
            if not k:return
            clock.append(k)
            a=a[1]
        if not clock or not lam(a):return
        body=a[0]
        l=0
        while app(body) and body[0]==0:
            l+=1
            body=body[1]
        if not l:return
        k=f'x^{l}' if l!=1 else 'x'
        if body==((0,1),):
            step,op=f'U(x,(x+{l})*{k}-2,x)',f'R(x)^[{k}]'
        elif body==((0,2),):
            step,op=f'T({l}*{k})',f'R(n)^[{k}]'
        elif l==1 and body==((0,(0,1)),):
            step,op='Z(x,2*x^3+3*x-2,x)','Z(x)^[x]'
        elif l==1 and body==((0,(0,2)),):
            step,op='Z(n,x+1,n)','Z(n)^[x]'
        else:return
        return Law('*'.join(clock)+('-1' if skip else ''),seed or 'n',step,'x',op)
    def walk(t):
        if law:=loop(t):return law
        if app(t):
            for side in (0,1):
                arg=numeral(t[1-side])
                if arg and (v:=walk(t[side])):
                    def put(z):
                        return f'({arg} {z})' if side else f'({z} {arg})'
                    return Law(v.clock,v.seed,v.step,put(v.even),put(v.odd))
    return walk(f[0])


def install(c):
    p=c.p
    laws={}
    for i,(b,_,case,_) in FR.items():
        if i not in p.keys and (law:=derive(tier35.simplify(blc.parse(b)))):
            laws[case]=law
    c.after(2133.0004,'C54',before=1775,rule='fixed list')
    for case,a,b in [('G362',447,442),('G448',450,446),('G630',449,445),
                     ('C98',444,441),('G450',448,443),('C180',448,443),('C146',442,445)]:
        c.set(case,a,b)
    c.rising.add(c.cases['C146'])

    def add(case,parity,j,before=None):
        i=c.cases[case]
        k=case+'_'+parity
        v=ref(j)
        slot=p.slots[v]
        pos=len(slot) if before is None else next(t for t,name in enumerate(slot) if p.ids[name]==before)
        assert k not in p.rank
        slot.insert(pos,k)
        p.rank[k]=(v,k)
        p.ids[k]=i
        return k

    def pair(case,a,b):
        i=c.cases[case]
        assert i not in p.keys
        p.keys[i]=(a,b)
        c.rising.add(i)
        c.manual[i]='list orbit' if case in laws else 'two-step reduction'

    pair('G593',REF[ref(1609)],add('G593','odd',1608))
    for case in ('C142','G481'):
        pair(case,add(case,'even',2045),add(case,'odd',2045))
    pair('G317',add('G317','even',2048),add('G317','odd',2057))
    common=add('G386','even',2049)
    pair('G386',common,add('G386','odd',2056))
    pair('G472',common,add('G472','odd',2056))
    for case in ('C143','G483','C144'):
        pair(case,add(case,'even',2049),add(case,'odd',2049))
    pair('G489',add('G489','even',2051.00005),add('G489','odd',2051.00005))
    for case in ('G361','C96'):
        pair(case,add(case,'even',2049.000002 if case=='G361' else 2049.000004),
             add(case,'odd',2057))
    for case in ('G629','C176'):
        pair(case,add(case,'even',2049.000002 if case=='G629' else 2049.000004),
             add(case,'odd',2057,before=c.cases['G361' if case=='G629' else 'C96']))
    for case in ('G330','G447','C130','G416'):
        pair(case,add(case,'even',2052),add(case,'odd',2059))
    for case in ('G637','G368'):
        pair(case,add(case,'even',2183.000002,before=c.cases['G637'] if case=='G368' else None),
             add(case,'odd',2183.000003))
    pair('G455',add('G455','even',2183.000004,434),add('G455','odd',2183.000004,434))
    for case in ('G377','G592','C168'):
        pair(case,add(case,'even',2193),add(case,'odd',2195))
    pair('G597',add('G597','even',2201.0004),add('G597','odd',2201.0004))
    return laws
