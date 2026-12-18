"""Moving probes and arithmetical consumers of higher-order maps (note 73)."""
import blc
import diagonals as d
import lift36
import models35
import tier35
from arithmetic import I
from symbolic import app,lam
from place37 import FR


def compile_map(f):
    """Find a constructor. Compile it at h and interpret every other node."""
    if not lam(f):return
    for op in models35.walk(f[0]):
        if not (lam(op) and lam(op[0])):continue

        def run(t,body):
            if not body:
                if t==op:return d.Lift()
                if t==I:return '1'
                if t==0:return 'n'
            elif type(t)==int:
                return ('x',d.Map('i','u'),'n')[t]
            if not app(t):raise ValueError
            a,b=run(t[0],body),run(t[1],body)
            if not body and isinstance(a,d.Lift) and b=='1':
                # Identity is the map of degree one, not a Church numeral.
                return d.Map(a.copies,'1')
            if a=='1' or b=='1':raise ValueError
            return d.apply(a,b)
        try:
            step,end=run(op[0][0],True),run(f[0],False)
        except (ValueError,IndexError):continue
        if isinstance(step,str) and isinstance(end,str):
            return step,end


def terms(c):
    for i,(b,_,case,_) in FR.items():
        if i not in c.p.keys:
            yield i,case,tier35.simplify(blc.parse(b))



def install(c):
    p=c.p
    maps={}
    pending={}
    for i,case,f in list(terms(c)):
        result=compile_map(f)
        v=lift36.extract(f,sandwich=True)
        if result:maps[case]=(*result,v or '')
        if v in p.rank:
            p.keys[i]=(v,)
            c.manual[i]='transport identity'
        elif v:
            pending[case]=v
    assert set(pending)=={'G'+str(i) for i in (314,326,347,348,365,374)}
    for j,cases,before in [
        (1355,[326],974),(1380,[347],758),(1472,[348],759),(1562,[365,314],1877),
        (1804,[374],None),(502,[429],None),(621,[612],2210),(1355,[344],1381),
        (891.000001,[442],2569),
        (1054,[625],1229),(1481,[357],1890),(1736,[590],2247),
        (479.0002,[510],None),(138,[511],None),(853,[549],128),(702,[551],None),
        (1607.000015,[516,561,539],3278)]:
        c.after(j,*('G'+str(i) for i in cases),before=before,rule='fold')
    for case,j in [('G237',2075),('G238',491),('G239',68),
                   ('G328',1330),('G414',454),('G461',1616),('G609',469)]:
        c.set(case,j)
    for j,cases,before in [
        (2203.000011,['C153','C165',526,554],None),
        (2203.000012,[530],None),
        (2205,[513],None),(2206,[544],None),
        (2209,[384,613],None),(2211,[430,413,627,444],None),
        (2212,[653,'C154',529],None),(2213,[619,437],None),
        (2214,[654],None),(2216,[623,440,470,626,443,657],None),
        (2219,[345,327,359],None),(2220,[352,650],None),(2221,[355,358],None),
        (2222,[315,649],None),(2222.000011,[634,453,661,655,366,651],None),
        (2224,[460],None),(2225,[588],None),(2226,[375],c.cases['G652'])]:
        c.after(j,*(a if isinstance(a,str) else 'G'+str(a) for a in cases),
                before=before,rule='diagonal window')
    return maps
