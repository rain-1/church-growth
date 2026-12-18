"""Count compositions of a fixed operator. See note 77."""
import blc
import tier35
from symbolic import app,D
from place37 import FR


A=(( (0,1),0),)
X=(( (0,(0,1)),0),)
TRIPLE=(((0,0),0),)
RIGHT=((0,(0,0)),)


def compile_power(f):
    """N = numeral, A/X = a power, U = a repeated update on powers."""
    def run(t):
        if t==0:return 'N','n'
        if t in (A,X):return ('A' if t==A else 'X'),'1'
        if t in (D,TRIPLE,RIGHT):return 'U',( {D:'L',TRIPLE:'B',RIGHT:'C'}[t],'1')
        if not app(t):raise ValueError
        a,j=run(t[0])
        b,k=run(t[1])
        if a=='N':
            if b=='N':return 'N',f'({k}^{j})'
            if b=='U':
                op,count=k
                return 'U',(op,mul(j,count))
            return b,mul(j,k)
        if b in ('A','X'):
            if a==b:return b,f'J{a}^[{j}]({k})'
            if a=='U':
                op,count=j
                return b,f'{op}{b}^[{count}]({k})'
        if a in ('A','X') and b=='N':
            return 'N',f'{a}^[{j}]({k})'
        raise ValueError

    def mul(j,k):
        return j if k=='1' else f'({j}*{k})'
    if type(f)!=tuple or len(f)!=1:return
    try:
        a,k=run(f[0])
        if a=='N':return k
    except ValueError:pass


def install(c):
    formulas={}
    for i,(b,_,case,_) in FR.items():
        if i not in c.p.keys:
            if v:=compile_power(tier35.simplify(blc.parse(b))):
                formulas[case]=v
    c.set('C68',2162.00095)
    for j,cs,before in [
        (2068,['G285'],897),
        (2167.00005,['G605','G323'],None),
        (2181,[('G256','G604'),'G322'],1717),
        (2182,['G407','G408','G406'],None),
        (2183,['G320','G391','G396'],None),
        (2191.0007,['G392'],2056),
        (2201.0003,['G393'],2097),
        (2202,['G321',('G404','G403'),'G397','G405','C105','C114'],None),
        (2203,['C91','C108','C116','C109','C117','C118','C119'],None)]:
        c.after(j,*cs,before=before,rule='count composition')
    return formulas
