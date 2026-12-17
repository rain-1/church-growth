"""Use exact index annotations on a finite application calculus."""
import blc
import power35
import tier35


def laws(b):
    f=tier35.simplify(blc.parse(b))
    for cap,mod in ((5,2),(8,6)):
        out=[None]*mod
        for n in range(cap,cap+mod):
            v=power35.abstract(f,n,cap,mod,trace=True)
            if not v or v[0]!='N' or v[1][1] is None:
                break
            out[n%mod]=v[1][1]
        else:
            return cap,tuple(out)


def install(c):
    from place37 import FR
    keys={'0':1,'n':9,'(n^n)':38,'(n^(n^n))':68}
    for i,(b,d,j,k) in FR.items():
        if i in c.p.keys:continue
        result=laws(b)
        if result:
            cap,v=result
            c.set(i,*(keys[a] for a in v))
            c.manual[i]=f'tag from {cap}'
