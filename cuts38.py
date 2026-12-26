"""Human comparison ledger for items outside the symbolic models (notes 225–227)."""
from hashlib import sha256


def apply(c,fr,path,scale):
    assert sha256(path.read_bytes()).hexdigest()=='d740ce58a5b1a48475ef80bc196341a99688fddd843b2048724626a0b181bdbe'

    def after(lo,hi,groups,proof,*,last=False):
        pos=c.order.index(hi)
        if last:
            lo=c.order[pos-1]
        assert c.order[pos-1]==lo,(lo,c.order[pos-1],hi)
        for group in groups:
            ks=[]
            for i in group:
                if proof=='note 225':
                    assert fr[i][1]=='missing' and i not in c.keys
                    k=fr[i][2]+'_38(n)'
                    c.keys[i]=(k,)
                else:
                    k,=c.keys[i]
                if k not in ks:ks.append(k)
            j=ks[0]
            c.order.insert(pos,j)
            c.edges.append((lo,'<',j,proof))
            for k in ks:
                assert k not in c.rank,(k,c.rank[k])
                c.rank[k]=j
                if k!=j:c.edges.append((k,'=',j,proof))
            pos+=1
            lo=j
        c.edges.append((lo,'<',hi,proof))

    S=scale
    for a,b,groups in [
            (2221*S,2221*S+1,[(5131,),(5508,)]),
            (2221*S+2,2222*S,[(5699,)]),
            (2222*S,2222*S+1,[(5813,5823),(5822,5830)]),
            (2222*S+2,2222*S+110000,[(5751,),(5824,)]),
            (2222*S+110012,2223*S,[(5815,5829)]),
            (2226*S+3,2226*S+4,[(5224,)])]:
        after(a,b,groups,'note 225')

    M=10**6
    for a,b,groups in [
            (35*S+M,35*S+M+1,[(5797,5798)]),
            (40*S+M,41*S,[(4948,4949)]),
            (47*S,48*S,[(8,)]),
            (55*S+2*M,55*S+2*M+1,[(233,234)]),
            (75*S,75*S+M,[(1413,)]),
            (76*S+M,76*S+M+1,[(68,70)]),
            (78*S,79*S,[(1175,1177,1188,1193,1206,1207)]),
            (79*S,80*S,[(1415,1417,1418)]),
            (84*S,84*S+1,[(1416,1423)]),
            (84*S+M,85*S,[(3697,3698),(236,237)]),
            (87*S,87*S+1,[(368,)]),
            (103*S+3*M,103*S+4*M,[(1184,1222)]),
            (110*S+2*M,111*S,[(75,)]),
            (136*S,136*S+1,[(2997,),(5802,)]),
            (138*S+4,139*S,[(519,),(1115,1116,1118)]),
            (147*S+M,148*S,[(893,)]),
            (182*S,182*S+1,[(3859,),(3275,),(4295,),(3432,)]),
            (218*S,218*S+1,[(3516,)]),
            (219*S,219*S+1,[(3464,)]),
            (440*S,440*S+10000,[(4899,)])]:
        after(a,b,groups,'note 227')
    after(None,82*S,[(69,71,937,938)],'note 227',last=True)
    lo=90*S+M
    after(lo,c.order[c.order.index(lo)+1],[(1420,1422,3705),(1181,1219)],'note 227')
    k,=c.keys[2488]
    assert k not in c.rank
    c.rank[k]=78*S
    c.edges.append((k,'=',78*S,'note 227'))
