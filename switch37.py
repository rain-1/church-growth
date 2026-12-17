import runs37
import phase36
import finish34
import towers as t
from place37 import S,REF,ERR,index


def expr(k):
    return index(k) if type(k)==int else k


def insert(p,orbits):
    order=[]
    known={}
    for a in REF:
        if 452*S<=a<=2040*S:
            order.append(a)
            order.extend(p.slots[a])
    def model(k):
        if k not in known:
            try: known[k]=runs37.model(expr(k),orbits.get(k))
            except ERR: known[k]=None
        return known[k]

    # Remove aliases before testing order.
    for key in (lambda e:phase36.canonical(e),lambda e:phase36.concat(e)):
        seen={}
        for k in [*order,*p.todo()]:
            try:
                z=key(finish34.parse(expr(k)))
            except ERR:continue
            if z is None:continue
            if type(k)==int or k in p.rank:
                if z in seen:
                    assert seen[z]==k,(seen[z],k,z)
                seen[z]=k
            elif z in seen:
                j=seen[z]
                p.rank[k]=j if type(j)==int else p.rank[j]
                p.edges.append((k,'=',j,'fuse'))

    def prove(a,b):
        if a in orbits and b in orbits:
            from place36 import relation
            v=relation(orbits[a],orbits[b])
            if v[0] is not None:return v
        if model(a) and model(b):
            try:return runs37.compare(model(a),model(b))
            except ERR:pass
        return None,None

    for k in p.todo():
        if 'iter' not in k or not model(k):
            continue
        l,h=-1,len(order)
        while l+1<h:
            mid=(l+h)//2
            for pos in sorted(range(max(l+1,mid-8),min(h,mid+9)),key=lambda x:abs(mid-x)):
                sign,why=prove(k,order[pos])
                if sign is None:continue
                if sign==0:
                    j=order[pos]
                    p.rank[k]=j if type(j)==int else p.rank[j]
                    p.edges.append((k,'=',j,why))
                    break
                if sign==1:
                    l=pos
                else:h=pos
                break
            else:break
            if k in p.rank:break
        if k in p.rank:continue
        if l<0 or h==len(order) or h!=l+1:
            p.gaps[k]=('switch',*(x if type(x)==int else p.ids[x] for x in order[l:h+1][:6]))
            continue
        low,high=order[l],order[h]
        for a,b in [(low,k),(k,high)]:
            sign,why=prove(a,b)
            assert sign==-1,(a,b,sign)
            p.edges.append((a,'<',b,why))
        anchor=low if type(low)==int else p.rank[low][0]
        slot=p.slots[anchor]
        slot.insert(0 if low==anchor else slot.index(low)+1,k)
        p.rank[k]=(anchor,k)
        order.insert(h,k)
