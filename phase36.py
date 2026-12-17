"""Compare multi-stage loops against a chain containing ordinary orbits."""
from bisect import insort
import feedback36
import finish34
import races
import restart
import towers as t


def check_step(g):
    assert t.height(g)>0
    c=t.cost(g)
    assert t.compare(t.mul(c,c),t.D)<0


def block(e):
    _,outer,seed,x,body=e
    _,k,z,y,g=h=races.inner(e)
    assert (x,y,seed)==('x0','x1','n')
    assert outer in ('n',('*','n','n'),('^','n','n'))
    assert k in ('n',('-','n',1),('*','n','n'),('^','n','n'))
    assert z in ('n',x,('^','n',x),('^',x,x),('^',x,'n'),('^','n','n'))
    finish=t.rewrite(body,h,'out')
    assert finish in ('out',('^','out','n'),('^','out',x),('^','n','out'),('^',x,'out'))
    # Bound frozen bases and product factors by the moving variable.
    g=t.rewrite(g,y,'x')
    lo,hi=t.rewrite(g,x,'n'),t.rewrite(g,x,'x')
    check_step(lo)
    check_step(hi)
    assert t.height(lo)==t.height(hi)
    entry=t.rewrite(t.rewrite(g,'x',z),x,'x')
    assert t.height(entry)>=0
    t.cost(entry)
    return restart.block(e)


def stages(e):
    # A sequence of count-controlled loops and intermediate decorations.
    if not list(t.loops(e)):
        return
    if e[0]=='iter':
        _,k,z,x,g=e
        check_step(t.rewrite(g,x,'x'))
        if list(t.loops(z)):
            assert k in ('n',('-','n',1),('-',('^','n','n'),1))
            stages(z)
        else:
            t.check(t.orbit(e))
    else:
        h,=set(t.loops(e))
        assert e in [('^',h,'n'),('^','n',h)]
        stages(h)
    return restart.phased(e)


def model(k):
    try:
        e=finish34.parse(k)
        if 'x1' in k:
            a=block(e)
        else:
            a=stages(e)
        t.check(a.start)
        a.prefix(6)
        return a
    except (ValueError,AssertionError,AttributeError,SyntaxError,TypeError,KeyError,IndexError):
        return


def insert(p,anchors,scale):
    def phase(j):
        if not j%scale and j//scale in anchors:
            return restart.Phase.plain(anchors[j//scale])
        return model(p.labels[j][3:-5])
    order=sorted(j for j in p.labels if 452*scale<=j<=2040*scale)
    known={}
    for k in dict.fromkeys(x for xs in p.keys.values() for x in xs):
        if k in p.rank or 'iter' not in k:
            continue
        a=model(k)
        if not a:
            continue
        # A failed comparison cannot be used as a boundary.
        l,h=-1,len(order)
        while h-l>1:
            mid=(l+h)//2
            for pos in (mid,mid+1,mid-1,mid+2,mid-2):
                if not l<pos<h:
                    continue
                j=order[pos]
                if j not in known:
                    known[j]=phase(j)
                b=known[j]
                if b is None or not (proof:=restart.phase_order(a,b,6)):
                    continue
                if proof[0]<0:
                    h=pos
                else:
                    l=pos
                break
            else:
                break
        if h-l>1 or l<0 or h>=len(order):
            continue
        low,high=order[l],order[h]
        if low//scale==453 or high-low<2:
            continue
        j=(low+high)//2
        assert j not in p.labels and j%scale
        p.rank[k]=j
        p.labels[j]='5*('+k+') + 6'
        p.method[k]='phase'
        for u,v in ((low,j),(j,high)):
            known[j]=a
            sign,why=restart.phase_order(known[u],known[v],6)
            assert sign==-1
            p.edges.append(('#'+str(u),'<','#'+str(v),str(why)))
        insort(order,j)


def canonical(e):
    # If the seed already includes an update, put it back on the clock.
    if type(e)!=tuple:
        return e
    if e[0] in ('+','*'):
        def parts(z):
            if type(z)==tuple and z[0]==e[0]:
                return parts(z[1])+parts(z[2])
            return [canonical(z)]
        v,*more=sorted(parts(e),key=str)
        for u in more:
            v=(e[0],v,u)
        return v
    if e[0]!='iter':
        return feedback36.normalize((e[0],canonical(e[1]),canonical(e[2])))
    _,k,z,x,g=e
    k,z,g=map(canonical,(k,z,g))
    if type(k)==tuple and k[0]=='-' and k[2]==1:
        for u in ['n','x0'] if x=='x1' else ['n']:
            if z==feedback36.normalize(t.rewrite(g,x,u)):
                k,z=k[1],u
                break
    return 'iter',k,z,x,g


def aliases(p):
    index={}
    todo=dict.fromkeys(k for ks in p.keys.values() for k in ks if k not in p.rank)
    for j,v in p.labels.items():
        if v.startswith('5*(') and v.endswith(') + 6'):
            try:
                key=canonical(finish34.parse(v[3:-5]))
            except (AttributeError,AssertionError,KeyError,SyntaxError,TypeError):
                continue
            index.setdefault(key,j)
    for k in todo:
        key=canonical(finish34.parse(k))
        if k not in p.rank and key in index:
            j=index[key]
            p.rank[k]=j
            p.method[k]='normalized alias'
            p.edges.append((k,'=','#'+str(j),'normalized step'))


def concat(e):
    """Return a common clock, seed and update for uninterrupted orbits."""
    if type(e)!=tuple:
        return
    op,*args=e
    if op=='iter':
        k,z,x,g=args
        if list(t.loops(k)):
            return
        count=t.compound(k,t.N)
        if list(t.loops(g)):
            block=concat(g)
            if not block:
                return
            inner,s,step=block
            if x in str(step):
                return
            if s==t.rewrite(step,'x',x):
                inner=t.plus(inner,t.ONE)
            elif s!=x:
                return
            count=t.mul(count,inner)
        else:
            step=canonical(t.rewrite(g,x,'x'))
        if list(t.loops(z)):
            earlier=concat(z)
            if not earlier or earlier[2]!=step:
                return
            count=t.plus(count,earlier[0])
            z=earlier[1]
        return count,z,step
    h,=set(t.loops(e))
    earlier=concat(h)
    if earlier and canonical(t.rewrite(e,h,'x'))==earlier[2]:
        return t.plus(earlier[0],t.ONE),*earlier[1:]


def concatenate(p,anchors,scale):
    def signature(k):
        try:
            a=concat(finish34.parse(k))
            if a and a[1]=='n':
                return a
        except (IndexError,ValueError,TypeError,KeyError,AssertionError,AttributeError,SyntaxError):
            pass
    index={}
    for j,v in anchors.items():
        if v.finish=='x' and v.seed=='n':
            key=t.plus(v.clock,t.const(v.offset)),'n',canonical(v.step)
            assert index.setdefault(key,j*scale)==j*scale
    for j,v in p.labels.items():
        if v.startswith('5*(') and 'iter(' in v:
            if a:=signature(v[3:-5]):
                assert index.setdefault(a,j)==j,(a,j,index[a])
    for ks in p.keys.values():
        for k in ks:
            if k not in p.rank and (a:=signature(k)) and a in index:
                p.rank[k]=index[a]
                p.method[k]='concatenate'
                p.edges.append((k,'=','#'+str(index[a]),'concatenate'))
