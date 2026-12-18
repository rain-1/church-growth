"""A shared finite evaluator. Each node is a set of possible values."""
from functools import cache
from symbolic import app,free,I,K
from arithmetic import Z
from scale import Unknown


def classify(f,n,cap=12,mod=12):
    assert cap>=4 and mod in (2,6,12)
    nodes=[]
    ids={}

    def make(*key):
        if key not in ids:
            ids[key]=len(nodes)
            nodes.append(key)
        return ids[key]

    def pack(k):
        return k if k<cap else cap+(k-cap)%mod

    def compose(g,k):
        a,*v=nodes[g]
        if a in ('I','K','tower'):return g
        if a=='N':return make('N',pack(pow(v[0],k)))
        if a=='pow':return compose(v[0],pack(v[1]*k))
        return make('pow',g,k)

    identity=make('I')
    def run(t,env):
        if type(t)==int:return env[t]
        if app(t):
            g=run(t[0],env)
            if nodes[g][0] in ('K','tower') or nodes[g]==('N',0):
                return act(g,None)
            return act(g,run(t[1],env))
        if t==I:return identity
        if t==K:return make('push')
        if t==(((1,(1,(1,0))),),):return make('N',3)
        if t==Z:return make('N',0)
        if t==(((1,(1,0)),),):return make('N',2)
        if t==(((1,0),),):return make('N',1)
        if not free(t[0]):return make('K',run(t[0],(None,)+env))
        return make('lam',t[0],tuple(x if x is not None and free(t,i) else None
                                     for i,x in enumerate(env)))

    budget=6000
    @cache
    def act(g,x):
        nonlocal budget
        budget-=1
        if budget<0:raise Unknown
        a,*v=nodes[g]
        if a=='I':return x
        if a=='push':return make('K',x)
        if a=='tower':
            if v[0]<2:raise Unknown
            return make('tower',v[0]-1)
        if a=='K':return v[0]
        if a=='var':
            if v[0]=='f' and nodes[x]==('var','word'):return x
            return make('var','bad')
        if a=='N':
            if not v[0]:return identity
            if v[0]==1:
                if nodes[x][0]=='var':raise Unknown
                return x
            return compose(x,v[0])
        if a=='lam':return run(v[0],(x,)+v[1])
        base,k=v
        if nodes[base][0]=='push' and k>=cap:return make('tower',cap)
        seen={}
        for i in range(cap+mod+1):
            if i==k and k<cap:return x
            if x in seen:
                j=seen[x]
                period=i-j
                if k<cap or (j<=cap and mod%period==0):
                    return list(seen)[j+(k-j)%period]
                raise Unknown
            seen[x]=i
            x=act(base,x)
        raise Unknown

    try:
        g=act(run(f,()),make('N',pack(n)))
        if nodes[g][0]=='N':return '+'
        v=make('var','f')
        h=act(g,v)
        if nodes[h][0]=='var':return '-'
        return '+' if act(h,make('var','word'))==make('var','word') else '-'
    except (Unknown,RecursionError):
        pass
    finally:
        act.cache_clear()
    return '?'
