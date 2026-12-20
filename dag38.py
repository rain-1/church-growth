"""A shared finite evaluator. Each node is a set of possible values."""
from functools import cache
from symbolic import app,free,I
from arithmetic import Z,R
from scale import Unknown


def classify(f,n,cap=12,mod=12,budget=50000,observe=False,*,read_index=False):
    """Modes 1 and 2 fold numerals in loops and at iterator creation respectively.

    Mode 3 also replaces the prefix of large iterations with an unknown term.
    Modes 4 and 5 try cycles and suffixes together. See note 101.
    With read_index=True return an index below the cap or "?" (modes 0-2).
    The default retains the original no-probe behavior. See reports 95 and 98.
    """
    if read_index and observe not in (0,1,2):
        raise ValueError('Index reading requires mode 0, 1 or 2')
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

    def power(base, k):
        # Every power here has a positive exponent. Once at the cap,
        # only its residue matters. Never allocate a giant integer.
        if base < 2 or k < cap.bit_length() and base**k < cap:
            return base**k
        return cap + (pow(base, k, mod) - cap) % mod

    def compose(g,k):
        a,*v=nodes[g]
        if a in ('I','K'):return g
        if a=='N':return make('N',power(v[0], k))
        if a=='pow':return compose(v[0],pack(v[1]*k))
        return make('pow',g,k)

    def reverse(x,k):
        if not k:return x
        if nodes[x][0]=="rev":
            _,x,j=nodes[x]
            k+=j
        return make("rev",x,k)

    busy = False

    @cache
    def collapse(g):
        # Only outside a probe. No captured value can contain a test letter.
        nonlocal busy
        busy = True
        try:
            f0 = make("letter")
            h = act(g, f0)
            if h == f0:
                return identity
            if nodes[h][0] not in ("lam", "pow", "N", "K", "I","rev","R"):
                return g
            w = act(h, make("chain",0))
            if nodes[w][0] == "chain":
                return make("N",nodes[w][1])
        except (Unknown, RecursionError):
            pass
        finally:
            busy=False
        return g

    identity=make('I')
    def run(t,env):
        if type(t)==int:return env[t]
        if app(t):return act(run(t[0],env),run(t[1],env))
        if observe >= 6 and t==R:return make("R")
        if t==I:return identity
        if t==Z:return make('N',0)
        if t==(((1,(1,0)),),):return make('N',2)
        if t==(((1,0),),):return make('N',1)
        if observe >= 2:
            b = t[0]
            if app(b) and b[1] == 0 and not free(b[0]):
                h = run(b[0], (None,) + env)
                if nodes[h][0] in ("I","K","N","pow","lam","rev","R"):
                    return h
        if not free(t[0]):return make('K',run(t[0],(None,)+env))
        return make('lam',t[0],tuple(x if x is not None and free(t,i) else None
                                     for i,x in enumerate(env)))

    checking=set()

    @cache
    def demands(g):
        if nodes[g][0] in ("bottom","hungry"):return True
        if nodes[g][0] not in ("lam","pow","rev") or g in checking:return False
        checking.add(g)
        try:
            return act(g,make("hungry"))==make("bottom")
        except (Unknown, RecursionError):
            return False
        finally:
            checking.remove(g)

    @cache
    def act(g,x):
        nonlocal budget
        budget-=1
        if budget<0:raise Unknown
        a,*v=nodes[g]
        if observe >= 8:
            if a=="bottom":return g
            if a=="hungry":return make("bottom" if demands(x) else "opaque")
            if nodes[x][0] in ("bottom","lam","rev","pow") and demands(g) and demands(x):
                return make("bottom")
        if a == "opaque":return g
        if a=='I':return x
        if a=='K':return v[0]
        if a=="letter" and nodes[x][0]=="chain":return make("chain",pack(nodes[x][1]+1))
        if a in ("letter","chain"):raise Unknown
        if a=='var':
            if observe >= 3 and v[0]=="f" and nodes[x][0]=="opaque":return x
            if v[0]=='f' and nodes[x]==('var','word'):return x
            return make('var','bad')
        if a=='N':
            if not v[0]:return identity
            if v[0]==1:
                if nodes[x][0] in ("var","letter","chain") or observe>=8 and nodes[x][0] in ("opaque","hungry","bottom"):raise Unknown
                return x
            if observe >= 2 and not busy and nodes[x][0] == "lam":
                x = collapse(x)
            return compose(x,v[0])
        if a=='lam':return run(v[0],(x,)+v[1])
        if a=="R":return reverse(x,1)
        if a=="rev":
            seed,j=v
            if nodes[x][0]=="rev":
                _,other,l=nodes[x]
                m=min(j,l)
                return act(reverse(seed,j-m),reverse(other,l-m))
            return act(x,reverse(seed,j-1))
        base,k=v
        if observe >= 6 and nodes[base][0]=="R":
            if k>=cap:return reverse(make("opaque"),cap)
            return reverse(x,k)
        if observe >= 3 and k >= cap:
            if observe >= 4 and (observe in (4,6,8) or nodes[base][0] != "lam"):
                try:
                    return iterate(base,k,x)
                except (Unknown, RecursionError):
                    pass
            # k is at least cap. Even a divergent prefix can be discarded.
            if cap > 100000:raise Unknown
            x = make("opaque")
            for _ in range(cap):
                x = act(base, x)
            return x
        return iterate(base,k,x)

    def iterate(base,k,x):
        seen={}
        for i in range(cap+mod+1):
            if observe and not busy and nodes[x][0]=="lam":x=collapse(x)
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
        if read_index:
            value = nodes[collapse(g)] if nodes[g][0] != "N" else nodes[g]
            return value[1] if value[0] == "N" and value[1] < cap else "?"
        if observe>=8:
            return "div" if nodes[g][0]=="bottom" else "?"
        if nodes[g][0]=='N':return '+' 
        busy=True
        v=make("var","f")
        h=act(g,v)
        if observe >= 3:
            if nodes[h][0]=="opaque":return "?"
            if nodes[h][0]=="var":return "-"
            z=act(h,make("var","word"))
            if nodes[z][0]=="opaque":return "?"
            return "+" if z==make("var","word") else "-"
        if nodes[h][0]=='var':return '-'
        return '+' if act(h,make('var','word'))==make('var','word') else '-'
    except (Unknown,RecursionError):
        pass
    finally:
        demands.cache_clear()
        act.cache_clear()
        collapse.cache_clear()
    return '?'


def decide(f):
    for cap,mod in ((5,2),(8,6),(12,12),(24,12),(40,12)):
        for n in range(2,cap+mod):
            y=classify(f,n,cap,mod)
            if y=='-':return 'no','dag',n,''
            if y!='+':break
        else:
            return 'yes','dag',2,f'{cap} {mod}'
    for n in range(3,16):
        if classify(f,n,40)=='-':return 'no','dag',n,''
