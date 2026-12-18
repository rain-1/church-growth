"""Finite probe automata, including self-application and variable spines."""
from symbolic import app,free,I,K
from arithmetic import D
from scale import Unknown

ID=('I',)
NUM=('N',)
VAR=('f',)
WORD=('word',)
CHAIN=('chain',)
CONST=('K',)
DUP=('D',)
ANY=('opaque',)


def wrap(x):return 'const',x
ZERO=wrap(ID)
E=('one',)
BASIS=(NUM,ID,ZERO,wrap(NUM),wrap(ZERO),CONST,E,wrap(wrap(NUM)),DUP,VAR,WORD,CHAIN,wrap(CONST),wrap(DUP),wrap(VAR),ANY)
SAFE=(*BASIS[:-1],wrap(WORD),wrap(CHAIN),wrap(wrap(ZERO)))


def evaluate(f,n,cut=8,chains=False):
    # n is exact below cut, otherwise a representative modulo 12.
    fuel=16000
    serial=0
    observing=False

    def run(t,env):
        if type(t)==int:return env[t]
        if t==I:return ID
        if t==K:return CONST
        if t==D:return DUP
        if t==(((1,0),),):return E
        if app(t):
            a=run(t[0],env)
            if a[0]=='const':return a[1]
            return act(a,run(t[1],env))
        if not free(t[0]):return wrap(run(t[0],(None,)+env))
        if app(t[0]) and t[0][1]==0 and not free(t[0][0]):
            x=run(t[0][0],(None,)+env)
            if abstraction(x):return x
        return 'lam',t[0],tuple(v if v and free(t,i) else None for i,v in enumerate(env))

    def abstraction(x):
        return x[1][-1] if x[0]=='obs' else x[0] not in ('word','f','opaque')

    def number(x):return x[0] in ('N','count')

    def widen(x):
        if number(x):return NUM
        if x[0]=='const':return wrap(widen(x[1]))
        return x

    def observe(x):
        nonlocal observing
        old=observing
        observing=True
        row=[]
        try:
            for arg in (*BASIS,x):
                try:
                    val=act(x,arg)
                    val=widen(val)
                    row.append(val if val in SAFE else None)
                except (Unknown,RecursionError):
                    row.append(None)
            return (*row,abstraction(x))
        finally:observing=old

    def abstract(row):
        nonlocal serial
        serial+=1
        return 'obs',row,serial

    def loop(k,op,x):
        nonlocal observing
        # One table records guaranteed values for a single unknown map.
        # Every iteration gets a fresh name. Cycle keys forget only the name.
        row=observe(x)
        seen={}
        for i in range(16):
            if i==k and k<cut:return abstract(row)
            if not any(row[:-1]):raise Unknown
            if row in seen:
                j=seen[row]
                period=i-j
                if j<=cut and 12%period==0:
                    return abstract(list(seen)[j+(k-j)%period])
                raise Unknown
            seen[row]=i
            observing=True
            try:row=observe(act(op,abstract(row)))
            finally:observing=False
        raise Unknown

    def chain(x):
        return x==CHAIN or (abstraction(x) and act(x,WORD)==WORD)

    def repeat(k,op,x):
        if chains and op[0]=='lam':
            try:
                if chain(x) and chain(act(op,CHAIN)):return CHAIN
            except (Unknown,RecursionError):pass
        if k is not None and not observing and op[0]=='lam':
            try:return loop(k,op,x)
            except (Unknown,RecursionError):pass
        states=[]
        for i in range(14):
            if k==i and k<cut:return x
            if x in states:
                j=states.index(x)
                p=i-j
                if k is None:
                    if p==1 and j<=2:return x
                elif j<=cut and 12%p==0:
                    return states[j+(k-j)%p]
                raise Unknown
            states.append(x)
            x=act(op,x)
        raise Unknown

    def act(g,x):
        nonlocal fuel
        fuel-=1
        if fuel<0:raise Unknown
        a=g[0]
        if a=='const':return g[1]
        if g==CONST:return wrap(x)
        if g==DUP:return act(x,x)
        if g==ID:return x
        if g==E and abstraction(x):return x
        if g in (VAR,CHAIN) and x==WORD:return WORD
        if a=='obs':
            if g is x:y=g[1][-2]
            elif number(x):y=g[1][0]
            elif widen(x) in BASIS:y=g[1][BASIS.index(widen(x))]
            else:y=None
            if y is None:y=g[1][-3]
            if y is None:raise Unknown
            return y
        if a=='lam':return run(g[1],(x,)+g[2])
        if number(g):
            if number(x):
                if a==x[0]=='count':
                    v=x[1]**g[1]
                    return 'count',v if v<cut else cut+(v-cut)%12
                return NUM
            if x in (ID,E) or x[0]=='const':return x
            if x in (VAR,CHAIN):return CHAIN
            if x[0]=='pow':
                m=None if a=='N' or x[1] is None else g[1]*x[1]
                if m is not None and m>=cut:m=cut+(m-cut)%12
                return 'pow',m,x[2]
            return 'pow',None if a=='N' else g[1],x
        if a=='pow':return repeat(g[1],g[2],x)
        raise Unknown

    try:
        v=act(run(f,()),('count',n))
        if number(v) or v in (ZERO,E):return True
        if not abstraction(v):return False
        v=act(v,VAR)
        return abstraction(v) and act(v,WORD)==WORD
    except (Unknown,RecursionError):
        return False


def prove(g):
    return any(all(evaluate(g,n,chains=c) for n in range(8,20)) for c in (False,True))
