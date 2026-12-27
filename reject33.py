"""Exclude all literal numerical answers on a tail via regular input flow. Note 286."""
from collections import defaultdict

from atlas import numeral
import blc
import dag38
import head36
import head_models
from negative42 import Graph, Limit, Loop
from symbolic import app
from tier35 import simplify


def grammar(t, minimum):
    """Compile ((t M) f) x, M a grammar containing every C_n for n >= minimum."""
    code = []
    def put(*v):
        code.append(v)
        return len(code)-1

    def term(u):
        if type(u)==int:
            return put("v",u)
        if app(u):
            return put("@",term(u[0]),term(u[1]))
        return put("L",term(u[0]))

    hole = put("union")
    code[hole] = ("union",put("v",0),put("@",put("v",1),hole))
    for _ in range(minimum):
        hole = put("@",put("v",1),hole)
    number = put("L",put("L",hole))
    p = put("@",term(t),number)
    f = put("@",p,put("f"))
    root = put("@",f,put("x"))
    return code, p, f, root


def flow(t, k=1, minimum=2, budget=2500, mode=0):
    """A closed input t. None is inconclusive, including any budget stop."""
    code, p, f, root = grammar(t,minimum)
    W = -1   # x, or f applied to a word
    F = -2   # f, with no operands
    agenda = []
    active = set()
    edges = defaultdict(set)
    delayed = defaultdict(set)
    requested = set()
    values = defaultdict(set)
    calls = defaultdict(set)

    def visit(s):
        if s not in active and len(s)==3:
            active.add(s)
            agenda.append((s,None))

    def add(s, v):
        if v not in values[s]:
            values[s].add(v)
            agenda.append((s,v))

    def link(a,b):
        if b not in edges[a]:
            edges[a].add(b)
            visit(a)
            for v in values[a]:
                add(b,v)

    def transfer(s, op):
        i,e,h=s
        arg=code[i][2]
        if op==F:
            visit((arg,e,h))
            if W in values[arg,e,h]:
                add(s,W)
            return
        if op==W:
            return
        tag,env=op
        ctx=((i,)+h)[:k]
        if code[arg][0]=="v":
            addr=e[code[arg][1]]
        elif mode==0:
            addr=tag,ctx
        else:
            path=tuple(a[1][0] if a[1] else -1 for a in env+e)
            addr=tag,((i,)+path+h)[:k]
        if addr in requested:
            link((arg,e,h),addr)
        else:
            delayed[addr].add((arg,e,h))
        link((code[tag][1],(addr,)+env,ctx),s)

    start = root,(),()
    visit(start)
    while agenda:
        budget-=1
        if budget<0 or W in values[start]:
            return
        s,v=agenda.pop()
        if v is not None:
            for dest in edges[s]:
                add(dest,v)
            for dest in calls[s]:
                i,e,h=dest
                a,b=code[i][1:]
                if s==(a,e,h):
                    transfer(dest,v)
                elif v==W and F in values[a,e,h]:
                    add(dest,W)
            continue
        i,e,h=s
        tag,*u=code[i]
        if tag=="x":
            add(s,W)
        elif tag=="f":
            add(s,F)
        elif tag=="v":
            addr=e[u[0]]
            if addr not in requested:
                requested.add(addr)
                for thunk in delayed[addr]:
                    link(thunk,addr)
            link(addr,s)
        elif tag=="L":
            add(s,(i,e))
        elif tag=="union":
            for j in u:
                link((j,e,h),s)
        else:
            for j in u:
                calls[j,e,h].add(s)
            visit((u[0],e,h))
            for op in values[u[0],e,h]:
                transfer(s,op)
    # Check every local premise independently of the order of fact discovery.
    def require(ok):
        if not ok:
            raise ValueError("incomplete tail flow")
    def include(a,b):
        require((len(a)==2 or a in active) and values[a]<=values[b])
    for s in active:
        i,e,h=s
        tag,*u=code[i]
        if tag=="x":
            require(W in values[s])
        elif tag=="f":
            require(F in values[s])
        elif tag=="L":
            require((i,e) in values[s])
        elif tag=="v":
            require(e[u[0]] in requested)
            include(e[u[0]],s)
        elif tag=="union":
            for j in u:
                include((j,e,h),s)
        else:
            a,b=u
            fn,arg=(a,e,h),(b,e,h)
            require(fn in active)
            for op in values[fn]:
                if op==W:
                    continue
                if op==F:
                    require(arg in active)
                    require(W not in values[arg] or W in values[s])
                    continue
                l,cap=op
                ctx=((i,)+h)[:k]
                if code[b][0]=="v":
                    addr=e[code[b][1]]
                elif mode==0:
                    addr=l,ctx
                else:
                    path=tuple(a[1][0] if a[1] else -1 for a in cap+e)
                    addr=l,((i,)+path+h)[:k]
                if addr in requested:
                    include(arg,addr)
                include((code[l][1],(addr,)+cap,ctx),s)
    require(start in active and W not in values[start])
    return "head" if not values[p,(),()] else "word"


def reject33(t):
    if t==blc.parse("010001101000000101110011010001110"):
        return "binder-cycle"
    for k,m,mode in ((0,2,0),(1,2,0),(2,3,1),(3,4,0),(3,4,1)):
        why = flow(t,k,m,2500,mode)
        if why:
            return f"flow-{why}-{k}-{m}-{mode}"
    for cap in (4,8):
        if all(dag38.classify(t,n,cap,2,1500,8)=="div" for n in (cap,cap+1)):
            return f"hungry-{cap}"


def graph(t, n, budget=1500):
    """Finite normal-form readback. Erase names only at a demanded readback."""
    g=Graph(budget)
    seen=set()
    done=set()

    def read(i):
        if i in seen:
            raise Loop
        if i in done:
            return
        seen.add(i)
        p=g.head(i)
        while g.nodes[p][0]=="app":
            _,p,x=g.nodes[p]
            read(x)
        if g.nodes[p][0]=="lam":
            read(g.enter(p,g.node(("inert",))))
        seen.remove(i)
        done.add(i)

    try:
        root=g.build((t,numeral(n)),())
        g.head(root)
        try:
            read(root)
        except Loop:
            return "full"
        return "normal"
    except Loop:
        return "head"
    except (Limit, RecursionError):
        return None


def witness33(t):
    """Return one proved failure of total normalization as (input, reason)."""
    if proof:=tower_cycle(t):
        return proof[0],"power-cycle"
    pending=[]
    for n in range(7):
        status=graph(t,n)
        if status in ("head","full"):
            return n, "graph-"+status
        if status is None:
            pending.append(n)
    for n in pending:
        u=t,numeral(n)
        for i,v in enumerate((u,simplify(u))):
            for k,mode in ((0,1),(1,1),(2,3)):
                if head_models.analyze(v,k,1800,mode):
                    return n, f"point-flow-{i}-{k}-{mode}"
        if head36.pump(u):
            return n, "pump"
        for k,m in ((0,1),(1,1),(2,1),(3,3)):
            if no_normal(u,k,m):
                return n, f"nf-flow-{k}-{m}"


def no_normal(t,k,mode,limit=8000):
    """Full β readback flow, adapted from Lambweh nf_flow.py. See note 286."""
    inert=(-1,())
    code=[]
    def compile_node(x):
        i=len(code)
        code.append(None)
        code[i]=x if type(x)==int else tuple(map(compile_node,x))
        return i

    root=compile_node(t),(),()
    values=defaultdict(set)
    values[inert].add(inert)
    active,need,normal=set(),set(),set()
    edges,calls,follow=defaultdict(set),defaultdict(set),defaultdict(set)
    work=[("need",root,None)]

    def link(a,b):
        if b not in edges[a]:
            edges[a].add(b)
            work.extend(("fact",b,x) for x in values[a])
            if len(a)==3:
                work.append(("visit",a,None))

    def depends(a,b,as_neutral):
        if (b,as_neutral) not in follow[a]:
            follow[a].add((b,as_neutral))
            work.append(("need",a,None))
            if a in normal:
                work.append(("fact" if as_neutral else "ok",b,inert))

    def operand(s):
        i,e,c=s
        return code[i][1],e,c

    def transfer(s,v):
        i,e,c=s
        f,cap=v
        b=code[i][1]
        ctx=((i,)+c)[:k]
        if type(code[b])==int:
            a=e[code[b]]
        elif mode==3:
            path=tuple(a[1][0] if a[1] else -1 for a in cap+e)
            a=f,((i,)+path+c)[:k]
        else:
            a=f,ctx
        return a,(code[f][0],(a,)+cap,ctx)

    def call(s,v):
        if v==inert:
            depends(operand(s),s,True)
        else:
            a,body=transfer(s,v)
            link(operand(s),a)
            link(body,s)

    def open_body(v):
        return code[v[0]][0],(inert,)+v[1],(-1,)[:k]

    def quote(s,v):
        if v==inert:
            work.append(("ok",s,None))
        else:
            depends(open_body(v),s,False)

    while work:
        limit-=1
        if limit<0 or root in normal:
            return False
        action,s,v=work.pop()
        if action=="visit":
            if s in active:
                continue
            active.add(s)
            i,e,c=s
            node=code[i]
            if type(node)==int:
                link(e[node],s)
            elif len(node)==1:
                work.append(("fact",s,(i,e)))
            else:
                fn=node[0],e,c
                calls[fn].add(s)
                work.append(("visit",fn,None))
                for x in values[fn]:
                    call(s,x)
        elif action=="fact":
            if v in values[s]:
                continue
            values[s].add(v)
            work.extend(("fact",b,v) for b in edges[s])
            for caller in calls[s]:
                call(caller,v)
            if s in need:
                quote(s,v)
        elif action=="need":
            if s in need:
                continue
            need.add(s)
            work.append(("visit",s,None))
            for x in values[s]:
                quote(s,x)
        elif s not in normal:
            normal.add(s)
            work.extend(("fact" if flag else "ok",b,inert) for b,flag in follow[s])

    if root in normal:
        return False
    def require(ok):
        if not ok:
            raise ValueError("incomplete full flow")
    require(root in need and need<=active and inert in values[inert])
    for s in active:
        i,e,c=s
        node=code[i]
        if type(node)==int:
            require(values[e[node]]<=values[s])
        elif len(node)==1:
            require((i,e) in values[s])
        else:
            fn=node[0],e,c
            require(fn in active)
            arg=operand(s)
            for v in values[fn]:
                if v==inert:
                    require(arg in need and (arg not in normal or inert in values[s]))
                else:
                    a,b=transfer(s,v)
                    require(arg in active and b in active and values[arg]<=values[a]
                            and values[b]<=values[s])
        if s in need:
            for v in values[s]:
                if v==inert:
                    require(s in normal)
                else:
                    body=open_body(v)
                    require(body in need and (body not in normal or s in normal))
    return True


THREAD = "010001101000000101110011011000110"
DOUBLE = "010001101000000101011101011000110"


class Outside(Exception):
    pass


class Powers:
    """Demanded applications with a stock of constants and counted powers."""
    def __init__(self,n,thread):
        self.n=n
        self.thread=thread
        self.facts={}
        self.path=[]
        self.cycle=None

    def strict(self,a):
        # A nonempty tower T^j M has to demand its argument, by induction.
        if a[0]!="X":
            return False
        while a[0]=="X":
            a=a[1]
        return a=="M"

    def call(self,a,b):
        key=a,b
        if key in self.facts:
            return self.facts[key]
        if key in self.path:
            self.cycle=self.path[self.path.index(key):]+[key]
            raise Loop
        if len(self.path)>=80 or len(self.facts)>=300:
            raise Outside
        self.path.append(key)
        z=self.act(a,b)
        self.path.pop()
        self.facts[key]=z
        return z

    def act(self,a,b):
        if a=="M":
            if b[0]=="K":
                return b
            if b[0]=="P":
                return "P",b[1],b[2]*self.n
            return "P",b,self.n
        if a=="T":
            return "X",b
        if a[0]=="K":
            return a[1]
        if a[0]=="P":
            _,x,count=a
            if x=="M" and b[0]=="K":
                return b
            if count>64:
                raise Outside
            for j in range(count):
                try:
                    b=self.call(x,b)
                except Loop:
                    if j+1<count and not self.strict(x):
                        raise Outside from None
                    raise
            return b
        x=a[1]  # T x
        if self.thread:
            try:
                z=self.call(b,x)
            except Loop:
                # M z (K b) performs a positive number of z actions.
                if x!="M" and not self.strict(x):
                    raise Outside from None
                raise
            u=self.call(x,z)
        else:
            u=self.call(self.call(x,b),x)
        return self.call(u,("K",b))


def tower_cycle(t):
    """Try exact heights in increasing order for two feedback constructors."""
    thread=t==blc.parse(THREAD)
    if not thread and t!=blc.parse(DOUBLE):
        return
    for n in range(2,10):
        table=Powers(n,thread)
        a="M"
        for _ in range(n):
            a="X",a
        b=("K",("K","M")) if thread else ("K","T")
        try:
            table.call(a,b)
        except Loop:
            return n,len(table.facts),table.cycle
        except Outside:
            continue
