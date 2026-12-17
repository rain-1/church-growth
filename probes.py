"""Finite observations of an iterated function, valid on n >= 2. Note 44."""
from arithmetic import I,Z,M
from symbolic import app,lam,free
from scale import Unknown

# M and P are *exact*, all larger positive indices can be forgotten.
TESTS=('I','Z','M','P',('K','M'),('K',('K','M')),('K','Z'))
NUM=('M','P','large')


def power(g,seed):
    """Return the common result of every iteration count >= 2."""
    x=act(g,act(g,seed))
    if act(g,x)==x:
        return x
    raise Unknown


def act(g,x):
    if g=='I':
        return x
    if g=='Z':
        return 'I'
    if g in NUM:
        if x in NUM:
            return 'P' if x==g=='M' else 'large'
        if x in ('I','Z') or x[0]=='K':
            return x
        if x[0]=='power':
            return x  # still at least two repetitions
        return 'power',x
    if g[0]=='K':
        return g[1]
    if g[0]=='power':
        return power(g[1],x)
    if g[0]=='table':
        if x in TESTS:
            value=g[1][TESTS.index(x)]
            if value is not None:
                return value
        raise Unknown
    if g[0]=='lam':
        return run(g[1],(x,)+g[2])
    raise Unknown


def run(t,env=('M',)):
    if type(t)==int:
        return env[t]
    if t==I:
        return 'I'
    if t==Z:
        return 'Z'
    if app(t):
        return act(run(t[0],env),run(t[1],env))
    if not free(t[0]):
        x=run(t[0],(None,)+env)
        return 'Z' if x=='I' else ('K',x)
    return 'lam',t[0],env


def observe(g):
    row=[]
    for x in TESTS:
        try:
            v=act(g,x)
            row.append(v if v in TESTS else None)
        except (Unknown,RecursionError):
            row.append(None)
    return 'table',tuple(row)


def loop(step,seed):
    """Apply a map constructor to the current partial table, forgetting syntax."""
    op=run(step)
    row=observe(run(seed))
    for _ in range(2):
        row=observe(act(op,row))
    while True:
        after=observe(act(op,row))
        weaker=('table',tuple(x if x==y else None for x,y in zip(row[1],after[1])))
        if row==weaker:
            return row
        row=weaker


def map_value(body):
    # Find an iterated binary operation in the given context.
    if lam(body):
        # The unused binder around I makes Z.
        if free(body[0]):
            raise Unknown
        from symbolic import replace
        if map_value(replace(body[0],I))=='I':
            return 'Z'
        raise Unknown
    if not app(body):
        raise Unknown
    if app(body[0]):
        count,step=body[0]
        if count==M and app(step) and step[0]==M:
            step=step[1]
        if lam(step):
            try:
                if run(count) in NUM:
                    return loop(step,body[1])
            except (Unknown,RecursionError):
                pass
    try:
        return act(map_value(body[0]),run(body[1]))
    except (Unknown,RecursionError):
        return act(run(body[0]),map_value(body[1]))


def infer(f):
    if lam(f):
        try:
            x=map_value(f[0])
            return {'M':'n','P':'n^n','Z':'0'}.get(x)
        except (Unknown,RecursionError):
            pass
