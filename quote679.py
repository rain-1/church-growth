"""An interpreter that outputs a finite primitive recursion scheme. Report 679."""
from functools import cache
from symbolic import app, free, I


class Unknown(Exception):
    pass


def prove(t, n, cap=6, mod=2, budget=4000, *, fold=True, forget=False):
    from positive import free as indices
    if indices(t):
        return False
    if cap < 4 or mod not in (2, 6, 12) or n < cap:
        raise ValueError((cap, mod, n))
    tags = []
    ids = {}

    def node(*v):
        if v not in ids:
            ids[v] = len(tags)
            tags.append(v)
        return ids[v]

    def pack(k):
        return k if k < cap else cap + (k-cap) % mod

    def power(base, k):
        a, *v = tags[base]
        if a in ('id', 'const'):
            return base
        if a == 'num':
            b = v[0]   # only numerals >= 2
            if k < cap.bit_length() and b**k < cap:
                return node('num', b**k)
            return node('num', cap + (pow(b, k, mod)-cap) % mod)
        if a == 'power':
            return power(v[0], pack(k*v[1]))
        return node('power', base, k)

    rigid, opaque = node('rigid'), node('opaque')
    ident = node('id')
    probing = False

    def run(u, env):
        if type(u) is int:
            return env[u]
        if app(u):
            return act(run(u[0], env), run(u[1], env))
        if u == I:
            return ident
        if not free(u[0]):
            return node('const', run(u[0], (None,)+env))
        if app(u[0]) and u[0][1] == 0 and not free(u[0][0]):
            h = run(u[0][0], (None,)+env)
            if tags[h][0] in ('id','const','num','power','lam'):
                return h
        return node('lam', u[0], tuple(x if free(u,j) else None for j,x in enumerate(env)))

    @cache
    def collapse(g):
        nonlocal probing
        probing = True
        try:
            letter = node('letter')
            h = act(g, letter)
            if h == letter:
                return ident
            if tags[h][0] in ('id','const','num','power','lam'):
                out = tags[act(h, node('chain', 0))]
                if out[0] == 'chain' and out[1] >= 2:
                    return node('num', out[1])
        except (Unknown, RecursionError):
            pass
        finally:
            probing = False
        return g

    def narrow(g):
        if fold and not probing and tags[g][0] == 'lam':
            return collapse(g)
        return g

    def loop(base, k, x):
        seen = {}
        for i in range(cap+mod+1):
            x = narrow(x)
            if k < cap and i == k:
                return x
            if x in seen:
                j = seen[x]
                if k < cap or (j <= cap and mod % (i-j) == 0):
                    return list(seen)[j+(k-j) % (i-j)]
                raise Unknown
            seen[x] = i
            x = act(base, x)
        raise Unknown

    @cache
    def act(g,x):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Unknown
        a, *v = tags[g]
        if a == 'id':
            return x
        if a == 'const':
            return v[0]
        if a == 'rigid':
            quote(x)
            return rigid
        if a == 'letter' and tags[x][0] == 'chain':
            return node('chain', pack(tags[x][1]+1))
        if a == 'num':
            return power(narrow(x), v[0])
        if a == 'lam':
            return run(v[0], (x,)+v[1])
        if a == 'power':
            base, k = v
            if k >= cap and forget:
                try:
                    return loop(base,k,x)
                except (Unknown, RecursionError):
                    x = opaque
                    for _ in range(cap):
                        x = act(base,x)
                    return x
            return loop(base,k,x)
        if a == 'opaque':
            return opaque
        raise Unknown

    @cache
    def quote(g):
        a = tags[g][0]
        if a in ('rigid', 'id', 'num'):
            return
        if a in ('letter','chain','opaque'):
            raise Unknown
        quote(act(g, rigid))

    try:
        quote(act(run(t, ()), node('num', pack(n))))
        return True
    except (Unknown, RecursionError):
        return False
    finally:
        for f in (act, collapse, quote):
            f.cache_clear()
