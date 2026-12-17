"""Recognize first-order map updates and read their clocks. See note 53."""
from arithmetic import M, P, KM, I, it
from diagonals import Map, execute
from models35 import walk
from symbolic import lam


def compile_level(f):
    if not lam(f):
        return
    for inner in walk(f[0]):
        if not lam(inner):
            continue
        try:
            node = (inner,)
            expr = execute(node[0][0], Map('i','u'), 'x')
        except (IndexError, TypeError, ValueError):
            continue
        if not isinstance(expr, str):
            continue
        for seed, init in [(KM,'n'), ((M,KM),'n'), (M,'x^n'), (I,'x')]:
            for step, mul in [(node,1), ((M,node),2)]:
                for count, k in [(M,'n'), (P,'P')]:
                    op = it(step, seed, count)
                    for body, end in [((op,M),'h(n)'), ((op,P),'h(P)'), (it(op,M),'h^n(n)')]:
                        if body != f[0]:
                            continue
                        if k=='P':
                            if init!='n' or expr!='h[i,u]^x(x)':
                                return
                            return 'fixed', 'n'
                        clock = 'n' if mul==1 else 'n^2'
                        return 'map', f'h0(x)={init}, h_next(x)={expr}, level={clock}, return {end}'
            if f[0]==(it(((1, node[0]),),seed),M):
                # Inside the update n is at distance one. The body passed
                # to execute contains no references to n.
                return 'map', f'h0(x)={init}, h_next=(x -> {expr}) iterated n times, level=n, return h(n)'
