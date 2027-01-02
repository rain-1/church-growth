"""The mixed reset and an independently reducible skeleton. Report 684."""
from blocks_bound import named
from constructions37 import product, nest, nf
from atlas import numeral
import blc
import ranges

SOURCE = "0001011000011000000101011011011101111010"
RANK = 110713569
STEP = named(r"\m\x.x (\a\b.b a x m)")[0]
TERM = named(r"\m.m (\x.x (\a\b.b a x m)) m")


def constructor(x, original):
    # Both parameters closed or opaque constants for the open reductions.
    return ((product(0, 1, x, original),),)


def residual_bits(n, s, phase):
    """The entire unshared answer after 0, 1 or 2 steps of a round."""
    if min(n,s) < 2 or phase not in (0,1,2):
        raise ValueError((n,s,phase))
    v, m = 5*s+6, 5*n+6
    u = 4+s*(11+v+m)
    return (v, u, 15+u+m+s*(10+v+m))[phase]


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay.")
    assert blc.encode(TERM) == SOURCE and len(SOURCE) == 40
    assert ranges.rank(SOURCE) == RANK and ranges.program(40,RANK) == SOURCE
    assert TERM == (product(0,STEP,0),)
    assert nf((TERM,numeral(0))) == nf(numeral(0))
    assert nf((TERM,numeral(1))) == nf(constructor(numeral(1),numeral(1)))
    checks = 0

    def equal(x, y):
        nonlocal checks
        assert nf(x) == nf(y), (x,y)
        checks += 1

    # Keep the original argument M and the new seed z distinct. At a
    # contraction only expose a numeral when its count is needed.
    o, v, u, b, d = "M", "z", "U", "B", "D"
    a = constructor(v,o)
    step = ((0, constructor(2,o)),)
    for s in range(2,10):
        p = numeral(s)
        actual_u = p,a
        e = nest(a,s,b)
        prev = nest(a,s-1,b)
        equal((step,v),(v,a))
        equal((actual_u,b),e)
        equal((step,e),product(v,prev,e,o,o))
        equal((prev,e),product(b,(a,b),*([v,o,v,o]*(s-1))))
        equal(((a,b),actual_u),product(e,v,o))
        equal(product(constructor(u,o),d,p),product(nest(d,s,u),o))
        equal(product(a,d,p),product(nest(d,s,v),o))
        # Expand just the leading V of the waiting stack, independently
        # of every other V in the product.
        stack = [p,o,v,o] + [v,o,v,o]*(s-2)
        equal(product(constructor(u,o),(a,b),*stack),
              product(nest((a,b),s,u),o,o,v,o,*stack[4:]))
        for x in range(1,7):
            power = numeral(x),a
            equal(product(constructor(actual_u,o),d,power),
                  product(nest(a,x+s-1,d),v,o,o))
            equal(product(constructor(u,o),v,numeral(x)),
                  product(nest(v,x,u),o))
            equal(product(constructor(u,o),v,nest(a,x,o)),
                  product(nest(a,x,o),v,u,o))
            equal(((numeral(x),actual_u),o),nest(a,x*s,o))
    return checks


if __name__ == "__main__":
    print(f"40.{RANK}: {replay()} open beta identities passed")
