"""Reproduce the two adjacent 45-bit ranks and classify an infinite family.

Reports 493 and 494. Use a power of the transformation controlled by a product of
application trees. The scalar case admits exact tower heights, with no need
to evaluate the tower itself.
"""

from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import named
from clocks34 import tree
from ranges import rank, program
from shortlist35 import nf
from symbolic import app, lam

LIVE = named(r"\h\f\y.y h (y f) y")
FROZEN = named(r"\h\f\y.y h (f y) y")
FEEDBACK = named(r"\h\f\y.f y h f y")
READOUT = named(r"\h\f\y.y h f (f y)")
METHODS = {LIVE:"transformer", FROZEN:"pointwise", FEEDBACK:"feedback", READOUT:"readout"}


def build(step, clocks=(0,)):
    """Each clock is a nonempty application tree of the input variable."""
    op = step
    for t in reversed(clocks):
        op = t, op
    return ((((op, 0), 0), 0),)


def classify(t):
    if not lam(t):
        return
    op = t[0]
    for _ in range(3):
        if not app(op) or op[1] != 0:
            return
        op = op[0]
    clocks = []
    while app(op):
        if not tree(op[0]):
            return
        clocks.append(op[0])
        op = op[1]
    if clocks and op in METHODS:
        return METHODS[op], tuple(clocks)


def tower_height(n, steps):
    """Height h with tetration(n,h) < frozen index < tetration(n,h+1)."""
    if n < 3 or steps < 2:
        raise ValueError("the tower estimate requires n>=3 and at least two steps")
    return 2 + (n**steps-1)//(n-1)


def facts():
    for step, k in ((LIVE, 2578386727), (FROZEN, 2578386728)):
        f = build(step)
        bits = blc.encode(f)
        assert len(bits) == 45 and bits == program(45,k) and rank(bits) == k
        assert [output(f,i) for i in [0,1]] == [0,1]
        yield k, bits, classify(f)[0]


def check():
    from reset491 import R
    assert classify(R) is None
    assert classify(build(LIVE, ())) is None
    assert classify(build(FROZEN, ((0,),))) is None
    for step in METHODS:
        for clocks in ((0,), (0,0), ((0,0),), (0, (0,0))):
            f = build(step,clocks)
            assert classify(f)[1] == clocks
            assert output(f,1) == 1
            expected = (0,) if step==READOUT and clocks==((0,0),) else numeral(0)
            assert nf((f,numeral(0))) == expected
    # Leave f rigid at the first transformation. In the live program the
    # right branch is an actual chain. In the frozen program it repeatedly
    # applies f C_y, which may be replaced by a single numeral after a call.
    for n in range(2,4):
        for y in range(2,4):
            for step in (LIVE,FROZEN):
                f = (((step,numeral(n)),0),numeral(y))
                v = numeral(y)
                head = 0 if step == LIVE else (0,numeral(y))
                for _ in range(n**y * (y if step == LIVE else 1)):
                    v = head,v
                assert nf((f,)) == (v,)
    # Feedback counts f(y), readout starts at f(y). Check the two sources.
    for step,k in ((FEEDBACK,4832801613),(READOUT,4832796108)):
        f=build(step)
        assert blc.encode(f)==program(46,k)
        assert [output(f,i) for i in [0,1]]==[0,1]
    # Keep h rigid and f = C_2. Then f C_y is C_(y^2).
    for y in range(2,5):
        for step in (FEEDBACK,READOUT):
            term=(((step,0),numeral(2)),numeral(y))
            v=numeral(2)
            for _ in range(y*y if step==FEEDBACK else y):
                v=0,v
            assert nf(term)==(v,numeral(y if step==FEEDBACK else y*y))
    for n in range(3,10):
        for j in range(1,10):
            assert tower_height(n,j+1) == 2+sum(n**i for i in range(j+1))
        # log_n(2*n^n)+n^n*n^n < n^(n^n) after the first E.
        assert n+1+n**(2*n) < n**(3*n) and 3*n < n**n


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for row in facts():
        print(*row)
    check()
    for n in (3,4,5,10,20):
        print(n,tower_height(n,n))
