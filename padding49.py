"""Report 422. Identity padding at weak head, with an independent return table."""
from pathlib import Path
import sys

from check_feedback49 import read
from relay49 import lift, spine
from tick_census import normalize
from verify_61 import app, encode, parse, require, step

I = (1,)


def q(t, n):
    return (app(lift(t), 1, *([I]*n)),) if n else t


def p(t, d):
    a = lift(t)
    return ((a, app(a, I, q(1, d))),)


def a(n, d):
    return (app(1, p(q(1, n), d), *([I]*n)),)


def prove(bits):
    t = parse(bits)
    for i in range(13):
        if len(t) != 2 or len(encode(t)) > 700:
            return
        f, x, *_ = spine(t)
        if f == x:
            for d in range(1, 13):
                if f == a(0, d):
                    return i, d
        t = step(t)


def check_family():
    # Test the schematic equations as beta equalities under fresh binders.
    for d in range(1, 6):
        h = a(0, d)
        require(normalize((h, I)) == normalize((q(1, d),)), "initial shift")
        require(normalize(p(h, d)) == normalize(a(2*d, d)), "first operator")
        require(prove(encode((h, h))) == (0, d), "launch")
        for n in range(1, 7):
            u = a(n, d)
            require(normalize((u, I)) == I, "identity")
            for m in range(6):
                require(normalize(p(q(u, m), d)) == normalize(q(a(n+d, d), m)),
                        "preserve padding")
    require(not prove(encode((I, I))), "identity control")
    require(not prove(encode((((1,),), (h, h)))), "erased")


if __name__ == "__main__":
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    import blc
    import optional_returns
    import stack_induction
    data = read("probe49")
    b = data[289]["blc"]
    require(prove(b) == (1, 1), "probe 290")
    print(290, b, prove(b))
    check_family()
    b = data[176]["blc"]
    program = stack_induction.lift(blc.parse(b))
    result = optional_returns.analyze(program, depth=4, head=True, cap=12000)
    require(result and result["calls"] == 214 and result["empty"] == 59, "probe 177")
    print(177, b, result)
