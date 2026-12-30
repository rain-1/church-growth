"""Guarded powers of a dynamically constructed operator. See report 612."""
from atlas import numeral
import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from shortlist35 import literal, nf
from symbolic import app, lam

SOURCE = named(r"\m.m (\a.a (\b.b (\c.a) a b)) m")
READ = named(r"\m.m (\a.a (\b.b (\c.a) a b)) m m")


def cargo(t):
    return t in (1, 2) or app(t) and cargo(t[0]) and cargo(t[1])


def guarded(step):
    # Under the binder for b the variables b, X, m are 0, 1, 2.
    if not lam(step) or not app(step[0]) or step[0][0] != 0:
        return False
    f = step[0][1]
    if not lam(f) or not app(f[0]) or f[0][1] != 0:
        return False
    head = f[0][0]
    return app(head) and head[0] == (0, (2,)) and cargo(head[1])


def probes(t):
    """Count numerical probes, or None when the sufficient condition fails."""
    if not lam(t):
        return
    body = t[0]
    j = 0
    while app(body) and homogeneous(body[1]):
        head = body[0]
        if app(head) and homogeneous(head[0]):
            step = head[1]
            while app(step) and homogeneous(step[0]):
                step = step[1]
            if guarded(step):
                return j
        body = head
        j += 1


def prove(t):
    if probes(t) is not None:
        return "below-L"


def check():
    for k, t, j in ((17240026, SOURCE, 0), (211733322, READ, 1)):
        assert blc.encode(t) == program(37+4*j, k) and probes(t) == j
        print(k, blc.encode(t), "probes", j)
    for n in (0, 1):
        m = numeral(n)
        assert literal(nf((SOURCE, m))) == (None if n else 0)
        assert literal(nf((READ, m))) == (1 if n else None)
    # Construct V_2 independently and compare whole normal forms before reading.
    op = named(r"\a\b.b (\c.a) a b")
    m = numeral(2)
    v, p = m, 2
    for _ in range(2):
        v, p = nf((numeral(p), (op, v))), p**p
    assert v == nf((SOURCE, m)) and literal(v) is None and p == 256
    assert literal(nf(((m, (op, m)), m))) == 16
    print("two updates agree at n=2, p_2 =", p, "readout by theorem =", 2**p)
    assert probes(named(r"\m.m (m (\a.a (\b.b (\c.a) (a (m a)) b))) (m m) m m")) == 2
    for text in (r"\m.m (\a.a (\b.b (\c.a) b b)) m",
                 r"\m.m (\a.a (\b.b (\c.m) a b)) m",
                 r"\m.m (\a.a (\b.b (\c.a) a a)) m"):
        assert prove(named(text)) is None


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
