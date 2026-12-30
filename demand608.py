"""Clock, swap, suspension and delayed potential rules of report 608."""
import csv
from collections import Counter
from pathlib import Path
import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

BODIES = {
    11750851: r"m (m D (\a\b.b m a))",
    12039636: r"m (m (\a.a (\b\c.a c b)) m)",
    13248630: r"D (\a.a m (\b.a (b a)))",
    13250789: r"D (\a.m a m (\b.b a))",
    13258205: r"D (m (\a.m (a m (\b.a))))",
    13760995: r"(\x.x x x) (\a\b.b m (a b))",
    13761271: r"(\x.x x x) (\a\b.a m b b)",
    13762637: r"(\x.x x x) (m (\a\b.b a m))",
    13772109: r"m D (\a\b\c.c m a)",
    13772494: r"m D (\a\b.b m (a b))",
    13772648: r"m D (\a\b.b (b m) a)",
    13772760: r"m D (\a\b.b m a b)",
    13774136: r"m D (m (\a\b.b a m))",
    14158502: r"m (\a.a (a a)) (\a\b.b m a)",
    14161895: r"m (m D) (\a\b.b m a)",
    14238212: r"(\a.a a (a m)) (\a.m (\b.b a))",
    14539255: r"m (\a.a (\b.m) a) (\a\b\c.c b)",
    15245527: r"m (\a.a (\b\c.b)) m m D",
    15746927: r"m (\a.a (\b\c.c b m)) (\a.m)",
    15746953: r"m (\a.a (\b\c.c m b)) (\a.m)",
    15839225: r"m (\a\b.a (b b) a) m (\a.m)",
    15839236: r"m (\a\b.a b b a) m (\a.m)",
    15839270: r"m (\a\b.a (b a) b) m (\a.m)",
    15839306: r"m (\a.a (\b\c.c (\d.b))) m (\a.m)",
    16287438: r"m (\a\b.b a D) m I",
    17240161: r"m (\a.a (a (\b\c.a c b))) m",
    17253333: r"m (\a.a a (\b\c.a c b)) m",
    17285833: r"m (m (\a.a (\b\c.a c b))) m",
    17785375: r"m (\a.a (\b\c.a c b)) m m",
}
CASES = {named(r"\m."+body): k for k, body in BODIES.items()}
SWAPS = {named(r"\a.a (\b\c.a c b)"): "flip",
         named(r"\a.a (a (\b\c.a c b))"): "double-flip",
         named(r"\a.a a (\b\c.a c b)"): "square-flip"}
CLOCKED = {named(r"\m."+BODIES[k])[0][1]: k
           for k in (13772109, 13772494, 13772648, 13772760)}


def clock(t):
    if not app(t) or not homogeneous(t[0]):
        return None
    while app(t) and homogeneous(t[0]):
        t = t[1]
    return t


def family(t):
    """Match infinite families independently of size or rank."""
    if not lam(t):
        return
    u = t[0]
    # The swap proof survives pure numerical arguments on either side.
    while app(u):
        a, b = u
        if homogeneous(b):
            if (step := clock(a)) in SWAPS:
                return SWAPS[step]
            u = a
        elif homogeneous(a):
            u = b
        else:
            break
    u = t[0]
    if app(u) and clock(u[0]) == named("D") and u[1] in CLOCKED:
        return 'square-' + str(CLOCKED[u[1]])
    if app(u) and u[1] == named("I") and app(u[0]) and homogeneous(u[0][1]):
        if clock(u[0][0]) == named(r"\a\b.b a D"):
            return 'identity'


def prove(t):
    if family(t):
        return "below-L"
    k = CASES.get(t)
    if k == 15746927:
        return "below-D"  # also below P, via the potential argument
    if k in (13762637, 13774136):
        return "below-B"
    if k is not None:
        return "below-L"


def swap_return(n, p, k):
    """A B V_k collision followed to its next occurrence, report 608."""
    if n < 2 or p < 2 or k < 0:
        raise ValueError
    h = p-1
    i, j = h, k+n*h
    d = j-i
    assert d > 0
    # U_1 V_{d+1} -> V_{d+1} V_{d+np}
    i, j = d+1, d+n*p
    # strip i-1 pairs of swaps to V_1 V_{j-i+1}, then B V_{j-i}
    return j-i


def check():
    with (Path(__file__).parent / "results/round606/open37.csv").open() as f:
        rows = {int(r['rank']): r for r in csv.DictReader(f)}
    counts = Counter()
    for t, k in CASES.items():
        assert program(37, k) == rows[k]["program"] == blc.encode(t)
        counts[rows[k]["bound"]] += 1
        print(k, prove(t), family(t) or "lemma")
    assert set(CLOCKED.values()) == {13772109, 13772494, 13772648, 13772760}
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
