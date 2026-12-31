"""Three nonerasing updates and a four-period return. See report 622."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

UPDATES = {
    17238224: r"\x.x (\b.b (\c.c x b))",
    17240158: r"\x.x (x (\b\c.c x b))",
    17253330: r"\x.x x (\b\c.c x b)",
    17253353: r"\x.x x (\b.b (\c.b x))",
}
STEPS = {named(s): k for k, s in UPDATES.items()}


def source(k):
    return named(r"\m.m (" + UPDATES[k] + ") m")


def method(t):
    if not lam(t):
        return
    body = t[0]
    while app(body) and homogeneous(body[1]):
        head = body[0]
        if app(head) and homogeneous(head[0]):
            step = head[1]
            while app(step) and homogeneous(step[0]):
                step = step[1]
            if step in STEPS and (STEPS[step] != 17253353 or body == t[0]):
                return STEPS[step]
        body = head


def prove(t):
    if method(t):
        return "below-L"


def swaps(i, j, count):
    if not 0 <= count < min(i, j):
        raise ValueError
    i, j = i-count, j-count
    return (j, i) if count % 2 else (i, j)


def far(s):
    """17240158. Landing at J_1 J_2, then at the high power."""
    a = s*s
    assert swaps(2*a-1, 2*a, 2*a-2) == (1, 2)
    d = s*a-3-a
    assert d >= 4
    pair = swaps(a, s*a-3, a-1)
    assert pair == ((1, d+1) if s%2 else (d+1, 1))
    return pair


def near(s):
    """17253330. Stop before reaching the bottom."""
    q = a = s**s
    if s % 2:
        assert a*q+2-3 >= 2*q+5
        assert q*q-1 >= (a*q+1)//2
        stop = 5
    else:
        stop = 8
    pair = swaps(a, a-2, a-stop)
    assert pair == (stop, stop-2)
    return pair


def odd(s):
    """17238224. Residues of the two three-cycles and the final scan."""
    assert s >= 8 and s % 2
    # T N, R N, A, B on N/P/Q/H from the multiplication table.
    states = "NPQH"
    t, r, a, b = [dict(zip(states, row)) for row in
                  ("NNNN", "PNNN", "PNNN", "QNPP")]
    for h in range(s, 4*s+1, 2):
        def power(f, y):
            for _ in range(h):
                y = f[y]
            return y

        for y in states:
            assert power(a, y) == a[y]
            assert power(r, y) == r[y]
            assert power(t, y) == "N"
        assert power(b, "N") == "NQP"[h%3]
        assert power(b, "H") == "QPN"[h%3]
    if s % 3:
        for i in {1, s % 3}:
            # R(Z_i) Z_i = (Z_i U) Z_i.
            result = "QPN"[i]
            if result == "N":
                assert (i*s)%3 == 1
                result = "QPN"[(i*s)%3]
            assert result == "P"


def history(s):
    """Track only the depth and the residue in the four-period argument."""
    q = s**s
    if s%2:
        assert (3*q-2) % 2 == 1
        assert (3*q-1)//2 == 1+(3*q-3)//2
        return "reset"
    assert q % 4 == 0
    for p in (q, 2*q, 4*q):
        assert (3*p-2) % 4 == 2
        assert (4*p-3) % 4 == 1
        for r in (q, 4*q, q*q):
            assert (2*r+2*p-3) % 4 == 1
    return "power"


def check():
    path = Path(__file__).parent / "results/round620/open37.csv"
    with path.open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k in UPDATES:
        t = source(k)
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert method(t) == k and prove(t) == "below-L"
        print(k, blc.encode(t))
    for s in range(8, 151):
        far(s)
        near(s)
        history(s)
        if s % 2:
            odd(s)
    print("Both gaps and both residue cycles checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
