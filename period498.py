"""Replay note 498. Optional discovery reads observer CSV for the 38-bit set."""

import argparse
import csv
from math import lcm
import subprocess
from pathlib import Path

from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import named
from ranges import program
from shortlist35 import nf

RANK = 29354020
RUNTIME = named(r"\m.m (\a.a m (\b.b (m (\x\y.x) (\c.m))) m) m")
BITS = "000101100001010110110000110010111100000110001111011010"


def fixed(d):
    assert d >= 1
    return named(r"\m.m (\a.a (\b.b (" + r"\c." * d + r"m))) (\a.m)")


def score(d, n):
    assert d >= 1 and n >= 0
    p = 2 + (d-n) % (d+1)
    return n if (n-1) % p == 0 else None


def transition(n,x):
    a,b = divmod((-pow(n,x,n+2)) % (n+2),3)
    return a + (1,3,2)[b], bool(b)


def walk(n):
    assert n >= 0
    if n < 2:
        return 0 if n == 0 else None
    x = r = n
    while r > 0:
        cost,b = transition(n,x)
        r -= cost
        x = n if not b else n**n
    return x if not r else None


def runtime(n):
    """Collapse all triples using at most two modular powers."""
    assert n >= 0
    if n < 2:
        return 0 if n == 0 else None
    c, high = transition(n,n)
    if not high:
        return n if n % c == 0 else None
    z = n**n
    d, high = transition(n,z)
    if high:
        return z if n >= c and (n-c) % d == 0 else None
    return {0:n, c:z}.get(n % (c+d))


def counterexample(h, start=1):
    """Construct two inputs at least start, congruent mod h, with opposite hits.

    The proof in the report uses Euler's totient. Here we may replace it by
    the actual multiplicative order of two, found by a finite succession.
    """
    assert h >= 1 and start >= 0

    def order(m):
        j, a = 1, 2 % m
        while a != 1 % m:
            j, a = j+1, 2*a % m
        return j

    H = h // (h & -h)
    u = 1 + 2*order(H)
    t = 2**u-1
    step = order(u)
    k = step
    while k < max(h.bit_length(), (start+2).bit_length(), u+2) or (t-2-k) % u % 2:
        k += step
    return 2**k-2, t*2**k-2


def exact(t, n):
    try:
        v = output(t, n, limit=1_000_000)
        return v if type(v) is int else None
    except ValueError:
        return None


def finite_period(p):
    # Positive answer / miss / unobserved, with conflicting positions forbidden.
    return next(k for k in range(1, len(p)+1)
                if all(a == b or a is None or b is None for a,b in zip(p,p[k:])))


def audit(first_pass):
    selected, eligible = [], 0
    with open(first_pass) as f:
        last = -1
        for num, (rank,*v) in enumerate(csv.reader(f), 1):
            rank = int(rank)
            assert rank > last and len(v) == 33
            last = rank
            tail = [None if x.startswith("?") else x.isdigit() for x in v[7:]]
            if tail.count(True) < 8:
                continue
            eligible += 1
            if finite_period(tail) > 6:
                selected.append(rank)
    assert (num,eligible,len(selected)) == (228349,6655,7)
    print("screened, eligible, selected", num, eligible, len(selected))

    exe = Path("work/observe498")
    subprocess.run(["g++", "-std=c++17", "-O3", "observe498.cpp", "-o", exe], check=True)
    s = subprocess.run([exe, "38", "160", "500000"], capture_output=True, check=True,
                       text=True, input="".join(f"{r}\n" for r in selected))
    periods = []
    for r, line in zip(selected, s.stdout.splitlines(), strict=True):
        k, *v = line.split(",")
        assert int(k) == r and len(v) == 161 and "?" not in line
        if r == RANK:
            assert [int(x) if x.isdigit() else None for x in v] == [score(3,n) for n in range(161)]
        p = finite_period([x.isdigit() for x in v[25:]])
        periods.append(p)
        print(r, p)
    assert periods == [2,60,3,2,12,12,3] and selected[1] == RANK


def check():
    assert blc.encode(fixed(3)) == program(38,RANK)
    for d in range(1,9):
        term = fixed(d)
        assert len(blc.encode(term)) == 3*d+29
        for n in range(61):
            assert exact(term,n) == score(d,n), (d,n)
        period = lcm(*range(2,d+3))
        # Two complete periods suffice to refute every smaller period.
        domain = [score(d,n) is not None for n in range(1,2*period+1)]
        assert finite_period(domain) == period
        print("d, bits, period",d,3*d+29,period)
    assert blc.encode(RUNTIME) == BITS and len(BITS) == 54
    for n in range(4):
        assert exact(RUNTIME,n) == runtime(n)
    # Check the two ingredients of one transition separately. Use V built
    # by the actual source and a fresh input x that need not equal n.
    head = named(r"\m.\x.x m (\b.b (m (\u\v.u) (\c.m))) m")
    for n in range(2,7):
        for x in (1,2,3):
            s = (-pow(n,x,n+2)) % (n+2)
            result = numeral(n)
            for _ in range(s):
                result = (result,)
            assert nf(((head,numeral(n)),numeral(x))) == result, (n,x)
    assert [runtime(n) for n in range(2,11)] == [2,None,256,None,6,None,8**8,9,None]
    for n in range(120):
        assert walk(n) == runtime(n)
    for k in range(2,13):
        n = 2**k-2
        assert runtime(n) == n
    for b in (1,2):
        n = 2**(2**(2**b))
        assert runtime(n) == n**n
    for h in range(1,51):
        m,n = counterexample(h,100)
        assert m >= 100 and (n-m) % h == 0
        assert (-pow(m,m,m+2)) % (m+2) == 0
        s = (-pow(n,n,n+2)) % (n+2)
        assert s % 3 == 0 and n % (1+s//3) != 0
    print("runtime", BITS)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", help="CSV emitted by observe498 38 32 2200")
    args = parser.parse_args()
    check()
    if args.audit:
        audit(args.audit)
