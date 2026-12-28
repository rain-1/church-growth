"""Report 397. Finite tests for the exact 49-bit search with Church numerals."""

from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

import literal49 as base
from verify_61 import app, encode, parse, require

ROOT = Path(__file__).resolve().parent


def church(n):
    v = 1
    for _ in range(n):
        v = 2, v
    return ((v,),)


NUMERALS = {church(i): i for i in range(2, 9)}


def num(v):
    return isinstance(v, int)


def small(n):
    return n if n <= 8 else 9 + (n-9) % 4


class Actions(base.Actions):
    """Integer labels 2..8 are exact. 9..12 record a lower bound and residue mod 4."""

    def normal(self, a):
        if num(a):
            self.pay()
        else:
            super().normal(a)

    def evaluate(self, t, env):
        if t in NUMERALS:
            self.pay()
            return NUMERALS[t]
        return super().evaluate(t, env)

    def call(self, f, a):
        if num(f):
            self.pay()
            if num(a):
                # Using the least representatives computes the correct residue.
                return small(a**f)
            if a[0] == "I":
                return "I", a[1], small(f * a[2])
            return "I", a, f
        if f[0] != "I":
            return super().call(f, a)
        self.pay()
        _, g, n = f
        if not num(g) and g[0] == "L":
            u, r = g[1], 0
            while isinstance(u, tuple) and len(u) == 1:
                u, r = u[0], r + 1
            if r and u == r + 1:
                return "P", a, n * r
        states = [a]
        for i in range(1, n + 1):
            states.append(self.call(g, states[-1]))
            if n > 8:
                for period in (1, 2, 4):
                    if i >= period and states[i-period] == states[i]:
                        return states[i-period + (n-i) % period]
        if n <= 8:
            return states[n]
        raise base.Cap


def bounded(t):
    m = Actions()
    try:
        m.normal(m.evaluate(t, ()))
        return 2000 - m.budget
    except (base.Cap, RecursionError):
        return 0


def solve(t):
    for shrink in (True, False):
        machine = base.Reductions()
        u = t
        for i in range(8):
            if base.size(u) > 400:
                break
            c = bounded(u)
            if c:
                return ("bounded" if not i else "shrink" if shrink else "parallel"), c
            try:
                v = machine.develop(u, shrink)
            except (base.Cap, RecursionError):
                break
            if v == u:
                break
            u = v
    return "open", 0


def zero(t):
    return t-1 if num(t) else tuple(map(zero, t))


T = church(3)
D = ((1, 1),)
W = (((2, 2),),)
F = ((2, (2,)),)


def strict(p):
    """Recognize the generators in the one-extra-argument lemma of report 397."""
    if num(p) or len(p) != 1:
        return False
    if p == (app(1, app(1, (T,), 1)),):
        return True

    def label(t):
        if t == 1:
            return 'P'
        if t == T:
            return 'N'
        if num(t) or len(t) == 1:
            return None
        f, a = map(label, t)
        if not (f and a):
            return None
        if 'D' in (f, a) or f == a == 'P':
            return 'D'
        return a  # P N, N N or N P

    h = p[0]
    while not num(h) and len(h) == 2:
        h = h[0]
    return h == 1 and label(p[0]) == 'D'


def final(t, trees, Limit):
    u = t
    while not num(u) and len(u) == 1:
        u = u[0]
    if not num(u) and len(u) == 2 and strict(u[1]) and u[0] in (
            D, W, (app(1, (1, 1)),), (app(1, 1, 1),)):
        return 'strict', ''
    if t == (D, ((app(1, app(2, app(T, 2))),),)):
        return 'stream', ''
    if t == (D, ((app(2, T, 2, 1),),)):
        return 'doubling', '(3^27+61)*2^(3^27-1)-23'
    if t in (app((app(1, 1, 1),), T, W), ((app(1, 1, 1, W),), T)):
        return 'stable', 12
    if t in (((app(1, app(1, (1, T), 1)),), D), ((app(1, (1, T), 1, 1),), D)):
        return 'diagonal', ''
    if t == ((app(1, (1, 1), F),), T):
        return 'padding', 3*27**3 + 4
    try:
        return 'shared', trees(zero(t), limit=15000).bits
    except (Limit, RecursionError):
        return 'open', ''


def main(tmp, lambweh):
    sys.path.insert(0, str(lambweh.resolve()))
    from normal_size import Limit, trees
    exe, search, refine = tmp / 'scan', tmp / 'lazy', tmp / 'refine'
    for src, dst in [(ROOT / 'runtime49_enum.cpp', exe), (lambweh / 'lazy_flow.cc', search),
                     (ROOT / 'literal49.cpp', refine)]:
        subprocess.run(['g++', '-std=c++17', '-O3', src, '-o', dst], check=True)

    raw = subprocess.run([exe], capture_output=True, check=True, text=True)
    rows = [list(map(int, line.split())) for line in raw.stderr.splitlines()]
    require([r[0] for r in rows] == list(range(3, 9)), 'indices')
    for m, n, accepted, hard, top in rows:
        print('index, marked, distinct, cutoffs, max direct bits', m, n,
              accepted, hard, top, file=sys.stderr, flush=True)
        require(n == base.marked(49-(5*m+6), 0, 1), 'marked count')
        require(n - accepted == int(m in (3, 4)), 'duplicate marks')

    pairs = [line.split() for line in raw.stdout.splitlines()]
    sources = [b for _, b in pairs]
    require(len(sources) == len(set(sources)) == sum(r[3] for r in rows), 'cutoffs')
    for m, b in pairs:
        require(len(b) == 49 and encode(parse(b)) == b, 'round trip')

    pending = base.flow(search, sources, 3000, (2, 3, 4))
    answers = {b: ('flow', '') for b in set(sources)-set(pending)}
    for b, (length,) in base.batch([refine, 'refine'], pending):
        if int(length) >= 0:
            answers[b] = 'direct', int(length)
        else:
            status, cost = solve(parse(b))
            answers[b] = final(parse(b), trees, Limit) if not cost else (status, '')
    print(Counter(v[0] for v in answers.values()), file=sys.stderr)
    print('blc', 'leftmost_index', 'method', 'exact_bits_if_available', sep='\t')
    for m, b in pairs:
        method, bits = answers[b]
        print(b, m, method, bits or '-', sep='\t')
    require(all(v[0] != 'open' for v in answers.values()), 'remaining open cases')


if __name__ == '__main__':
    sys.setrecursionlimit(4000)
    require(len(sys.argv) == 2, 'pass the Lambweh directory')
    with tempfile.TemporaryDirectory() as work:
        main(Path(work), Path(sys.argv[1]))
