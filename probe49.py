"""Report 406. Counterfactual feedback tests on the public Lambweh census.

Run python3 -BO probe49.py ../lambweh > /tmp/probe49.tsv
"""
from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

import literal49 as base
from verify_61 import app, encode, parse, require

ROOT = Path(__file__).resolve().parent
DIGEST = '9fa17eb7ac32ac7f0ed4a08fc356720b37ba410285aea15ff9a68905e4ad105d'
POLICIES = [
    (3000, (2, 3, 4)),
    (7300, (1, 11, 5, 13, 22, 6)),
    (14000, (7, 9, 15, 17, 23, 24, 31, 32, 34)),
    (30000, (2, 3, 4, 5, 6, 9, 13, 15, 32, 34)),
    (75000, (1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 22, 23, 24, 31, 32, 34)),
]


def report(*args):
    print(*args, file=sys.stderr, flush=True)


def zero(t):
    return t-1 if type(t) == int else tuple(map(zero, t))


def index(s):
    if s.startswith('0000') and s.endswith('10') and s[4:-2] == '01110' * ((len(s)-6)//5):
        return (len(s)-6)//5
    return -1


def saturated(t):
    # A non-erasing body H H H plus an unused outer binder. See 406.
    square = (app(3, (3, 1)),)
    h = ((app(1, app(2, 1, square)),),)
    return t == (((app(1, 1, 1),), h),)


def closure_at(b, offset):
    """Rebuild the six featured closures independently of the C++ heap."""
    t, env, stack, base_depth = parse(b), (), [], 0
    for _ in range(offset):
        if t == 0:
            t, env = stack.pop()
            base_depth = len(stack)
        elif type(t) == int:
            t, env = env[t-1]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        else:
            arg = stack.pop() if len(stack) > base_depth else (0, ())
            t, env = t[0], (arg,) + env

    def expand(v, e, depth=0):
        if type(v) == int:
            require(v > 0, 'expected closed closure')
            if v <= depth:
                return v
            return expand(*e[v-depth-1])
        return tuple(expand(a, e, depth + (len(v) == 1)) for a in v)

    require(len(t) == 1, 'expected binder')
    return expand(t, env)


def witness(r, display):
    # Check all three observed actions by direct beta substitution under a
    # fresh g binder, including tree equality, with no rigid-symbol shortcut.
    from normal_size import trees
    f = closure_at(r[0], int(r[11]))
    if display:
        report('closure', display, base.shown(f))
    for n in range(2, 5):
        numeral = parse('0000' + '01110'*n + '10')
        source = app(f, 1, numeral) if r[2] == 'gn' else app(f, numeral, 1)
        expected = parse(r[n+5])
        for _ in range(int(r[n+2])):
            expected = (1, expected)
        _, actual = trees(zero((source,)), witness_bits=4096)
        require(actual == zero((expected,)), 'counterfactual readback')


def classify(programs, search):
    from normal_size import Limit, trees
    result = {}
    pending = sorted(programs)
    for cap, policies in POLICIES:
        if cap == 30000:
            for b in pending:
                try:
                    direct = trees(zero(parse(b)), limit=20000)
                except (Limit, RecursionError):
                    continue
                result[b] = 'shared', direct.bits
            pending = [b for b in pending if b not in result]
            report('after shared', len(pending))
        survivors = base.flow(search, pending, cap, policies)
        for b in set(pending) - set(survivors):
            result[b] = f'flow_{cap}', '-'
        pending = survivors
        report('after flow', cap, len(pending))
    for b in pending:
        result[b] = ('saturation' if saturated(parse(b)) else 'open', '-')
    report(Counter(tag for tag, _ in result.values()))
    return result


def census(tmp, lambweh):
    sys.path.insert(0, str(lambweh.resolve()))
    probe, search = tmp / 'probe', tmp / 'flow'
    for src, dst in [(ROOT / 'probe49.cpp', probe), (lambweh / 'lazy_flow.cc', search)]:
        subprocess.run(['g++', '-std=c++17', '-O3', src, '-o', dst], check=True)

    raw = gzip.decompress((lambweh / 'results/sweep/remaining49.csv.gz').read_bytes())
    require(sha256(raw).hexdigest() == DIGEST, 'wrong input census')
    proc = subprocess.run([probe], input=raw, stdout=subprocess.PIPE, check=True)
    records = list(csv.reader(proc.stdout.decode().splitlines(), delimiter='\t'))[1:]
    report('all increasing signatures / sources', len(records), len({r[0] for r in records}))
    selected = defaultdict(list)
    fixed, numeric, closed, control, fresh = (set() for _ in range(5))
    for r in records:
        b, literal, order, depth, *rest = r
        if literal == '0':
            fresh.add(b)
        if depth != '0':
            continue
        seeds = r[7:10]
        if any(set(s)-set('01') for s in seeds):
            continue
        same = len(set(seeds)) == 1
        ns = tuple(map(index, seeds))
        if same and ns[0] >= 1:
            control.add(b)
        if literal != '0':
            continue
        closed.add(b)
        if same:
            fixed.add(b)
        if min(ns) >= 0:
            numeric.add(b)
        if same or min(ns) >= 0:
            for s in seeds:
                require(encode(parse(s)) == s, 'closed seed')
            selected[b].append(r)
    require(control and base.MELO in control and not control.intersection(fresh),
            'positive fixed numeral control')
    with (ROOT / 'results/runtime49.tsv').open() as source:
        old = {r['blc'] for r in csv.DictReader(source, delimiter='\t')}
    report('no literal / closed / fixed / numeric / overlap', len(fresh), len(closed),
           len(fixed), len(numeric), len(fixed & numeric))
    report('fixed positive numerical seed (all inputs)', len(control))
    report('selected / overlap with 397', len(selected), len(old.intersection(selected)))
    report('numerical seed profiles', Counter(tuple(map(index, r[7:10])) for b in numeric
                                              for r in selected[b] if index(r[7]) >= 0))
    result = classify(selected, search)
    print('row', 'blc', 'seed_kind', 'order', 'calls_2_3_4', 'seed_blc_or_indices',
          'hits', 'first_step', 'qualifying_signatures', 'method', 'exact_bits_if_shared', sep='\t')
    for j, b in enumerate(sorted(selected), 1):
        # Prefer the largest count at four. Break ties by frequency, then earliest hit.
        r = max(selected[b], key=lambda v: (int(v[6]), int(v[10]), -int(v[11])))
        if j in (34, 59, 70, 71, 114, 183):
            witness(r, j)
        fmt = 'both' if b in fixed & numeric else ('fixed' if b in fixed else 'numerical')
        seed = r[7] if len(set(r[7:10])) == 1 else ','.join(str(index(s)) for s in r[7:10])
        print(j, b, fmt, r[2], ','.join(r[4:7]), seed, *r[10:12], len(selected[b]),
              *result[b], sep='\t')


if __name__ == '__main__':
    sys.setrecursionlimit(5000)
    require(len(sys.argv) == 2, 'pass the Lambweh directory')
    with tempfile.TemporaryDirectory() as work:
        census(Path(work), Path(sys.argv[1]))
