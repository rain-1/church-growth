"""Reproduce the 32-bit atlas from atlas.py --bits 32 --output tier32."""
from collections import Counter, defaultdict
import argparse
import csv
import gzip
from functools import lru_cache
import json
from multiprocessing import Pool
from pathlib import Path
import arithmetic
import atlas
import blc
import bounds
import domains
import gaps
import indices
import numerals as nu
import positive
import recoveries
import strata as s
import tail_flow

BASE = Path('tier32')
OUT = Path('results/32')
UNKNOWN = (s.Unknown, RecursionError)
SUCCESS = ('direct', 'cycle', 'reduction')
WIN = '00010101101000010110000110101010'


def profile(f):
    try:
        return s.profile(f)
    except UNKNOWN:
        return None


def baseline(row):
    b, d = row[:2]
    if d != 'total':
        return b, d, '', '', None
    f = blc.parse(b)
    rule, n = nu.strict(f, row[4:])
    if rule in SUCCESS:
        tag = 'A'
    else:
        tag = ('?' if rule == 'open' else '') + tail_tag(f)
    return b, tag, rule, n, profile(f)


def tail_tag(f):
    return {'yes':'E', 'no':'N', 'open':'U'}[nu.eventual(f)]


def prepare(pool):
    """Stream in enumeration order. Cache local law IDs and one BLC witness."""
    with (BASE/'atlas.csv').open() as src:
        reader = csv.reader(src)
        next(reader)
        for n in range(4, 33):
            ps = {}
            reps = []
            def rows():
                for f in blc.generate('bits', n):
                    row = next(reader)
                    assert row[0] == blc.encode(f)
                    yield row
            with (BASE/f'base{n}').open('w') as out:
                w = csv.writer(out, lineterminator='\n')
                for b, t, r, k, p in pool.imap(baseline, rows(), chunksize=250):
                    if p and p not in ps:
                        reps.append(b)
                        ps[p] = len(ps)+1
                    w.writerow((b,t,r,k,ps.get(p,0)))
            (BASE/f'reps{n}').write_text(''.join(b+'\n' for b in reps))
        assert next(reader, None) is None


def point(f, i):
    v = atlas.point(f, i)
    if v != '?':
        return v
    if tail_flow.find((f, atlas.numeral(i)), depth=3):
        return 'D'
    return '?'


def domain(f):
    d = domains.cutoff(f)
    if d:
        k, method = d
        if all(type(atlas.point(f, i)) == int for i in range(k)):
            return 'finite', str(k), method, None
    if gaps.recovery(f):
        return 'cofinite', '0', 'switch', atlas.I
    g = (recoveries.nonzero(f[0]),) if s.lam(f) else f
    if positive.search(g) or nu.proof(g, 2) and type(point(g, 1)) == int:
        zero = point(f, 0)
        if zero == 'D':
            return 'cofinite', '0', 'positive', g
        if type(zero) == int:
            return 'total', '', 'positive', g
    for i in range(8):
        v = point(f, i)
        if type(v) == int:
            continue
        if v == 'D' and tail_flow.find((f, tail_flow.tail_input(i)), depth=4, budget=2500):
            return 'finite', str(i), 'tail-flow', None
        break
    # A formula or numeral proof supplies normalization from 8 onward.
    if profile(g) or nu.proof(g, 8):
        first = [point(f, i) for i in range(8)]
        if '?' not in first:
            misses = ' '.join(str(i) for i,x in enumerate(first) if x == 'D')
            return 'cofinite' if misses else 'total', misses, 'symbolic', g
    return 'open', '', '', g


def resolve(b):
    f = blc.parse(b)
    d, k, method, g = domain(f)
    if d == 'finite':
        return d, k, method, 'N', 'cutoff', k, None
    if d == 'cofinite':
        return d, k, method, tail_tag(g), 'hole', k.split()[0], profile(g)
    r, i = nu.strict(f)
    if r in SUCCESS:
        return 'total', '', method or r, 'A', r, i, profile(f)
    if r == 'open':
        p = arithmetic.family(f)
        if p and all(nu.concrete(f, j) is True for j in (0, 1)):
            return 'total', '', p[0], 'A', p[0], 2, profile(f)
        q = arithmetic.failure(f)
        if q:
            assert all(nu.concrete(f,j) is True for j in (0,1))
            return 'total', '', q[1], 'N', q[1], q[0], profile(f)
        for j in range(6):
            if point(f,j) == 'D':
                r, i = 'point', j
                break
        else:
            raise ValueError(('no strict certificate', b))
    tag = tail_tag(g) if d == 'total' else 'U'
    return d, k, method, tag, r, i, profile(g) if d == 'total' else None


def index_proof(b, placed):
    """When the score is known use the affine conversion. Check other recurrences."""
    if placed:
        return ''
    f = blc.parse(b)
    try:
        expr = indices.extract(f)
    except UNKNOWN:
        schema = arithmetic.family(f)
        if schema is None:
            raise ValueError(('index', b))
        return schema
    return bounds.bound(expr), indices.render(expr)


def csvfile(file, header):
    w = csv.writer(file, lineterminator='\n')
    w.writerow(header.split())
    return w


def records(n):
    with (BASE/f'base{n}').open() as src:
        yield from csv.reader(src)


def build():
    OUT.mkdir(exist_ok=True, parents=True)
    local = {}
    corrections = {}
    sizes = range(4, 33)
    counts = Counter()
    shortest = {}
    for n in sizes:
        lookup = [None]+[s.profile(blc.parse(b)) for b in (BASE/f'reps{n}').read_text().splitlines()]
        local[n] = lookup
        for b,t,r,k,i in records(n):
            p = lookup[int(i)]
            if t not in ('A','N','E','U'):
                corrections[b] = resolve(b)
                p = corrections[b][-1]
            if p:
                counts[p] += 1
                shortest.setdefault(p,b)
        print('resolved', n, len(corrections), flush=True)
    forms, vs, blocks = s.order(counts)
    h = s.layers(vs)
    programs = sorted(counts,key=lambda p:(h[p],vs[p]))
    ids = {p:i for i,p in enumerate(programs,1)}
    with (OUT/'laws.csv').open('w') as out:
        w = csvfile(out,'law block layer family period members shortest branch_ranks formulas')
        for p,i in ids.items():
            ranks = [v+1 for v in vs[p][:len(p)]]
            w.writerow([i,blocks[p],h[p],s.kind(p),len(p),counts[p],shortest[p],
                        ' '.join(map(str,ranks)),' ; '.join(map(s.render,p))])
    with (OUT/'branches.csv').open('w') as out:
        w = csvfile(out,'rank formula')
        w.writerows(enumerate(map(s.render,forms),1))
    print(len(programs),len(forms),max(blocks.values()),max(h.values()),s.render(forms[-1]))
    assert s.render(forms[-1]) == '5*g2 + 8'
    export(local, corrections, ids)


def export(local, corrections, ids):
    import io
    stats = Counter()
    wins = []
    with ((OUT/'programs.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw, mode='wb', mtime=0, compresslevel=5) as buffer,
          io.TextIOWrapper(buffer) as out, (OUT/'indices.csv').open('w') as extra,
          (OUT/'frontier.csv').open('w') as opened, (OUT/'domains.csv').open('w') as dom,
          (OUT/'summary.csv').open('w') as summary):
        ledger = csvfile(out,'program domain always eventually rule input law')
        rec = csvfile(extra,'program bound_or_schema index_from_two')
        front = csvfile(opened,'program strict_rule witness')
        domainlog = csvfile(dom,'program domain cutoff_or_holes method')
        keys = 'total finite cofinite open always eventual_only infinitely_many_failures tail_open ranked extra_indices'.split()
        summ = csvfile(summary,'bits programs '+' '.join(keys))
        for n in range(4,33):
            c = Counter()
            for b,t,r,k,i in records(n):
                d, p = 'total', local[n][int(i)]
                if b in corrections:
                    d, x, method, t, r, k, p = corrections[b]
                    domainlog.writerow((b,d,x,method))
                c[d] += 1
                c[dict(A='always',E='eventual_only',N='infinitely_many_failures',U='tail_open')[t]] += 1
                if d == 'open':
                    front.writerow((b,r,k))
                if p:
                    c['ranked'] += 1
                if t == 'A' and not p:
                    rule, expr = index_proof(b,False)
                    c['extra_indices'] += 1
                    rec.writerow((b,rule,expr))
                    if rule == 'winner':
                        wins.append(b)
                if t != 'A':
                    assert 0 <= int(k) <= 5, (b,k)
                ledger.writerow([b,d,'yes' if t=='A' else 'no',
                                 {'A':'yes','E':'yes','N':'no','U':'open'}[t],r,k,ids.get(p,'')])
            total = blc.count('bits',n)
            assert sum(c[k] for k in keys[:4]) == total == sum(c[k] for k in keys[4:8])
            summ.writerow([n,total,*[c[k] for k in keys]])
            stats.update(c)
        summ.writerow(['all',sum(stats[k] for k in keys[:4]),*[stats[k] for k in keys]])
    print(stats, wins)
    assert wins == [WIN]


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--reuse',action='store_true',help='reuse prepared per-size rows')
    args = cli.parse_args()
    if not args.reuse:
        with Pool(8) as pool:
            prepare(pool)
    build()
