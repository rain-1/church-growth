"""Closed Church hydras through 86 bits. See reports 375–378.

python3 short_hydras.py --output results
Paths are read outwards from the single distinguished leaf. The census
counts source trees, including beta-equivalent ones. Never evaluates a
giant numeral, nor takes a timeout to mean divergence.
"""
import argparse
import csv
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path

import blc
from hydra_trade import Direct, compare
from hydra_programs import operator, recognize


def numeral(n):
    body = 0
    for _ in range(n):
        body = 1, body
    return ((body,),)


@cache
def pure(size):
    if size == 1:
        return (0,)
    return tuple((a, b) for i in range(1, size)
                 for a in pure(i) for b in pure(size-i))


def paths(m):
    """Every one-hole application tree with m other leaves, uniquely."""
    if not m:
        yield ()
    for k in range(1, m+1):
        for tree in pure(k):
            for rest in paths(m-k):
                yield (('L', tree),) + rest
                yield (('R', tree),) + rest


def apply(t, path):
    for side, s in path:
        t = (s, t) if side == 'L' else (t, s)
    return t


def pretty(t):
    if t == 0:
        return 'm'
    return '(' + pretty(t[0]) + ' ' + pretty(t[1]) + ')'


def spell(path, name):
    for side, s in path:
        if side == 'L':
            name = '(' + pretty(s) + ' ' + name + ')'
        else:
            name = '(' + name + ' ' + pretty(s) + ')'
    return name


def capped(t, n, cap):
    """min(cap, Church index). Positive inputs at least two."""
    if t == 0:
        return min(n, cap)
    # Once the exponent reaches ceil(log2 cap), even base 2 suffices.
    a = capped(t[0], n, cap)
    if a >= (cap-1).bit_length():
        return cap
    return min(cap, capped(t[1], n, cap)**a)


def split(path, n, cap=65537):
    h = 1
    for i, (side, t) in enumerate(path):
        if side == 'R':
            return h, path[i:]
        h = min(cap, h * capped(t, n, cap))
    return h, ()


def parse_source(bits, op, n):
    """Recover the marked path from literal BLC, independent of generation."""
    body, seed = blc.parse(bits)
    if seed != numeral(n) or len(body) != 1:
        raise ValueError('bad closure')

    def visit(t):
        if t == op:
            return ()
        if t == 0:
            return None
        if not isinstance(t, tuple) or len(t) != 2:
            raise ValueError('unexpected leaf')
        a, b = map(visit, t)
        if a is not None and b is not None:
            raise ValueError('two operators')
        if a is not None:
            return a + (('R', t[1]),)
        if b is not None:
            return b + (('L', t[0]),)
        return None

    path = visit(body[0])
    if path is None:
        raise ValueError('missing operator')
    return path


def route(d, c, n, kind, path, h):
    """Relation of a saturated source to the 83-bit twins, reports 376–378.

    Limited to this grammar and budget. Any new exceptional shape must
    be justified before the coverage claim can be extended.
    """
    if d == 2:
        return 'below', 'words'
    if d == 4 and c == 1:
        return 'below', 'four'
    if d == 3 and c == 1:
        return 'below', 'feedback' if kind == 'feedback' else 'typed'
    if d == 3 and kind == 'hydra':
        if h == 1:
            return 'below', 'typed'
        _, tail = split(path, n)
        if tail == (('R', 0),)*4 and h < 65537:
            order = compare(Direct(c, h, n), Direct(2, 4, 2))
            if order is None:
                return 'open', 'direct'
            if order == 0:
                return 'equal', 'flat-clock'
            if order < 0:
                if c == 3:
                    return 'below', 'cross'
                return 'below', 'linear' if h == n == 2 else 'flat-trade'
            raise AssertionError('new larger source')
        if c == 2 and n == h == 2:
            if all(t == 0 for _, t in path):
                word = ''.join(side for side, _ in path)
                return 'below', {
                    'LRLRRR': 'flat-first',
                    'LRRLRR': 'flat-second',
                    'LRRRLR': 'pair',
                    'LRRRRL': 'outer',
                    'LRRRRR': 'extra',
                }[word]
            if [s for s, _ in path] == list('LRRRR'):
                return 'below', ('seed', 'slot-1', 'slot-2', 'slot-3')[
                    next(i for i, (_, t) in enumerate(path[1:]) if t != 0)]
    if (d, c, n, kind, path) == (3, 2, 2, 'feedback', (('R', 0),)):
        return 'below', 'linear'
    raise AssertionError((d, c, n, kind, path, h))


def rows(limit):
    """Count all paths by budget, retaining the numerical core at d >= 3."""
    for d in range(2, limit):
        if len(blc.encode(operator(d, 1))) + 20 > limit:
            break
        for c in range(1, limit):
            H = operator(d, c)
            cost = len(blc.encode(H))
            if cost + 20 > limit:
                break
            # One marked H, or one marked unary diagonal P used for feedback.
            P = (apply(H, (('L', 0),) + (('R', 0),)*(d+1)),)
            for kind, op, required in [('hydra', H, d+1), ('feedback', P, 1)]:
                for n in range(2, limit):
                    overhead = 4 + len(blc.encode(numeral(n))) + len(blc.encode(op))
                    if overhead > limit:
                        break
                    for m in range(1 if kind == 'feedback' else 0, (limit-overhead)//4 + 1):
                        counts = Counter()
                        for path in paths(m):
                            h, tail = split(path, n)
                            nr = sum(s == 'R' for s, _ in path)
                            status = 'short' if nr < required else 'numeral'
                            if status == 'numeral' and c > 1 and c < d-1:
                                raise AssertionError('outside proved total region')
                            if kind == 'feedback' and not tail:
                                status = 'unapplied'
                            counts[status] += 1
                            if status != 'numeral':
                                continue
                            relation, tag = route(d, c, n, kind, path, h)
                            counts[relation] += 1
                            if d < 3:
                                continue
                            term = (apply(op, path),), numeral(n)
                            bits = blc.encode(term)
                            if len(bits) != overhead+4*m or parse_source(bits, op, n) != path:
                                raise AssertionError('source replay failed')
                            if kind == 'hydra':
                                test = recognize(term[0])
                                if not test or not test.numerical_tail:
                                    raise AssertionError('classification mismatch')
                            direct = tail == (('R', 0),)*required
                            yield 'source', dict(bits=len(bits), kind=kind, d=d, c=c, n=n,
                                iterations=str(h) if h < 65537 else '>=65537',
                                shape='direct' if direct else 'mixed', vs83=relation, proof=tag,
                                body=spell(path, 'H' if kind == 'hydra' else 'P'), blc=bits)
                        total = comb(2*m, m)
                        if (counts['numeral'] + counts['unapplied'] + counts['short'] != total
                                or counts['numeral'] != comb(2*m, m+required)
                                or sum(counts[k] for k in ('below', 'equal', 'open')) != counts['numeral']):
                            raise AssertionError('incomplete path census')
                        yield 'count', dict(bits=overhead+4*m, kind=kind, d=d, c=c, n=n,
                            leaves=m, total=total, **{k: counts[k] for k in
                            ('numeral', 'short', 'unapplied', 'below', 'equal', 'open')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=86, choices=range(72, 87))
    parser.add_argument('--output', type=Path, required=True)
    opt = parser.parse_args()
    out = {'count': [], 'source': []}
    for key, r in rows(opt.bits):
        out[key].append(r)
    opt.output.mkdir(parents=True, exist_ok=True)
    for k, table in out.items():
        table.sort(key=lambda r: (r['bits'], r['kind'], r['d'], r['c'], r['n'], r.get('blc', '')))
        with (opt.output / f'short-hydras-{k}.csv').open('w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=table[0], lineterminator='\n')
            w.writeheader()
            w.writerows(table)
    print('d>=3 numerical sources:', len(out['source']))
    for d, kind in sorted({(r['d'], r['kind']) for r in out['count']}):
        selected = [r for r in out['count'] if r['d'] == d and r['kind'] == kind]
        print(d, kind, {k: sum(r[k] for r in selected)
                         for k in ('total', 'numeral', 'short', 'unapplied', 'below', 'equal', 'open')})


if __name__ == '__main__':
    main()
