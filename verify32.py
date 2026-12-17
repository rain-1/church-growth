"""Corroborate the atlas against concrete reductions. Budgets are inconclusive."""
import csv
import gzip
from collections import Counter
from multiprocessing import Pool

import atlas
import blc
import indices
import numerals
import strata as s
from census32 import OUT
from verify_growth import sample


def programs():
    with gzip.open(OUT/'programs.csv.gz','rt') as src:
        reader = csv.reader(src)
        next(reader)
        yield from reader


def shapes(b):
    f = blc.parse(b)
    for_n = [numerals.concrete(f, i, 700) for i in range(5)]
    if False in for_n:
        raise ValueError(b)
    return for_n


def sizes(counts):
    with (OUT/'laws.csv').open() as src:
        ps = {r['law']:s.profile(blc.parse(r['shortest'])) for r in csv.DictReader(src)}
    for b,d,t,e,r,k,i in programs():
        if not i or len(b)<30:
            continue
        p = ps[i]
        try:
            v = s.evaluate(p[8%len(p)],8)
        except s.Unknown:
            counts['symbolic'] += 1
            continue
        yield b,8,v


def small_indices():
    counts = Counter()
    with (OUT/'indices.csv').open() as src:
        for row in csv.DictReader(src):
            if not row['bound_or_schema'].startswith(('degree','winner')):
                continue
            b = row['program']
            f = blc.parse(b)
            expr = indices.extract(f)
            for j in (2,3,4):
                try:
                    val = indices.evaluate(expr,j)
                except indices.Unknown:
                    counts['symbolic'] += 1
                    continue
                a = atlas.point(f,j,900)
                if a == '?':
                    counts['budget'] += 1
                    continue
                if 5*val+6 != a:
                    raise ValueError((b,j))
                counts['match'] += 1
    return counts


if __name__ == '__main__':
    print('Arithmetic', small_indices(), flush=True)
    with Pool(8) as pool:
        c = Counter()
        for a in pool.imap(shapes,(r[0] for r in programs() if r[2]=='yes'),chunksize=400):
            c.update(a)
        print('Shapes',c,flush=True)
        c = Counter()
        for tag in pool.imap(sample,sizes(c),chunksize=128):
            c[tag] += 1
        print('Scores',c)
