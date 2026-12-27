"""Replay the first two 33-bit tests at exactly 34 bits. Report 293."""
import argparse
from collections import Counter
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path

import blc
import partial29 as p
import partial33
from screen33 import decide
from tier35 import simplify

OUT = Path('results/partial34')
ARCHIVE = Path('results/34/strict.csv.gz')


def batch(rows):
    counts = Counter()
    residual = []
    for b, strict in rows:
        f = blc.parse(b)
        if blc.encode(f) != b:
            raise ValueError(b)
        if strict == 'yes':
            counts['strict'] += 1
            continue
        if p.nu.classify((f, p.N)) == p.nu.BAD:
            counts['direct'] += 1
            continue
        g = simplify(f)
        method = decide(g)
        counts[method] += 1
        if method == 'open':
            v, why = partial33.prove(f)
            residual.append((b, v, why, blc.encode(g), p.display(f)))
    return counts, residual


def batches():
    seen = set()
    rows = []
    with gzip.open(ARCHIVE, 'rt') as src:
        for r in csv.DictReader(src):
            b = r['program']
            if len(b) != 34:
                continue
            if b in seen or r['always'] not in ('yes', 'no'):
                raise ValueError(b)
            seen.add(b)
            rows.append((b, r['always']))
            if len(rows) == 2048:
                yield rows
                rows = []
    if len(seen) != blc.count('bits', 34):
        raise ValueError(len(seen))
    if rows:
        yield rows


def run(jobs):
    OUT.mkdir(exist_ok=True)
    counts = Counter()
    second = Counter()
    with Pool(jobs) as pool, (OUT / 'screen.csv').open('w', newline='') as dst:
        w = csv.writer(dst, lineterminator='\n')
        w.writerow(['program', 'verdict', 'rule', 'rep', 'term'])
        for i, (c, rs) in enumerate(pool.imap(batch, batches()), 1):
            counts.update(c)
            second.update(r[1] for r in rs)
            w.writerows(rs)
            if i % 100 == 0:
                dst.flush()
                print(sum(counts.values()), second, flush=True)
    if sum(counts.values()) != blc.count('bits', 34) or sum(second.values()) != counts['open']:
        raise ValueError(counts)
    with (OUT / 'counts.csv').open('w', newline='') as dst:
        w = csv.writer(dst, lineterminator='\n')
        w.writerow(['method', 'count'])
        w.writerows(sorted(counts.items()))
    print(counts, second)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    run(parser.parse_args().jobs)
