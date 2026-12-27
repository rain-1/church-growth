"""First pass over the two frozen ledgers. Reproduce report 283."""
import csv
import gzip
import sys
from collections import Counter
from pathlib import Path

import blc
import dag38
import indices
import partial29 as p
import partial_probe as probe
import positive
from scale import Unknown
from tier35 import simplify

OUT = Path('results/partial33')


def decide(t):
    if set(p.symbolic_mask(t)) == {'0'}:
        return 'absent'
    if probe.wrong_word(t) or probe.superpower(t):
        return 'probe'
    if p.dag_rule(t):
        return 'dag'
    k = positive.search(t, limit=500, policies=p.DATA)
    if k:
        return 'data-' + k['policy']
    try:
        indices.extract(t)
        return 'index'
    except (Unknown, ValueError, RecursionError):
        pass
    for c, m in [(8, 6), (12, 12)]:
        for mode in [0, 1, 2]:
            if all(dag38.classify(t, i, c, m, 1000, mode) != '?'
                   for i in range(c, c + m)):
                return 'dag-extra'
    return 'open'


def run(n):
    if n not in range(30, 34):
        raise ValueError(n)
    path = '34/strict' if n == 33 else '32/programs'
    counts = Counter()
    seen = set()
    OUT.mkdir(exist_ok=True)
    with gzip.open('results/' + path + '.csv.gz', 'rt') as s, \
            (OUT / f'screen{n}.csv').open('w', newline='') as fout:
        w = csv.writer(fout, lineterminator='\n')
        w.writerow(['program', 'rep', 'term'])
        for r in csv.DictReader(s):
            b = r['program']
            if len(b) > n:
                break
            if len(b) < n:
                continue
            f = blc.parse(b)
            if b in seen or blc.encode(f) != b:
                raise ValueError(b)
            seen.add(b)
            if r['always'] == 'yes':
                counts['strict'] += 1
                continue
            if p.nu.classify((f, p.N)) == p.nu.BAD:
                counts['direct'] += 1
                continue
            g = simplify(f)
            tag = decide(g)
            counts[tag] += 1
            if tag == 'open':
                w.writerow([b, blc.encode(g), p.display(g)])
    if len(seen) != blc.count('bits', n):
        raise ValueError((n, len(seen)))
    with (OUT / f'counts{n}.csv').open('w', newline='') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['method', 'count'])
        w.writerows(sorted(counts.items()))
    print(n, counts)


if __name__ == '__main__':
    for n in list(map(int, sys.argv[1:])) or range(30, 34):
        run(n)
