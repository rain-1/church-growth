"""Strict census at exactly 36 bits. Run extend.py 36 first, with assertions on."""
import csv
import gzip
import hashlib
import io
from collections import Counter, defaultdict
from pathlib import Path

import atlas
import blc
import depth36
import head36
import higher
import numerals
import power35
import tier35
from census32 import csvfile

OUT = Path('results/36')
# Skip expensive, inconclusive searches. All three go to the head checker.
DIRECT = {'000100011010000101101100110000111010',
          '010001101000011000011100101110001010',
          '010001101000011000010111000100111010'}


def table(n):
    """C66. Compute B^(n^n) M (K M) on three probes, n >= 2."""
    assert n >= 2
    def at(i, j):
        return j if i == 0 else i-1
    def iterate(row, x, k):
        for _ in range(k):
            x = row[x]
        return x
    p = n**n
    row = (1, 0, 1)
    for _ in range(p-1):
        row = (at(iterate(row, 0, p), 1), at(iterate(row, 1, n), 2), 1)
    return row[1]


def certificate(j, f):
    if j in (5, 7, 68, 69, 70, 71, 72, 74):
        n = int(j == 5)
        loop = head36.pump((f, atlas.numeral(n)))
        assert loop
        return 'no', 'stack-cycle', n, ' '.join(map(str, loop))
    if j not in (12, 73, 75):
        assert all(numerals.concrete(f, k, 15000) is True for k in (0, 1))
    if j in (35, 53, 63):
        n = 8 if j == 53 else 7
        reason = power35.abstract(f, n)[0]
        assert reason in ('short', 'long')
        if j == 53:
            assert [depth36.reversal_trace(k)[-1] for k in range(2,9)] == [0]*6+[5]
            assert all(power35.abstract(f, k)[0]=='N' for k in range(2, n))
        return 'no', reason, n, ''
    if j == 66:
        assert table(3) == 1
        return 'no', 'three-probes', 3, ''
    if j in (36, 39):
        return 'no', 'odd-reversal', 3, ''
    if j in (11, 40):
        assert depth36.reversal(f)
        rule = 'reversal-descent'
    elif j in (47, 54, 55, 56, 58):
        assert depth36.right_depth(f)
        rule = 'right-depth'
    elif j in (46, 57):
        rule = 'double-action'
    elif j in (59, 60):
        rule = 'memory'
    elif j in (12, 73, 75):
        rule = 'closed-arithmetic'
    elif j in (45, 65, 67):
        rule = 'fixed-probes'
    else:
        rule = 'reduction'
    return 'yes', rule, 0 if j in (12,73,75) else 2, ''


def second(rows):
    changes = {}
    hard = defaultdict(list)
    for b in rows:
        f = blc.parse(b)
        t, r, k = higher.decide(f)
        x = ''
        if t == 'open' and b not in DIRECT:
            t, r, k, x = tier35.decide(f)
        if t == 'open':
            hard[tier35.simplify(f)].append(b)
        else:
            changes[b] = (t, r, k, '', x)
    # Case numbers in the notes refer to these exact simplified syntax trees.
    assert hashlib.sha256('\n'.join(map(blc.encode, hard)).encode()).hexdigest() == (
        'a7d771aaceb08d4040145227c3f962405ec93f0aaa0dcdaf9bb8ca3948187d4e')
    for j, group in enumerate(hard.values(), 1):
        for b in group:
            t, r, k, x = certificate(j, blc.parse(b))
            changes[b] = (t, r, k, 'C'+str(j), x)
    return changes


def publish():
    assert __debug__
    OUT.mkdir(exist_ok=True, parents=True)
    path = Path('work/scan36.csv')
    with path.open() as src:
        changes = second([b for b,t,*_ in csv.reader(src) if t=='open'])
    print(Counter((t,r) for t,r,*_ in changes.values()), flush=True)
    counts = Counter()
    peak = 0
    with ((OUT/'strict.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw, mode='wb', mtime=0, compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out, path.open() as src,
          (OUT/'resolutions.csv').open('w') as extra):
        w = csvfile(out, 'program always proof input')
        e = csvfile(extra, 'case program always proof input detail')
        for b,t,r,k in csv.reader(src):
            if t == 'open':
                t,r,k,j,x = changes[b]
                e.writerow((j,b,t,r,k,x))
            w.writerow((b,t,r,k))
            counts[t] += 1
            if t=='no':
                peak = max(peak,int(k))
    assert counts.total()==blc.count('bits',36)
    with (OUT/'summary.csv').open('w') as dest:
        w = csvfile(dest,'bits programs yes no open second_pass last_pass max_failure_witness')
        w.writerow((36,counts.total(),counts['yes'],counts['no'],counts['open'],
                    len(changes),sum(bool(v[3]) for v in changes.values()),peak))
    print(counts, peak, flush=True)


if __name__ == '__main__':
    publish()
