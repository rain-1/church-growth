"""Independent point checks on goblin. Unmeasured scores count as skips."""
from collections import Counter
from multiprocessing import Pool
from pathlib import Path
import csv
import atlas
from strata import blc, profile, evaluate, Unknown


def sample(item):
    bits, n, expected = item
    score = atlas.point(blc.parse(bits),n,1500)
    if score == '?':
        return 'budget'
    if score != expected:
        raise ValueError((bits,n,str(expected)[:120],score))
    return 'matched'


def points(skips):
    folder = Path('results/growth')
    with (folder/'members.csv').open() as src:
        previous = None
        for b, i, _, _ in list(csv.reader(src))[1:]:
            first = previous != i
            if first:
                p = profile(blc.parse(b))
                previous = i
            for n in (range(8,8+max(2,len(p))) if first else (8,)):
                try:
                    expected = evaluate(p[n%len(p)], n)
                except Unknown:
                    skips['symbolic only'] += 1
                    continue
                yield b,n,expected


if __name__ == '__main__':
    c = Counter()
    with Pool(6) as pool:
        for verdict in pool.imap(sample,points(c),chunksize=128):
            c[verdict]+=1
    print(c)
