"""Index expressions on the exceptional frontier of size 38. See report 225."""
import csv
import hashlib
from collections import Counter
from pathlib import Path

import blc
import higher38cycle
import higher38maps
import higher38pair
from higher38refs import KEYS
import lift36
import tier35
import dag38
import records
from symbolic import app, free, replace

OUT = Path('results/38')


def rows():
    # The manual reductions depend on the reduct numbering.
    if hashlib.sha256((OUT / 'bounds.csv').read_bytes()).hexdigest() != (
        'ab051ab7cccd74f68d44feaa42005222d22fb8cbdacecaaa7a7d32d75270d548'):
        raise ValueError("review the case numbers in report 225")
    with (OUT / 'frontier.csv').open() as f:
        targets = {r['program']: r['case'] for r in csv.DictReader(f) if r['kind']=='missing'}
    with (OUT / 'bounds.csv').open() as f:
        for r in csv.DictReader(f):
            if r['program'] in targets:
                if targets.pop(r['program']) != r['case']:
                    raise ValueError('inconsistent 38-bit ledgers')
                yield r
    if targets:
        raise ValueError("unaccounted higher-order source")


def raw(row):
    t = tier35.simplify(blc.parse(row['program']))
    ks, rule = lift36.branches(t, '')
    if ks:
        return ks, rule
    if k := lift36.extract(t, sandwich=True):
        return (k,), 'transport'
    if row['proof'] in ('closed-I', 'observations'):
        return (row['detail'] or 'n',), row['proof']
    core = eta(t)
    if t != core:
        ks, rule = lift36.branches(core, '')
        if ks:
            return ks, 'eta ' + rule
    if ks := indices83(row['case']):
        return ks, 'note 83'
    if ks := higher38cycle.branches(core):
        return ks, 'composition count'
    if ks := higher38cycle.branches(core, frames=True):
        return ks, 'framed counter'
    if k := higher38pair.extract(core):
        return (k,), 'self pair'
    if ks := extra(row['case']):
        return ks, 'note 225'
    return (), 'open'


def extra(case):
    if case in ('G10','G11'):
        return ('(n^n)',)
    if case in ('C31','G219','G220'):
        return ('(n^(n+1))',)
    if case == 'C2':
        return ('(n*iter((n-3), n, x0 -> (n^x0)))',)
    if case == 'C196':
        return ('(n*(n^(n^n)))',)
    if case == 'C197':
        return ('(n^(2*(n^n)))',)
    if case in ('G30','G398'):
        return ('0',)
    if case in ('G478','G669','G691','G694','G699','C247'):
        return ('n',)
    if case in ('G512','G650'):
        return ('iter(n, n, x0 -> (n^x0))',)
    if case == 'G605':
        return ('iter(((n^n)-1), n, x0 -> (n^x0))',)
    if case == 'G718':
        return ('iter((n-1), (n^n), x0 -> ((n^n)^x0))',)
    if case == 'G955':
        return ('iter(n, n, x0 -> iter((n-1), x0, x1 -> (x0^x1)))',)
    if case in ('G711','G772','G778'):
        return ('iter(((2^n)-1), n, x0 -> (n^x0))',)
    if case == 'G750':
        return ('(n^(n^iter(n, 0, x0 -> ((n*x0)+1))))',)
    if case == 'G780':
        return ('(n^(n^n))',)
    if case in ('G826','G831'):
        return ('iter(iter(n, 0, x0 -> (n*(x0+1))), n, x0 -> (n^x0))',)
    if case == 'C269':
        return ('(n^(iter((n-1), n, x0 -> (n^x0))^n))',)
    if case == 'G568':
        return '(n^n)','0'
    return ()


def eta(t):
    if type(t) == int:
        return t
    if app(t):
        return eta(t[0]), eta(t[1])
    b = eta(t[0])
    if app(b) and b[1] == 0 and not free(b[0]):
        return replace(b[0], None, shift=-1)
    return (b,)


def indices83(case):
    """Tail identities from the reductions of report 83. See report 225."""
    if not case.startswith('C'):
        return ()
    j = int(case[1:])
    n = 'n'
    p = '(n^n)'
    q = '(n^(n^n))'
    tower = lambda k: f'iter({k}, n, x0 -> (n^x0))'
    diag = lambda k: f'iter({k}, n, x0 -> (x0^x0))'
    if j in (5,8,9,15,16,18,19,21,23,30,36,37,59,62,109,110,124,129,
             130,131,132,133,134,135,136,138,142,143,159,358):
        return ('0',)
    if j in (1,20,40,41,42,47,48,49,50,58,60,63,70,71,72,73,74,75,76,77,
             79,80,81,86,87,95,96,120,127,137,139,140,141,145,190,191,
             194,198,200,208,213,214,239,304,305,317,321,322,351,357,359,
             364,368,369,370,371,372):
        return (n,)
    if j in (51,57,61,78,89,147,199,215,267,303):
        return (p,)
    if j in (156,270):
        return (q,)
    if j == 38:
        return ('1',)
    if j in (24,25,26):
        return ('(2*n)',)
    if j in (27,28):
        return ('iter(n, 0, x0 -> (n*(x0+1)))',)
    if j == 105:
        return ('(n^(n*n))',)
    if j in (88,265):
        return (diag('(n-1)'),)
    if j in (91,211,248,250,275,320):
        return (diag(n),)
    if j == 118:
        return (diag(p),)
    if j == 119:
        return (diag('((n^n)-1)'),)
    if j == 121:
        return (tower('((n^n)-1)'),)
    if j == 245:
        return (f'({diag("(n-1)")}^n)',)
    if j == 266:
        return n,p
    if j == 272:
        return (tower(n),)
    if j == 329:
        return q,n
    if j == 332:
        return p,n
    return ()


def prefix(program, count=8):
    f = blc.parse(program)
    def at(i):
        for mode in (0,1,2):
            k = dag38.classify(f, i, read_index=True, observe=mode)
            if k != '?':
                return k
        return records.index(f, i)
    return tuple(map(at, range(count)))


def peak(ks, seen):
    return (str(max(*seen, *map(int,ks))),)


def derive(row):
    ks, rule = raw(row)
    if ks and all(isinstance(k,str) and k.isdigit() for k in ks):
        seen = prefix(row['program'], 2 if rule in ('note 83','note 225') else 8)
        return peak(ks,seen), rule, seen
    return ks,rule,()


def solve():
    """Return exact legacy keys when known, index formulas otherwise."""
    return {r['program']: tuple(KEYS.get(k,k) for k in ks)
            for r in rows() if (ks := derive(r)[0])}


def publish():
    counts = Counter()
    with (OUT / 'higher.csv').open('w', newline='') as f, (
            OUT / 'higher-maps.csv').open('w', newline='') as g:
        w = csv.writer(f, lineterminator='\n')
        m = csv.writer(g, lineterminator='\n')
        w.writerow(('program','case','rule','peak_or_indices','prefix','keys_or_indices'))
        m.writerow(('program','case','start','levels','update','copies','output','class'))
        for r in rows():
            b, j = r['program'], r['case']
            ks, rule, seen = derive(r)
            if not ks:
                if eq := higher38maps.compile_map(eta(tier35.simplify(blc.parse(b)))):
                    m.writerow((b, j, *eq))
                    rule = eq[-1]
            counts[rule] += 1
            w.writerow((b, j, rule, ' ; '.join(ks), ' '.join(map(str,seen)),
                        ' ; '.join(str(KEYS.get(k,k)) for k in ks)))
    return counts


if __name__ == '__main__':
    print(publish())
