"""Check the ten leading index expressions against the exhaustive split in note 31."""
import csv
import gzip
from collections import Counter
import blc
import indices
from census32 import OUT

# These are the only expressions above G iterated n times. Listed in descending order.
G = 'iter(x0, x0, x1 -> (x1^x1))'
RULES = [
    ('(n^n)', G, 'G repeated n^n times'),
    ('(n*n)', G, 'G repeated n² times'),
    ('n', 'iter((x0^x0), x0, x1 -> (x1^x1))', 'F repeated x^x times'),
    ('n', 'iter((x0*x0), x0, x1 -> (x1^x1))', 'F repeated x² times'),
    ('n', 'iter(x0, x0, x1 -> (x1^(x1^x1)))', 'L repeated x times'),
    ('n', 'iter(x0, (x0^x0), x1 -> (x1^x1))', 'F(G(x))'),
    ('n', f'(x0^{G})', 'x^G(x)'),
    ('n', 'iter(x0, x0, x1 -> (x1^(x1*x1)))', 'R repeated x times'),
    ('n', f'({G}^x0)', 'G(x)^x'),
    ('n', G, 'G(x)'),
]
ORDER = [f'iter({k}, n, x0 -> {body})' for k, body, _ in RULES]


def below_g2(expr):
    """Outer step is bounded by G(x), strictly for x>n on the leader orbit."""
    for k in ('x0', 'n', '(n-1)'):
        for seed in ('x0', 'n'):
            for base in ('x1', 'x0', 'n'):
                body = f'iter({k}, {seed}, x1 -> ({base}^x1))'
                a = f'iter(n, n, x0 -> {body})'
                if a == expr and body != G:
                    return True
    return False


def ranked():
    with (OUT/'laws.csv').open() as src:
        laws = {r['law']:r for r in csv.DictReader(src)}
    with (OUT/'indices.csv').open() as src:
        extra = {b:(kind,e) for b,kind,e in list(csv.reader(src))[1:]}
    assert list(laws.values())[-2]['formulas'] == '5*g2 + 6'
    assert list(laws.values())[-1]['formulas'] == '5*g2 + 8'
    leaders = {}
    counts = Counter()
    with gzip.open(OUT/'programs.csv.gz','rt') as src:
        reader = csv.reader(src)
        next(reader)
        for b,d,always,later,r,k,i in reader:
            if always != 'yes':
                continue
            assert d == 'total'
            if i:
                record = laws[i]
                assert record['law'] != str(len(laws))
                if record['law'] != str(len(laws)-1):
                    counts['ordered'] += 1
                    continue
                expr = indices.render(indices.extract(blc.parse(b)))
                assert expr == ORDER[-1]
            else:
                kind, expr = extra.pop(b)
                if kind in ('winner','degree-1','degree-2','degree-0'):
                    assert expr == indices.render(indices.extract(blc.parse(b)))
                else:
                    assert kind in ('switch','nested','cancel','append','strip',
                                    'lists','map-induction','composition','fixed-seed')
                    counts['schema'] += 1
                    continue
                if kind == 'degree-0':
                    counts['bounded'] += 1
                    continue
                if below_g2(expr):
                    counts['slower loop'] += 1
                    continue
            rank = 1 + ORDER.index(expr)
            assert rank not in leaders
            leaders[rank] = b
    assert not extra and sorted(leaders) == list(range(1,11))
    print('Below #10',counts)
    return [leaders[i] for i in range(1,11)]


if __name__ == '__main__':
    with (OUT/'leaders.csv').open('w') as out:
        writer = csv.writer(out,lineterminator='\n')
        writer.writerow(['rank','program','index_from_two'])
        for i,b in enumerate(ranked(),1):
            writer.writerow([i,b,ORDER[i-1]])
