"""Reuse proved laws, and audit the upper bound for the rest (note 53)."""
import csv
import gzip
import io
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

import blc
import carrier
import numerals
import maps36
import order34
import tier35
from census32 import csvfile
from tier36 import OUT


def rows(path):
    with path.open() as f:
        r = csv.reader(f)
        next(r)
        yield from r


def first_order(f):
    for compress in (True, False):
        for mod in (1, 2, 6, 12):
            if all(carrier.infer(f, 2, mod, i, compress, first_order=True)
                   in ('positive', 'zero') for i in range(mod)):
                return True
    return False


def details():
    # Keep the enumeration order within the first pass and the supplement.
    updates = {r[1] for r in rows(OUT/'resolutions.csv')}
    with gzip.open(OUT/'strict.csv.gz', 'rt') as src, Pool(10) as pool, open('work/details36','w') as out:
        terms = (b for b,t,r,k in csv.reader(src) if t=='yes' and b not in updates)
        w = csv.writer(out,lineterminator='\n')
        for b,d,a in pool.imap(order34.describe,terms,chunksize=256):
            w.writerow((b,d,*a))
        for j,b,t,*_ in rows(OUT/'resolutions.csv'):
            if t=='yes':
                _,d,a = order34.describe(b)
                w.writerow((b,d,*a))


def aliases():
    base = Path('results/order35')
    forms = {r:v for r,_,v in rows(base/'branches.csv')}
    laws = {tuple(forms[k] for k in ranks.split()):j
            for j,_,_,_,_,ranks,_ in rows(base/'laws.csv')}
    expr = {}
    # Rebuild the earlier expression dictionary when scratch files are absent.
    if not Path('work/details').exists() or not Path('work/details35').exists():
        with gzip.open(base/'members.csv.gz','rt') as src:
            for a,j in csv.reader(src):
                if len(a) in (33,34,35):
                    _,d,vals = order34.describe(a)
                    if d=='expr':
                        assert expr.setdefault(vals[0],j)==j
        return laws,expr
    with gzip.open(base/'members.csv.gz','rt') as src:
        members = ((a,j) for a,j in csv.reader(src) if len(a) in (33,34,35))
        for name in ('work/details','work/details35'):
            with open(name) as f:
                for b,d,*vals in csv.reader(f):
                    a,j = next(members)
                    assert a==b and j
                    if d=='expr':
                        assert expr.setdefault(vals[0],j)==j
        assert next(members,None) is None
    return laws,expr


def reductions(laws, expr):
    # Restrict the dictionary to signatures that need another proof of equality.
    match = {}
    with open('work/details36') as src:
        for b,d,*v in csv.reader(src):
            if (d=="profile" and tuple(v) in laws) or (d=="expr" and v[0] in expr):
                continue
            match[tier35.simplify(blc.parse(b))] = None
    with gzip.open('results/order35/members.csv.gz','rt') as src:
        old = csv.reader(src)
        next(old)
        for b,j in old:
            g = tier35.simplify(blc.parse(b))
            if g in match:
                if match[g] is None:
                    match[g] = b,j
                else:
                    assert match[g][1]==j
    return match


def audit():
    laws, expr = aliases()
    reduced = reductions(laws,expr)
    equal = []
    updates = {b:(j,r,x) for j,b,t,r,k,x in rows(OUT/'resolutions.csv') if t=='yes'}
    counts = Counter()
    missing = {}
    groups = {}
    with (open('work/details36') as src,
          (OUT/'growth.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,
          (OUT/'frontier.csv').open('w') as fr):
        w = csvfile(out,'program law35')
        u = csvfile(fr,'program kind case expression')
        for b,d,*vals in csv.reader(src):
            j = ''
            if d=='profile':
                law = laws.get(tuple(vals))
            elif d=='expr':
                law = expr.get(vals[0])
            else:
                assert d=='missing'
                law = None
                f = blc.parse(b)
                g = tier35.simplify(f)
                j,rule,x = updates.get(b,('','',''))
                if not rule:
                    rule = numerals.proof(f)
                    if not rule:
                        rule = next(numerals.proof(f,k) for k in range(3,9) if numerals.proof(f,k))
                if rule=='carrier' and first_order(g):
                    rule = 'first-order'
                if rule=='carrier' and (model:=maps36.compile_level(g)):
                    rule,x = model
                if rule=='observations':
                    law = laws[({'0':'6','n':'5*n + 6','n^n':'5*n^n + 6'}[x],)]
                if not j:
                    j = groups.setdefault((rule,g),'G'+str(len(groups)+1))
                missing[b] = (j,blc.encode(g),rule,x)
            if not law and (old:=reduced.get(tier35.simplify(blc.parse(b)))):
                a,law = old
                equal.append((b,a,law))
            if not law:
                u.writerow((b,d,j,' ; '.join(vals)))
            assert law != "2239"
            w.writerow((b,law))
            counts['matched' if law else d]+=1
    with (OUT/'bounds.csv').open('w') as dest:
        w = csvfile(dest,'case program reduct proof detail')
        for b,(j,g,r,x) in missing.items():
            w.writerow((j,b,g,r,x))
    with (OUT/'equal.csv').open('w') as dest:
        csvfile(dest,'program previous law35').writerows(equal)
    print(counts,Counter(r for j,g,r,x in missing.values()))
    assert counts.total()==1321927


if __name__=='__main__':
    import sys
    if '--reuse' not in sys.argv:
        details()
    audit()
