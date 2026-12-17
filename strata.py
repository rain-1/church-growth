"""Proved tail laws and the strict eventual-dominance order. See reports 24–26."""
from collections import Counter, defaultdict
import csv
from functools import cmp_to_key
from fractions import Fraction
from pathlib import Path

import blc
import gaps
import recoveries
import scale
from scale import X, ONE, Unknown, add, sub, mul, power, times, const, fast, fmt
from symbolic import numeric, normalize, size, free, replace, lam, Split, I, D

N = numeric(X)
P = power(X, X)
PLUS = add(X, ONE)
MINUS = sub(X, ONE)
TWICE = times(X, 2)
Z = sub(TWICE, ONE)
# A branch is A/B + (C/D)*(n+1)^n.
def law(a, b=ONE, c=(), d=ONE):
    return a, b, c, d


def linear(k, b):
    return add(times(X, k), const(b))


Q = power(const(2), X)
Y = mul(Q,P)
G = ('r', X, D, N)
EXTRA = {
    ('i', X, G): 7,
    ('r', X, ((0,(0,0)),), N): 8,
    (G,N): 9,
    ('r', X, D, numeric(P)): 10,
    ('r', X, (((0,0),0),), N): 11,
    ('r', power(X,const(2)), D, N): 12,
    ('r', P, D, N): 13,
    ('r', X, ((0, N),), (N,)): 4,
}


def special(t, r):
    if t in EXTRA:
        return law(add(times(fast(EXTRA[t]),5),const(6)))
    if type(t)==tuple and t[:2] == ('i', X):
        f=t[2]
        if f == ((((2,2),),),):
            return law(linear(4,12))
        if f == ((((2,I),),),):
            return law(linear(3,13))
        if f == (((0,(1,1)),),):
            return law(add(times(Q,5),const(6)))
        if f in ((((1,(0,1)),),), ((((1,0),1),),), ((((1,1),0),),)):
            return law(times(mul(linear(1,15),Q),Fraction(1,2)))
        if f == (('i', X, ((0,1),)),):
            return law(add(mul(add(mul(linear(1,2),P),const(2)),MINUS),
                           mul(linear(2,4),sub(P,ONE))),MINUS)
        if f == (('i', X, ((1,0),)),):
            return law(add(times(P,5),const(6)))
        if f == (('i', X, (0,(1,))),):
            return law(add(mul(add(times(mul(linear(2,11),Y),Fraction(1,2)),const(6)),Z),
                           times(sub(Y,TWICE),4)),Z)
        if f == (('r', X, 0, (1,)),):
            return law(const(-2),X,add(mul(linear(4,2),PLUS),mul(X,X)),mul(X,PLUS))
    if t == ('r', X, ((0, N),), N):
        return law(add(times(fast(6), 5), const(6)))
    if t == ('r', X, D, (N,)):
        return law(add(times(fast(5), 5), const(6)))
    if t == ('r', X, ((0, N),), I):
        return law(add(times(fast(4), 5), const(6)))
    if t == ('i', X, ((('i', X, 1),),)):
        return law(add(mul(X,X), linear(7,6)))
    if t == ('i', X, (('r', X, 0, 0),)):
        return law((), ONE, const(4))
    if t == ('i', X, ((0, ('i', X, 0)),)):
        # 2 + 2B + n²B/(n+1) + (2n+6)(B-1)/n
        # Include the outer seed binder in the constant term.
        return law(const(-6), X, add(mul(linear(4,6), PLUS),power(X,const(3))),mul(X, PLUS))
    if t == ('i', X, (('i', X, (0, 0)),)):
        a = mul(P, power(const(2), X))
        return law(add(mul(add(times(mul(linear(1,9),a), Fraction(1,2)),const(6)), Z),
                       times(sub(a,TWICE),3)), Z)
    if t in [('i', X, f) for f in [((((2,0),),),), (((1,(1,)),),)]]:
        return law(linear(3,11))
    if t in [('i', X, f) for f in [((((2,1),),),), (((0,(1,0)),),), ((((1,0),0),),)]]:
        return law(linear(4,11))
    if t == ('i', X, (((1, (2,)),),)):
        return law(const(15))
    for y, length in [(I, const(4)), (N,linear(5,6))]:
        step = add(length,const(2))
        g = mul(step, sub(P,ONE))
        if t == ('i', X, (('r', X, 0, y),)):
            return law(add(mul(times(P,4),MINUS),g),MINUS)
        if t == ('i', X, (('i', X, (0, y)),)):
            return law(add(mul(add(mul(P,add(length,const(7))),sub(const(6),step)),MINUS),g),MINUS)
    # Three diagonal scores from note 21.
    if t == ('r', X, ((0, (((1,2),),)),), N):
        if r is None:
            raise Split
        return law(linear(5,15+2*((1-r)%3)))
    if t in [('r',X,((0, (((2,1),),)),),N), ('r',X,D,((('i',X,1),),))]:
        j = 3 if t[2] != D else 2
        return law(add(power(X,const(3)), times(mul(X,X),j), linear(2*j+1,10 if j==3 else 12)))


def branch(f, r=None):
    t = normalize((f, N), r)
    layers = 0
    while lam(t) and not free(t[0]):
        layers += 1
        t = replace(t[0], I)
    s = special(t, r)
    if s is None:
        v, refs = size(t)
        assert not refs
        s = law(v)
    a,b,c,d = s
    return law(add(a,times(b,2*layers)),b,c,d)


def profile(f):
    try:
        return (branch(f),)
    except Split:
        vals = tuple(branch(f,i) for i in range(12))
        for k in (1,2,3,4,6,12):
            if vals[:k]*(12//k)==vals:
                return vals[:k]


def compare(a,b):
    if a == b:
        return 0
    x,y,p,q = a
    u,v,s,t = b
    num = sub(mul(x,v),mul(u,y))
    if not p and not s:
        return scale.compare(num, ())
    # Clear positive denominators and use (n+1)^n / n^n -> e.
    left = dict(mul(num, mul(q,t)))
    right = dict(mul(mul(P, sub(mul(p,t),mul(s,q))),mul(y,v)))
    keys = left.keys() | right.keys()
    if not keys:
        return 0
    m = max(keys, key=cmp_to_key(scale.compare_mono))
    h,k = left.get(m,0),right.get(m,0)
    lo = scale.sign(1000*h+2718*k)
    hi = scale.sign(1000*h+2719*k)
    if lo != hi or not lo:
        raise Unknown("need a tighter enclosure of e")
    return lo


def render(a):
    x,y,p,q = a
    def ratio(a,b):
        return fmt(a) if b == ONE else f"({fmt(a)})/({fmt(b)})"
    result = ratio(x,y)
    if p:
        result += " + (" + ratio(p,q) + ")*(n+1)^n"
    return result


def evaluate(v,n):
    x,y,p,q = (scale.evaluate(a,n) for a in v)
    return Fraction(x,y)+Fraction(p,q)*(n+1)**n


def tail_representative(f, status):
    """Transport a certified cofinite domain to a positive-input reduct."""
    if status == 'total':
        return f
    # 'cofinite' carries an independent domain certificate. Also recognize
    # the recovery family in legacy 'mixed' rows (note 8).
    if status == 'cofinite' or (status == 'mixed' and gaps.recovery(f)):
        return (recoveries.nonzero(f[0]),) if lam(f) else f


def group(rows):
    profiles = defaultdict(list)
    open_rows = []
    for row in rows:
        b = row[0]
        f = tail_representative(blc.parse(b), row[1])
        if f is None:
            continue
        try:
            vals = profile(f)
        except (Unknown,RecursionError):
            open_rows.append(row)
            continue
        profiles[vals].append(b)
    return profiles,open_rows


def order(profiles):
    forms = sorted({v for p in profiles for v in p}, key=cmp_to_key(compare))
    ids = {v:i for i,v in enumerate(forms)}
    assert all(compare(a,b)<0 for a,b in zip(forms,forms[1:]))
    vectors = {p:tuple(ids[v] for v in p)*(12//len(p)) for p in profiles}
    return forms, vectors, blocks(vectors,len(forms))


def blocks(vectors,limit):
    items = sorted(vectors,key=vectors.get)
    # Incomparability components are delimited by all-coordinate cuts.
    suffix = [[limit]*12]
    for p in items[::-1]:
        suffix.append(list(map(min,suffix[-1],vectors[p])))
    block = 1
    high = [-1]*12
    index = {}
    for i,p in enumerate(items):
        v = vectors[p]
        high = list(map(max,high,v))
        index[p] = block
        if all(a<b for a,b in zip(high,suffix[-2-i])):
            block += 1
    return index


def layers(vectors):
    # Strict dominance is coordinatewise strict improvement.
    result = {}
    shorter = []
    for p in sorted(vectors, key=vectors.get):
        v = vectors[p]
        best = 0
        for u, height in shorter:
            if height > best and u[0] < v[0] and all(x<y for x,y in zip(u,v)):
                best = height
        result[p] = best+1
        shorter.append((v, best+1))
    return result


def kind(p):
    if len(p)>1:
        return "periodic branches"
    a,b,c,d = p[0]
    if c or b != ONE:
        return "variable powers"
    if scale.scalar(a) is not None:
        return "constant"
    if any(j < 0 for m,_ in a for j,_ in m):
        return "iterated growth"
    if all(base == 0 and scale.scalar(e) is not None for m,_ in a for base,e in m):
        return "polynomial"
    if all((base == 0 and scale.scalar(e) is not None) or
           (base > 0 and all(m0==X[0][0] for m0,_ in e))
           for m,_ in a for base,e in m):
        return "exponential polynomial"
    return "variable powers"


def generate(folder=Path('results/growth')):
    import json
    folder.mkdir(parents=True, exist_ok=True)
    with Path("results/atlas.csv").open() as src:
        reader = csv.reader(src)
        header = next(reader)
        ps, op = group(reader)
    forms, vs, blocks = order(ps)
    heights = layers(vs)
    print("laws, branches, blocks, layers", len(ps), len(forms), max(blocks.values()), max(heights.values()))
    print("unknown by size", Counter(len(row[0]) for row in op))
    print("block sizes", Counter(blocks.values()).most_common(3))
    print("periods", Counter(map(len, ps)))
    listing, payload = [], []
    with (folder/'unplaced.csv').open('w') as out:
        csv.writer(out,lineterminator='\n').writerows([header,*op])
    with (folder/'members.csv').open('w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow(['program','law','block','layer'])
        for i,p in enumerate(sorted(ps,key=lambda p:(heights[p],vs[p])),1):
            bits = ps[p]
            period = len(p)
            ranks = [v+1 for v in vs[p][:period]]
            row = [i,blocks[p],heights[p],kind(p),period,len(bits),bits[0]]
            listing.append(row + [' '.join(map(str,ranks)), ' ; '.join(map(render,p))])
            w.writerows((b,i,blocks[p],heights[p]) for b in bits)
            payload.append([blocks[p], heights[p],kind(p),ranks,[int('1'+b,2) for b in bits]])
    for name,cols,rows in [
        ('laws',['law','block','layer','family','period','members','shortest','branch_ranks','formulas'], listing),
        ('branches',['rank','formula'],enumerate(map(render,forms),1))]:
        with (folder/(name+'.csv')).open('w') as out:
            w = csv.writer(out,lineterminator='\n')
            w.writerow(cols)
            w.writerows(rows)
    print('family counts',Counter(row[3] for row in listing))
    print('block one members',sum(row[5] for row in listing if row[1]==1))
    print('settled',sum(map(len,ps.values())))
    data = [list(map(render,forms)),payload,[int("1"+r[0],2) for r in op]]
    with Path('results/numerals.csv').open() as src:
        tags = [[], [], []]
        for row in csv.DictReader(src):
            always, later = row['always'], row['eventually']
            if always == 'open':
                raise ValueError("refresh viewer for unresolved strict cases")
            if later != 'no':
                index = 0 if always == 'yes' else 1 if later == 'yes' else 2
                tags[index].append(int('1'+row['program'], 2))
        data.extend(tags)
    template = Path('viewer.html').read_text()
    (folder/'index.html').write_text(template.replace('/*ATLAS*/',json.dumps(data,separators=(',',':'))))
    return ps


if __name__ == '__main__':
    generate()
