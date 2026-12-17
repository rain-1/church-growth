"""Merge the certified index expressions into the size order. See notes 33–34."""
from collections import Counter
import csv
from fractions import Fraction
from functools import cmp_to_key
import gzip
import io
from pathlib import Path

import blc
import indices
import scale as m
import strata as s
import towers as t

BASE = Path('results/32')
OUT = Path('results/order32')


def read(name):
    with (BASE/(name+'.csv')).open() as src:
        return list(csv.reader(src))[1:]


def write(name, header, rows):
    with (OUT/(name+'.csv')).open('w') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)


E = ('^','n','x')
F = ('^','x','x')
S = ('^','x','n')
NN = ('^','n','n')
square = t.mul(t.N,t.N)
short = t.operate('-',square,t.N)
P = t.exp(t.N)


def loop(step,count=t.N,offset=0,finish='x'):
    return t.Orbit(step,'n',count,offset,finish)


def block(body):
    return 'iter(n, n, x0 -> '+body+')'


def inner(count,seed,expr):
    return block(f'iter({count}, {seed}, x1 -> ({expr}))')


fixed = inner('n','x0','n^x1')
changing = inner('n','x0','x0^x1')
reset = inner('n','n','x0^x1')
shorter = inner('(n-1)','x0','x0^x1')
short_f = inner('(n-1)','x0','x1^x1')
binary = block('((1+1)^x0)')
two = 'iter(n, (1+1), x0 -> (x0^x0))'
long_clock = 'iter(iter(n, n, x0 -> (x0^x0)), n, x0 -> (x0^x0))'
anchors = {
    5631:loop(E,offset=-1), 5634:loop(F,offset=-1), 5637:loop(E),
    5640:loop(F), 'g1*n':loop(F,finish=('*','x','n')),
    5652:loop(F,finish=S), 5655:loop(('^','x',('*','x','x'))),
    5658:loop(F,finish=E), 5661:loop(F,offset=1),
    5664:loop(('^','x',F)), 5667:loop(F,square), 5670:loop(F,P)
}


def ordinary():
    return {
        **dict(t.cases()), **anchors,
        'tower(n,n)':anchors[5631], 'tower(n,n+1)':anchors[5637],
        'iter(n,n,x -> x^x)':anchors[5640],
        'tower(n,3*n-1)':loop(E,t.mul(t.const(3),t.N),-2),
        'n^(tower(n,n-1)^n)':loop(E,offset=-2,finish=('^','n',S)),
        '(n^n)^tower(n,n-1)':loop(E,offset=-2,finish=('^',NN,'x')),
        'n^(iter(n-2,n,x -> x^x)^n)':loop(F,offset=-2,finish=('^','n',S)),
        'n^iter(n-2,n,x -> x^x)':loop(F,offset=-2,finish=E),
        'n^(n^iter(n-2,n,x -> x^x))':loop(F,offset=-2,finish=('^','n',E)),
        short_f:loop(F,short), fixed:loop(E,square),
        inner('n','x0','x1^x1'):loop(F,square)
    }


def polynomial(e):
    if e == 'n':
        return m.X
    if type(e) == int:
        return m.const(e)
    op,a,b = e
    return {'+':m.add,'*':m.mul,'^':m.power,'-':m.sub}[op](polynomial(a),polynomial(b))


def score(v):
    return s.law(m.add(m.times(v,5),m.const(6)))


def finite(extra=None):
    forms = {}
    labels = dict((int(i),v) for i,v in read('branches'))
    for i,_,_,_,_,_,b,ranks,_ in read('laws'):
        keys = list(map(int,ranks.split()))
        if all(k in forms or k>5630 for k in keys):
            continue
        try:
            p = s.profile(blc.parse(b))
        except (s.Unknown,RecursionError):
            p = s.profile(s.tail_representative(blc.parse(b),'cofinite'))
        for k,v in zip(keys,p,strict=True):
            assert labels[k] == s.render(v), (b,k,labels[k],s.render(v))
            forms[k] = v
    assert len(forms)==5630
    n,p = m.X,s.P
    forms.update({'n':score(n),'n^n':score(p),'n^(n^n)':score(m.power(n,p))})
    for b,tag,k in read('indices'):
        if tag!='degree-0' or k in forms:
            continue
        if 'iter' not in k:
            if '(n+1)^' in k or '(1+n)^' in k:
                continue
            v = polynomial(indices.extract(blc.parse(b)))
        elif k.endswith('x0 -> (n*x0))'):
            v = m.power(n,m.add(polynomial(indices.extract(blc.parse(b))[1]),m.ONE))
        elif k in [block(e) for e in ('(n*(x0*x0))','(x0*(n*x0))','(x0*(x0*n))')]:
            v = m.power(n,m.sub(m.times(s.Q,2),m.ONE))
        else:
            continue
        forms[k] = score(v)
    forms.update(extra or {})
    groups = []
    for k in sorted(forms,key=lambda k:cmp_to_key(s.compare)(forms[k])):
        if not groups or s.compare(forms[groups[-1][0]],forms[k])<0:
            groups.append([])
        assert not groups[-1] or s.compare(forms[groups[-1][0]],forms[k])==0
        groups[-1].append(k)
    results = [(g,s.render(forms[g[0]])) for g in groups]
    u = m.power(n,s.MINUS)
    cuts = [
        (['((1+n)^(n^n))','((n+1)^(n^n))'],m.add(p,m.power(n,m.sub(n,m.const(2)))),m.add(p,u)),
        ([block('((n*x0)^n)'),block('((x0*n)^n)')],m.add(m.times(p,2),u),m.times(m.add(p,u),2)),
        (['(n^((1+n)^n))','(n^((n+1)^n))'],m.times(p,Fraction(2718,1000)),m.times(p,Fraction(2719,1000)))
    ]
    if extra:
        cuts.insert(1,([block('(n*(x0^n))'),block('((x0^n)*n)')],m.add(p,u),m.add(p,m.times(u,2))))
    last = 0
    upper = None
    for offset,(keys,lo,hi) in enumerate(cuts):
        a,b = score(m.power(n,lo)),score(m.power(n,hi))
        j = sum(s.compare(forms[g[0]],a)<=0 for g in groups)
        assert (upper is None or s.compare(upper,a)<=0) and j>=last and j<len(groups) and s.compare(b,forms[groups[j][0]])<=0,(keys,j,groups[j-1:j+2])
        results.insert(j+offset,(keys,display(keys[0])))
        last,upper = j,b
    return results


def display(key):
    return '5*('+key+') + 6'


def high():
    # The order of the variable-count operations is proved in note 34.
    return [
        'iter(n,n,x -> tower(n,x))',
        'iter(n,n,x -> tower(x,x))',
        'iter(n,n,x -> iter(x-1,n,y -> y^y))',
        'iter(n,n,x -> iter(x-1,x,y -> y^y))',
        inner('x0','n','n^x1'), inner('x0','n','x0^x1'),
        inner('x0','x0','n^x1'), inner('x0','x0','x0^x1'),
        inner('x0','n','x1^x1'),
    ]


def catalog(extra=None,loops=None):
    old = {int(i):v for i,v in read('branches')}
    orbits = ordinary()
    orbits.update(loops or {})
    entries = list(t.chain(orbits))
    groups,edges = [],[]
    for k,r,proof in entries:
        if groups:
            edges.append((groups[-1][-1],'=' if r==0 else '<',k,proof))
        if r:
            groups.append([])
        groups[-1].append(k)
    rows = finite(extra)
    def add(k):
        rows.append(([k],old[k] if type(k)==int else display(k)))
    def insert(a,b,k):
        j = next(i for i,g in enumerate(groups) if a in g)
        assert b in groups[j+1], (a,b,groups[j+1])
        groups.insert(j+1,[k])
    assert 5631 in groups[0]
    # Outside this chain the next clock is G(n), above every fixed-height speed.
    if loops is None:
        assert t.compare(max((v.speed for v in orbits.values()),key=cmp_to_key(t.compare)),t.exp(t.exp(square)))==0
    add(two)
    insert('iter(n, 1, x0 -> (n^(x0*x0)))',5637,binary)
    assert [k for k,v in orbits.items() if v.speed==short]==[short_f]
    assert all(t.compare(v.speed,short)<=0 or t.compare(v.speed,square)>=0
               for v in orbits.values())
    j = groups.index([short_f])
    groups[j:j+1] = [[shorter],[short_f],[reset]]
    before = '(n^(iter(((n*n)-1), n, x0 -> (n^x0))^n))' if loops else '(iter((n*n), n, x0 -> (n^x0))^(n^n))'
    insert(before,
           '(n^iter(((n*n)-1), n, x0 -> (x0^x0)))',changing)
    extras = dict(zip(anchors,[5633,5636,5639,5650,5651,5654,5657,5660,5663,5666,5669,5672],strict=True))
    for g in groups:
        keys = [a for a in g if a in anchors]
        if keys:
            a, = keys
            rows.append((g,old[a] if type(a)==int else '5*g1*n + 6'))
            for i in range(5651 if a=='g1*n' else a+1,extras[a]+1):
                add(i)
        else:
            rows.append((g,display(g[0])))
    add(long_clock)
    lists = sorted(set(k for b,d,k in read('indices') if d=='lists'))
    M,Q = lists
    assert M.startswith('m=iter(floor((n-1)/2)') and Q.startswith('m=iter(floor(n/2)')
    rows.append((['Qe'],'5*n^q + 6'))
    rows.append((['Me'],'5*iter(u, n, x -> u^x) + 6'))
    add(5673)
    add(5674)
    rows.append((['Mo'],'5*n^v + 6'))
    rows.append((['Qo'],'5*tower(n,q+1) + 6'))
    for k in high():
        add(k)
    leaders = [k for i,b,k in read('leaders')][::-1]
    assert leaders[0]==inner('x0','x0','x1^x1')
    rows.append(([5675,leaders[0]],old[5675]))
    add(5676)
    for k in leaders[1:]:
        add(k)
    ranks = {}
    for i,(g,v) in enumerate(rows,1):
        for k in g:
            assert k not in ranks, k
            ranks[k] = i
    assert [k for k in ranks if type(k)==int]==list(range(1,5677))
    split = {M:['Me','Mo'],Q:['Qe','Qo'],'even n / odd n^n':['n','n^n'],
             'even n^n / odd n':['n^n','n']}
    programs = {b:tuple(ranks[x] for x in split.get(k,[k])) for b,d,k in read('indices')}
    assert len(programs)==2284
    if loops is None:
        assert set(r for p in programs.values() for r in p) | {ranks[i] for i in old} == set(ranks.values())
    return rows,ranks,programs,edges


def numerical(strict,examples,vectors,ids,rows):
    vs = {p:vectors[p] for p in strict}
    heights = s.layers(vs)
    blocks = s.blocks(vs,len(rows)+1)
    ordered = sorted(strict,key=ids.get)
    write('numerical','law numerical_block numerical_layer members shortest branch_ranks size_formulas',
          ((ids[p],blocks[p],heights[p],strict[p],examples[p],' '.join(map(str,p)),
            ' ; '.join(rows[k-1][1] for k in p)) for p in ordered))
    pairs = Counter()
    exceptions = []
    for j,p in enumerate(ordered):
        for q in ordered[:j]:
            signs = ''.join('A' if x>y else 'B' if x<y else '='
                            for x,y in zip(vs[q],vs[p]))
            if 'A' in signs and 'B' in signs:
                reason = 'crossing'
            elif '=' in signs:
                assert len(set(signs))>1
                reason = 'repeated tie'
            else:
                assert signs=='B'*12
                reason = 'strict'
            pairs[reason]+=1
            if reason!='strict':
                exceptions.append((ids[q],ids[p],reason,signs))
    write('incomparable','law_A law_B reason winners_mod_12',exceptions)
    print('Numerical order',max(blocks.values()),'blocks',max(heights.values()),'layers',pairs)


def build():
    OUT.mkdir(parents=True,exist_ok=True)
    rows,ranks,new,edges = catalog()
    write('branches','rank formula',((i,v) for i,(g,v) in enumerate(rows,1)))
    write('orbits','left relation right proof',edges)
    labels,rep,old = {},{},{}
    counts = Counter()
    for i,_,_,kind,_,size,b,keys,_ in read('laws'):
        p = tuple(ranks[int(k)] for k in keys.split())
        labels[p],rep[p],old[i] = kind,b,p
        counts[p] += int(size)
    for b,p in new.items():
        counts[p] += 1
        if p not in rep or len(b)<len(rep[p]):
            rep[p] = b
        labels.setdefault(p,'periodic branches' if len(p)>1 else 'numerical recurrence')
    vectors = {p:p*(12//len(p)) for p in counts}
    blocks = s.blocks(vectors,len(rows)+1)
    h = s.layers(vectors)
    keys = sorted(counts,key=lambda p:(h[p],vectors[p]))
    ids = {p:i for i,p in enumerate(keys,1)}
    write('remap','original_law law',((i,ids[p]) for i,p in old.items()))
    write('recurrences','program law branch_ranks index_from_two',
          ((b,ids[new[b]],' '.join(map(str,new[b])),k) for b,d,k in read('indices')))
    write('laws','law block layer family period members shortest branch_ranks formulas',
          ((ids[p],blocks[p],h[p],labels[p],len(p),counts[p],rep[p],
            ' '.join(map(str,p)),' ; '.join(rows[k-1][1] for k in p)) for p in keys))
    strict = Counter()
    examples = {}
    seen = Counter()
    with (gzip.open(BASE/'programs.csv.gz','rt') as src,
          (OUT/'programs.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',compresslevel=5,mtime=0) as buf,
          io.TextIOWrapper(buf) as out):
        reader = csv.reader(src)
        w = csv.writer(out,lineterminator='\n')
        w.writerow(next(reader))
        for b,d,a,e,r,k,i in reader:
            p = old[i] if i else new.get(b)
            if a=='yes':
                assert p
                strict[p]+=1
                examples.setdefault(p,b)
            if p:
                seen[p]+=1
            w.writerow([b,d,a,e,r,k,ids[p] if p else ''])
    assert seen==counts and counts.total()==2105799 and strict.total()==283278
    numerical(strict,examples,vectors,ids,rows)
    print(len(rows),'branches',len(ids),'laws',max(blocks.values()),'blocks',max(h.values()),'layers')
    print(len(strict),'numerical laws',sum(len(p)>1 for p in strict),'periodic')
    print(len(set(new.values())),'recurrence laws',len(set(new.values()) & set(old.values())),'also old')
    print(Counter(('transport' if type(p)==tuple else p,r) for a,r,b,p in edges))
    print([(ids[new[b]],new[b]) for b,d,k in read('indices') if d=='lists'])


if __name__ == '__main__':
    build()
