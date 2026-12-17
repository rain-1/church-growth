"""Numerical growth order through 34 bits, retaining an explicit frontier."""
from collections import Counter
import csv
import gzip
import io
from multiprocessing import Pool
from pathlib import Path

import blc
import census32 as c
import indices
import lifts
import integrate as i
import scale as m
import strata as s
import towers as t

OUT = Path('results/34')
WIN = '000101011000011010000101101101010'


def describe(b):
    f = blc.parse(b)
    p = c.profile(f)
    if p:
        return b,'profile',tuple(map(s.render,p))
    try:
        expr=indices.extract(f)
    except c.UNKNOWN:
        k=lifts.model(f)
        return (b,'expr',(k,)) if k else (b,'missing',())
    return b,'expr',(indices.render(expr),)


def generate():
    with (gzip.open(OUT/'strict.csv.gz','rt') as f, Pool(8) as pool,
          open('work/details','w') as out):
        w=csv.writer(out,lineterminator='\n')
        programs=(b for b,d,r,k in csv.reader(f) if d=='yes')
        for b,d,terms in pool.imap(describe,programs,chunksize=256):
            w.writerow((b,d,*terms))


def details():
    with open('work/details') as f:
        yield from csv.reader(f)


def closed(k,e):
    n,p=m.X,s.P
    if k in ('((n+1)^(n+1))','((1+n)^(1+n))'):
        return s.law(m.const(6),m.ONE,m.times(s.PLUS,5))
    if 'iter' not in k:
        return i.score(i.polynomial(e))
    if k==i.block('(1+x0)'):
        return i.score(s.TWICE)
    exponent = {
        'iter(((n^n)-1), n, x0 -> (n*x0))':p,
        i.block('(x0*x0)'):s.Q,
        i.block('(n*(x0*n))'):s.linear(2,1),
        i.block('(n*(n*x0))'):s.linear(2,1),
        i.block('((n^n)*x0)'):m.add(m.mul(n,n),m.ONE),
        '(n^iter((n-1), n, x0 -> (n*x0)))':p,
    }.get(k)
    if exponent:
        return i.score(m.power(n,exponent))


def read(file):
    with (i.OUT/(file+'.csv')).open() as f:
        return list(csv.reader(f))[1:]


def merge():
    labels={v for j,v in read('branches')}
    old={k:r for b,j,r,k in read('recurrences')}
    seen=set(old)
    extra,loops={},{}
    for b,d,*vals in details():
        if d=='profile':
            if not all(v in labels for v in vals):
                for v,form in zip(vals,s.profile(blc.parse(b)),strict=True):
                    if v not in labels:
                        assert s.kind((form,))!='iterated growth'
                        extra[('profile',v)]=form
                        labels.add(v)
        elif d=='expr' and vals[0] not in seen:
            k=vals[0]
            seen.add(k)
            if k in (lifts.A,lifts.B,lifts.C,lifts.DPOWER):
                continue
            e=indices.extract(blc.parse(b))
            f=closed(k,e)
            if f:
                extra[k]=f
            elif (flat:=lifts.flatten(k)):
                loops[k]=flat
            elif 'x1' not in k and 'iter(iter' not in k:
                # Only use elementary clocks, one repeated update and one final tree.
                if any('iter' in indices.render(u[1]) for u in t.loops(e)):
                    continue
                if len(set(t.loops(e)))!=1:
                    continue
                _,_,seed,v,g=next(t.loops(e))
                while type(seed)==tuple and seed[0]=='iter' and t.rewrite(seed[4],seed[3],'x')==t.rewrite(g,v,'x'):
                    seed=seed[2]
                if 'iter' in indices.render(seed) or t.height(t.rewrite(g,v,'x'))<=0:
                    continue
                loops[k]=t.orbit(e)
    print(len(extra),'finite branches and',len(loops),'extra ordinary orbits',flush=True)
    rows,ranks,_,edges=i.catalog(extra,loops)
    lifts.extend(rows,seen)
    ranks={k:j for j,(g,_) in enumerate(rows,1) for k in g}
    by_label={v:j for j,(_,v) in enumerate(rows,1)}
    by_label.update({k[1]:ranks[k] for k in extra if type(k)==tuple})
    # Preserve the old numerical vectors by formula, including the list split.
    translated={j:by_label[v] for j,v in read('branches')}
    assert list(translated.values())==sorted(set(translated.values()))
    choose=lambda r:tuple(translated[j] for j in r.split())
    legacy={j:choose(r) for j,_,_,_,_,r,_ in read('numerical')}
    aliases={k:choose(r) for k,r in old.items()}
    for k in seen-set(old):
        if k in ranks:
            aliases[k]=(ranks[k],)
    def lookup(d,vals):
        if d=='profile':
            return tuple(by_label[v] for v in vals)
        if d=='expr':
            return aliases.get(vals[0])
    counts=Counter()
    examples={}
    for j,_,_,n,b,r,_ in read('numerical'):
        p=legacy[j]
        counts[p]+=int(n)
        examples[p]=b
    stats=Counter()
    with (OUT/'frontier.csv').open('w') as f:
        w=c.csvfile(f,'program status index_from_two')
        for b,d,*vals in details():
            p=lookup(d,vals)
            if p:
                counts[p]+=1
                examples.setdefault(p,b)
                stats[len(b),'placed']+=1
            else:
                why='compare' if vals else 'derive'
                w.writerow([b,why,vals[0] if vals else ''])
                stats[len(b),why]+=1
    vs={p:p*(12//len(p)) for p in counts}
    blocks=s.blocks(vs,len(rows)+1)
    levels=s.layers(vs)
    keys=sorted(vs,key=lambda p:(levels[p],vs[p]))
    ids={p:j for j,p in enumerate(keys,1)}
    print(stats,counts.total(),len(ids),max(levels.values()),max(blocks.values()))
    def write(name,header,records):
        with (OUT/(name+'.csv')).open('w') as f:
            c.csvfile(f,header).writerows(records)
    write('laws','law block layer members shortest branch_ranks size_formulas',
          ((ids[p],blocks[p],levels[p],counts[p],examples[p],' '.join(map(str,p)),
            ' ; '.join(rows[r-1][1] for r in p)) for p in keys))
    write('branches','rank size_formula',((j,v) for j,(_,v) in enumerate(rows,1)))
    write('orbits','left relation right proof',edges)
    write('remap','law32 law34',((j,ids[p]) for j,p in legacy.items()))
    with ((OUT/'members.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out, gzip.open(i.OUT/'programs.csv.gz','rt') as src):
        w=c.csvfile(out,'program law')
        for b,_,tag,_,_,_,j in csv.reader(src):
            if tag=='yes':
                w.writerow((b,ids[legacy[j]]))
        for b,d,*vals in details():
            w.writerow((b,ids.get(lookup(d,vals),'')))


if __name__=='__main__':
    import sys
    if '--reuse' not in sys.argv:
        generate()
    merge()
