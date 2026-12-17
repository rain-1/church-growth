"""Strict numeral census at exactly 35 bits. Run extend.py 35 first."""
import csv
import gzip
import io
from collections import Counter
from pathlib import Path
from multiprocessing import Pool

import blc
import higher
import normal_size
import numerals
import order34
import pairs
import power35
import probes
from arithmetic import M, P, R, K, KM, KZ, D, I, Z, APPEND, it, diagonal
from census32 import csvfile
from symbolic import app, lam, replace, small

OUT=Path('results/35')


def reduce_pass(f):
    if app(f) and lam(f[0]):
        return replace(f[0][0],f[1])
    return f if type(f)==int else tuple(map(reduce_pass,f))


def simplify(f):
    for _ in range(12):
        g=reduce_pass(f)
        if not small(g,80) or g==f:
            break
        f=g
    return f


def family(f):
    """Map syntax to the positive-tail derivations in note 44."""
    if f==I:
        return 'identity','n'
    if not lam(f):
        return
    b=f[0]
    for step in [diagonal((1,(2,0))),diagonal((2,(1,0)))]:
        for seed,k,rule in [((1,0),1,'2*n'),(0,(1,1),'n^n+1')]:
            if b==(it(step,seed,k),):
                return 'compose',rule
        if b==((1,it(step,0,1)),):
            return 'compose','n*(n+1)'
    x=it(R,M)
    if b==it(D,x):
        return 'reverse-pair','F^n(n)'
    if b in (((x,x),M),((x,D),M)):
        return 'reverse-pair','n^(n^n)'
    if b==(it(R,I),((1,1),)):
        return 'reverse','n^n'
    if b==it(D,it(K,Z)):
        return 'strip','0'
    if b in [it(step,it(K,M)) for step in [((0,(2,)),),((0,Z),),((0,(0,0)),)]]:
        return 'strip','n'
    if b==it((M,D),it(K,M)):
        return 'strip','F^(n*n-n)(n)'
    if b==it((it(0,I,1),),((1,(1,)),)):
        return 'strip','0'
    if b==(it((it(0,1,1),),K),I):
        return 'strip','n'
    if b==it(((0,(((0,K),0),0)),),M):
        return 'strip','n'
    if b==it((it(((1,(1,)),),I,1),),M):
        return 'strip','0'
    if b==(it(((0,Z),),(M,K)),M):
        return 'strip','0'
    if b==((it((M,((0,K),)),M),M),M):
        return 'strip','n'
    if b==(it(higher.DOUBLE,KM),I):
        return 'pair-fixed','n'
    if b==it((((0,((0,1),)),KZ),),M):
        return 'list-drop','iter(n,n,x -> U(x,x-3,x))'
    if b==(it(diagonal(((1,I),2)),I),M):
        return 'append','T(n-1)'
    if b==(it(((0,(((0,1),0),)),),I),M):
        return 'mutual','n'




def decide(f):
    if app(f):
        g=(f[0],simplify(f[1]))
        for v in (f,g):
            witness=blc.run(v,150,20000)
            if witness.status in ('pump','loop'):
                return 'no','head-'+witness.status,0,''
        try:
            if normal_size.stack(f,4000).bits==4:
                return 'yes','closed-I',0,'n'
        except (normal_size.Limit,RecursionError):
            pass
    if lam(f) and blc.encode(f[0])=='010001101000011000011100111000110':
        return 'no','absorber-36',0,''
    g=simplify(f)
    if lam(g) and app(g[0]) and g[0][1]==I and app(g[0][0]) and g[0][0][1]==K:
        if pairs.clock(g[0][0][0]):
            return 'no','extra-binders',2,''
    for n in range(2,7):
        a=power35.abstract(g,n,8,6)
        if a and a[0] in ('short','long','fork'):
            return 'no',a[0],n,''
    if not all(numerals.concrete(f,n) is True for n in (0,1)):
        return 'open','prefix','',''
    if ans:=probes.infer(g):
        return 'yes','observations',2,ans
    if ans:=pairs.extract(g):
        return 'yes','pairs',2,' ; '.join(ans)
    if ans:=family(g):
        return 'yes',ans[0],2,ans[1]
    return 'open','unknown','',''


def second():
    updates={}
    hard=0
    with open('work/scan35.csv') as src:
        rows=[r for r in csv.reader(src) if r[1]=='open']
    for line in rows:
        b,t,_,_=line
        if t!='open':
            continue
        f=blc.parse(b)
        v,r,k=higher.decide(f)
        name=''
        expr=''
        if v=='open':
            hard+=1
            name='O'+str(hard)
            v,r,k,expr=decide(f)
        updates[b]=(v,r,k,name,expr)
    return updates


def publish():
    OUT.mkdir(exist_ok=True,parents=True)
    changes=second()
    print(Counter((t,r) for t,r,k,j,e in changes.values()),flush=True)
    counts=Counter()
    peak=0
    with ((OUT/'strict.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out, open('work/scan35.csv') as src,
          (OUT/'resolutions.csv').open('w') as second_file):
        w=csvfile(out,'program always proof input')
        extra=csvfile(second_file,'case program always proof input index')
        for b,t,r,k in csv.reader(src):
            if t=='open':
                t,r,k,j,e=changes[b]
                extra.writerow((j,b,t,r,k,e))
            w.writerow((b,t,r,k))
            counts[t]+=1
            if t=='no':
                peak=max(peak,int(k))
    assert counts.total()==blc.count('bits',35)
    with (OUT/'summary.csv').open('w') as dest:
        w=csvfile(dest,'bits programs yes no open second_pass last_pass max_failure_witness')
        w.writerow((35,counts.total(),counts['yes'],counts['no'],counts['open'],
                    len(changes),sum(bool(v[3]) for v in changes.values()),peak))
    print(counts,peak,flush=True)


def describe():
    with gzip.open(OUT/'strict.csv.gz','rt') as src, Pool(9) as pool, open('work/details35','w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        terms=(b for b,t,r,k in csv.reader(src) if t=='yes')
        for b,kind,forms in pool.imap(order34.describe,terms,chunksize=256):
            w.writerow((b,kind,*forms))


if __name__=='__main__':
    publish()
    describe()
