"""Compare with the completed record atlas and audit all higher-order clocks."""
import csv
import gzip
import io
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

import blc
import carrier
import diagonals
import order34
import records
import tier35
from arithmetic import M, P, D, it, diagonal
from census32 import csvfile
from records import read
from tier37 import OUT, show

OLD=Path('results/final36')


def rows():
    with open('work/details37') as f:
        yield from csv.reader(f)
    for _,b,t,*_ in read(OUT/'resolutions.csv'):
        if t=='yes':
            _,kind,values=order34.describe(b)
            yield b,kind,*values


def prefix_case(row):
    b,d,*v=row
    if d=='profile' and all(x.isdigit() for x in v):
        return (max(map(int,v))-6)//5
    if d=='expr' and v[0].isdigit():
        return int(v[0])


def prefix(job):
    b,k=job
    try:
        return records.prefix((b,k))
    except (AssertionError,ValueError):
        return b,k,()


def prefixes():
    with Pool(10) as pool,open('work/prefix37','w') as out:
        w=csv.writer(out,lineterminator='\n')
        jobs=((row[0],k) for row in rows() if (k:=prefix_case(row)) is not None)
        for b,k,ks in pool.imap(prefix,jobs,chunksize=256):
            peak=max((k,*ks))
            if peak>k or not ks:
                w.writerow((b,k,' '.join(map(str,ks)),peak if ks else ''))


def signatures():
    ids=dict(read(OLD/'members.csv.gz'))
    out={}
    def insert(b,d,*v):
        if d=='missing' or prefix_case((b,d,*v)) is not None:
            return
        assert out.setdefault((d,*v),ids[b])==ids[b],(b,d,v,ids[b])
        assert int(ids[b])>10
    for sizes,path in [((33,34),'work/details'),((35,),'work/details35'),((36,),'work/details36')]:
        if Path(path).exists():
            with open(path) as f:
                for row in csv.reader(f):
                    insert(*row)
        else:
            for b in ids:
                if len(b) in sizes:
                    _,d,v=order34.describe(b)
                    insert(b,d,*v)
    return out


def match():
    sig=signatures()
    print('signatures',len(sig),flush=True)
    targets=set()
    with open('work/candidates37','w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        for b,d,*v in rows():
            if prefix_case((b,d,*v)) is None and (d,*v) not in sig:
                targets.add(tier35.simplify(blc.parse(b)))
                w.writerow((b,d,*v))
    print('reducts',len(targets),flush=True)
    with open('work/equal37','w') as dest,Pool(10,initializer=init,initargs=(targets,)) as pool:
        w=csv.writer(dest,lineterminator='\n')
        for hit in pool.imap(find,read(OLD/'members.csv.gz'),chunksize=512):
            if hit:
                w.writerow(hit)


def init(targets):
    global search
    search=targets


def find(row):
    b,j=row
    g=tier35.simplify(blc.parse(b))
    if g in search:
        return blc.encode(g),b,j


def limited(g):
    return any(all(carrier.infer(g,2,m,r,c,limited=True) in ('positive','zero')
                   for r in range(m)) for c in (True,False) for m in (1,2,6,12))


def feedback(f):
    """Recognize the three feedback operators, including arbitrary V seeds."""
    if len(f)!=2 or f[0]!=((0,(0,0)),):
        return
    t=f[1]
    if t==diagonal(((0,((0,1),0)),0)):
        return 'U','n'
    if t==diagonal(((((0,1),0),0),0)):
        return 'W','n'
    if not (type(t)==tuple and len(t)==1 and type(t[0])==tuple and len(t[0])==1):
        return
    from symbolic import app
    from pairs import clock
    body=t[0][0]
    if app(body) and body[1]==0 and app(body[0]) and body[0][0]==(0,1):
        if q:=clock(body[0][1]):
            return 'V',q


def seed_clock(f):
    """Transfer V's seed tree to the hereditary base comparator of note 42."""
    law=feedback(f)
    if law and law[0]=='V':
        q=f[1][0][0][0][1]
        return diagonals.tree_clock((D,diagonal((((q,1),0),0))))


def compare_feedback(f,g):
    """Eventual sign for strict feedback programs. None denotes no proof."""
    def key(t):
        law=feedback(t)
        if not law:
            return
        if law[0]=='V':
            clock=seed_clock(t)
            if clock.accepts_zero:
                return 2,clock
        else:
            return int(law[0]=='U'),None
    left,right=key(f),key(g)
    if not left or not right:
        return
    a,b=left[0],right[0]
    if a==b==2:
        return left[1].compare(right[1])
    return (a>b)-(a<b)


def audit(b,rule,detail):
    f=blc.parse(b)
    g=tier35.simplify(f)
    if rule=='carrier':
        if v:=feedback(f):
            rule,detail='feedback',','.join(v)
        elif limited(g):
            rule='limited'
        else:
            q=(M,P)
            assert g in [((it(diagonal(body),M,q),M),) for body in (((0,1),0),((1,0),0))]
            rule,detail='large-clock','n^(n*n)'
    if rule=='tree-clock':
        assert diagonals.tree_clock(f).accepts_zero
    return rule,show(g),detail


def publish():
    assert __debug__
    sig=signatures()
    constants={x:str(i) for i,x in enumerate([0,1,2,3,4,5,16,27,256,65536],1)}
    with open('work/prefix37') as src,(OUT/'exceptions.csv').open('w') as ex:
        w=csvfile(ex,'program tail_index prefix_indices peak_index')
        peaks={}
        for b,k,x,y in csv.reader(src):
            if not y:
                # Two huge constant programs (C33,C34) and M-iteration on I.
                assert b in ('0000010101110000111100001110101100010',
                             '0001000110011010000001110011100111010',
                             '0001000101101010000001110011100111010')
                continue
            w.writerow((b,k,x,y))
            peaks[b]=int(y)
    equal={}
    with open('work/equal37') as src:
        for g,a,j in csv.reader(src):
            assert equal.setdefault(g,(a,j))[1]==j
    updates={b:(c,r,x) for c,b,t,r,k,x in read(OUT/'resolutions.csv') if t=='yes'}
    counts=Counter()
    groups={}
    leaders={}
    with ((OUT/'growth.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,(OUT/'frontier.csv').open('w') as frontier,
          (OUT/'bounds.csv').open('w') as bounds,(OUT/'equal.csv').open('w') as matches):
        w=csvfile(out,'program record36')
        u=csvfile(frontier,'program kind case expression')
        h=csvfile(bounds,'case program reduct proof detail')
        e=csvfile(matches,'program previous record36')
        for b,d,*v in rows():
            c=''
            if (k:=prefix_case((b,d,*v))) is not None:
                j=constants.get(peaks.get(b,k))
            else:
                j=sig.get((d,*v))
            if d=='missing':
                c,r,x=updates.get(b,('','numerals',''))
                r,g,x=audit(b,r,x)
                if not c:
                    c=groups.setdefault((r,g),'G'+str(len(groups)+1))
                h.writerow((c,b,g,r,x))
                if r=='feedback':
                    assert x not in leaders
                    leaders[x]=b
            if not j and (old:=equal.get(blc.encode(tier35.simplify(blc.parse(b))))):
                a,j=old
                e.writerow((b,a,j))
            if not j:
                u.writerow((b,d,c,' ; '.join(v)))
            w.writerow((b,j))
            counts['matched' if j else d]+=1
    assert counts.total()==2358137
    assert set(leaders)=={'U,n','V,(n^n)','W,n'}
    podium=[blc.parse(leaders[x]) for x in ('V,(n^n)','U,n','W,n')]
    assert all(compare_feedback(f,g)==1 for f,g in zip(podium,podium[1:]))
    print(counts,leaders,flush=True)


if __name__=='__main__':
    import sys
    if 'prefix' in sys.argv:
        prefixes()
    if 'match' in sys.argv:
        match()
    if 'publish' in sys.argv:
        publish()
