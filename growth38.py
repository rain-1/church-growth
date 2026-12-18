"""Compare with the completed 37-bit record atlas and audit all higher-order clocks."""
import csv
import gzip
import io
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

import blc
import order34
import records
import tier35
from arithmetic import M, P, it
from census32 import csvfile
from records import read
from tier38 import OUT, show

OLD=Path('results/records37')


def rows():
    with open('work/details38') as f:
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
    with Pool(10) as pool,open('work/prefix38','w') as out:
        w=csv.writer(out,lineterminator='\n')
        jobs=((row[0],value) for row in rows() if (value:=prefix_case(row)) is not None)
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
        assert int(ids[b])>12
    for sizes,path in [((33,34),'work/details'),((35,),'work/details35'),((36,),'work/details36'),((37,),'work/details37')]:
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
    with open('work/candidates38','w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        for b,d,*v in rows():
            if prefix_case((b,d,*v)) is None and (d,*v) not in sig:
                targets.add(tier35.simplify(blc.parse(b)))
                w.writerow((b,d,*v))
    print('reducts',len(targets),flush=True)
    with open('work/equal38','w') as dest,Pool(10,initializer=init,initargs=(targets,)) as pool:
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



def audit(b,rule,detail):
    from growth37 import limited
    g=tier35.simplify(blc.parse(b))
    if rule=='carrier':
        if limited(g):
            rule='limited'
        else:
            h=( (0, (((0,1),1),)), )
            v=it(h,M)
            assert g[0] in (it(v,M),(it(h,P),M),(it(h,M,P),M),((v,M),M)) and len(g)==1
            rule='tower-pair'
    return rule,show(g),detail


def publish():
    assert __debug__
    sig=signatures()
    constants={x:str(i) for i,x in enumerate([0,1,2,3,4,5,16,27,256,19683,65536,3**27],1)}
    with open('work/prefix38') as src,(OUT/'exceptions.csv').open('w') as ex:
        w=csvfile(ex,'program tail_index prefix_indices peak_index')
        peaks={}
        for b,k,x,y in csv.reader(src):
            if not y:
                # Note 84 gives the eleven compressed prefix calculations.
                assert b in (
                    '00010101100110100001100000011101000110',
                    '00010101101000011000011100001110100010',
                    '00010101100110100000011100001110100010',
                    '00000100010110100010000001011111011010',
                    '00000101000110100000010111110110100010',
                    '00000101011100000010111011110101100010',
                    '00000101011100000010111110110101100010',
                    '00000101011100000011100111110101100010',
                    '00000101011100000011111001110101100010',
                    '00000101011100111000011011100000100010',
                    '00010001011000011010100000011100111010')
                continue
            w.writerow((b,k,x,y))
            peaks[b]=int(y)
    equal={}
    with open('work/equal38') as src:
        for g,a,j in csv.reader(src):
            assert equal.setdefault(g,(a,j))[1]==j
    updates={b:(c,r,x) for c,b,t,r,k,x in read(OUT/'resolutions.csv') if t=='yes'}
    counts=Counter()
    groups={}
    audited=Counter()
    with ((OUT/'growth.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,(OUT/'frontier.csv').open('w') as frontier,
          (OUT/'bounds.csv').open('w') as bounds,(OUT/'equal.csv').open('w') as matches):
        w=csvfile(out,'program record37')
        u=csvfile(frontier,'program kind case expression')
        h=csvfile(bounds,'case program reduct proof detail')
        e=csvfile(matches,'program previous record37')
        for b,d,*v in rows():
            c=''
            if (k:=prefix_case((b,d,*v))) is not None:
                j=constants.get(peaks.get(b,k))
            else:
                j=sig.get((d,*v))
            if d=='missing':
                c,r,x=updates.get(b,('','numerals',''))
                r,g,x=audit(b,r,x)
                audited[r]+=1
                if not c:
                    c=groups.setdefault((r,g),'G'+str(len(groups)+1))
                h.writerow((c,b,g,r,x))
            if not j and (old:=equal.get(blc.encode(tier35.simplify(blc.parse(b))))):
                a,j=old
                e.writerow((b,a,j))
            if not j:
                u.writerow((b,d,c,' ; '.join(v)))
            w.writerow((b,j))
            counts['matched' if j else d]+=1
    assert counts.total()==4383517
    print(counts,audited,flush=True)


if __name__=='__main__':
    import sys
    if 'prefix' in sys.argv:prefixes()
    if 'match' in sys.argv:match()
    if 'publish' in sys.argv:publish()
