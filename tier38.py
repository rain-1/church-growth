"""Exact size 38. Run after extend.py 38 --jobs 12, or overlap via --follow."""
from collections import Counter,defaultdict
import csv
import gzip
import hashlib
from multiprocessing import Pool
from pathlib import Path
import signal
import sys
import time
import blc
import order34
import tier35
import tier37
from census32 import csvfile
from tier37 import show

OUT=Path('results/38')
SCAN=Path('work/scan38.csv')
N=blc.count('bits',38)
SPLIT=20_000_000
csv.field_size_limit(100_000_000)


def first(follow=False):
    total=0
    with SCAN.open('rb') as src:
        while total<N:
            chunk=src.readlines(1<<22)
            if chunk and not chunk[-1].endswith(b'\n'):
                src.seek(-len(chunk.pop()),1)
            if not chunk:
                if not follow:raise ValueError(f'truncated scan after {total}')
                time.sleep(1)
                continue
            for row in chunk:
                total+=1
                if row[39:41]!=b'no':
                    yield row.decode().rstrip().split(',')
        assert total==N and not src.read(1)


def describe():
    with open('work/details38','w') as out, Pool(9) as pool:
        terms=(b for b,t,_,_ in first('--follow' in sys.argv) if t=='yes')
        w=csv.writer(out,lineterminator='\n')
        for i,(b,d,a) in enumerate(pool.imap(order34.describe,terms,chunksize=128),1):
            w.writerow((b,d,*a))
            if i%500000==0:print(i,'profiles',flush=True)


class Timeout(Exception):pass


def second(b):
    def stop(*_):raise Timeout
    signal.signal(signal.SIGVTALRM,stop)
    signal.setitimer(signal.ITIMER_VIRTUAL,2)
    try:
        return tier37.second(b)
    except (Timeout,RecursionError,OverflowError):
        return 'open','budget','',''
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL,0)


def prepare():
    todo=[b for b,t,*_ in first('--follow' in sys.argv) if t=='open']
    print(len(todo),'initial',flush=True)
    with open('work/second38','w') as out, Pool(8) as pool:
        w=csv.writer(out,lineterminator='\n')
        for b,row in zip(todo,pool.imap(second,todo),strict=True):
            w.writerow((b,*row))
            out.flush()


def groups():
    d=defaultdict(list)
    with open('work/second38') as src:
        for b,t,*_ in csv.reader(src):
            if t=='open':
                d[tier35.simplify(blc.parse(b))].append(b)
    return d


if __name__=='__main__':
    for job in ('prepare','describe'):
        if job in sys.argv:globals()[job]()

def decisions():
    import dag38, families38, proof38, replay38
    with open('work/second38') as src:
        changes={b:(t,r,k,'',x) for b,t,r,k,x in csv.reader(src) if t!='open'}
    todo=groups()
    assert hashlib.sha256('\n'.join(map(blc.encode,todo)).encode()).hexdigest()==(
        '2d9921aeb25fae802302a47a55bf180a2c7edd1d2aca912025d45bbe24864d4c')
    with open('work/third38') as src:
        third={int(j):(t,r,k,x) for j,t,r,k,x in csv.reader(src)}
    div={j:n for j,n,*_ in replay38.proofs()}
    proofs={
        'reversal':[1,15,20,21,23,38,41,42,51,56,61,70,86,87,88,89,95,96,105,145,156,159,190,267],
        'erase':[5,8,9,36,37,368,369,370,371,372,383,384],
        'wrappers':[16,18,19,33,57,58,59,62,63,71,79,80,81,124,129,130,131,132,
                    *range(133,144),147,191,194,198,199,200,208,213,214,215,303,317,321,351],
        'probes':[3,4,24,25,26,27,28,90,91,92,93,118,119,120,121,127,210,211,212,
                  245,246,248,250,265,266,270,272,276,278,279,281,282,283,285,287,
                  304,305,320,322,329,332,357,358,359,364],
        'pair':[30,40,109,110,111,223,239,240,242,244,261,350]}
    manual={j:r for r,cases in proofs.items() for j in cases}
    for j,(g,bs) in enumerate(todo.items(),1):
        t,r,k,x=third[j]
        if t=='open':
            if j in div:
                t,r,k,x='no','lambweh',div[j],''
            elif j==366:
                assert len(bs)==1 and families38.forced(blc.parse(bs[0]))==0
                t,r,k,x='no','forced',0,''
            elif v:=dag38.decide(g) or families38.decide(g):
                t,r,k,x=v
            elif j in (43,125,224,316):
                t,r,k,x='no','shape-proof',3 if j==316 else 2,''
            else:
                t,r,k,x='yes',manual[j],2,''
        if t=='yes':
            for n in (0,1):
                assert (dag38.classify(g,n)=='+' or proof38.check(g,n) is True), (j,n)
        for b in bs:
            changes[b]=(t,r,k,'C'+str(j),x)
    return changes


def resolutions():
    assert __debug__
    OUT.mkdir(exist_ok=True,parents=True)
    changes=decisions()
    print(len(changes),Counter((t,r) for t,r,*_ in changes.values()),flush=True)
    with (OUT/'resolutions.csv').open('w') as extra:
        e=csvfile(extra,'case program always proof input detail')
        for b,(t,r,k,j,x) in sorted(changes.items()):
            e.writerow((j,b,t,r,k,x))


def publish():
    assert __debug__
    with (OUT/'resolutions.csv').open() as extra:
        rows=list(csv.DictReader(extra))
    changes={r['program'].encode():(','.join(r[x] for x in ('program','always','proof','input'))+'\n').encode()
             for r in rows}
    counts=Counter()
    peak=0
    with SCAN.open('rb') as src:
        for i,size in enumerate((SPLIT,N-SPLIT),1):
            with gzip.GzipFile(OUT/f'strict-{i}.csv.gz','wb',mtime=0,compresslevel=5) as dest:
                buf=bytearray(b'program,always,proof,input\n')
                for _ in range(size):
                    line=next(src)
                    if line[39:43]==b'open':line=changes.pop(line[:38])
                    if line[39:41]==b'no':
                        counts['no']+=1
                        peak=max(peak,int(line.rsplit(b',',1)[1]))
                    else:
                        assert line[39:42]==b'yes'
                        counts['yes']+=1
                    buf.extend(line)
                    if len(buf)>1<<20:
                        dest.write(buf)
                        buf.clear()
                dest.write(buf)
        assert not src.read(1) and not changes
    with (OUT/'summary.csv').open('w') as f:
        w=csvfile(f,'bits programs yes no open second_pass last_pass max_failure_witness')
        w.writerow((38,N,counts['yes'],counts['no'],0,len(rows),sum(bool(r['case']) for r in rows),peak))
    print(counts,peak)


if __name__=='__main__':
    if 'show' in sys.argv:
        for j,(g,bs) in enumerate(groups().items(),1):
            print(j,show(g),show(blc.parse(bs[0])))
    if 'publish' in sys.argv:
        resolutions()
        publish()
