"""Random-access BLC enumeration and compact, ordered strict ledgers."""
from collections import Counter
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path
import sys

import blc
import extend


def size(n,k=0):
    return blc.count('bits',n,k)


def terms(n,start,stop,k=0):
    """The half-open interval of zero-based ranks in blc.generate order."""
    assert 0<=start<=stop<=size(n,k)
    if start==stop:return
    if n<=18:
        yield from blc.small('bits',n,k)[start:stop]
        return
    if n<=k+1:
        if not start:yield n-2
        start,stop=max(0,start-1),stop-1
    a=size(n-2,k+1)
    if start<a:
        for x in terms(n-2,start,min(a,stop),k+1):
            yield (x,)
    start,stop=max(0,start-a),stop-a
    for i in range(2,n-3):
        if stop<=0:return
        j=n-2-i
        w=size(j,k)
        count=size(i,k)*w
        if start<count:
            lo,offset=divmod(start,w)
            end=min(stop,count)
            hi=(end-1)//w
            for r,x in enumerate(terms(i,lo,hi+1,k),lo):
                for y in terms(j,offset if r==lo else 0,end-r*w if r==hi else w,k):
                    yield x,y
        start,stop=max(0,start-count),stop-count


def program(n,rank):
    return blc.encode(next(terms(n,rank,rank+1)))


def batch(job):
    n,a,b=job
    labels={}
    out=bytearray()
    pending=[]
    for r,f in enumerate(terms(n,a,b),a):
        try:
            row=extend.classify(f)
        except (RecursionError,OverflowError):
            row='open','resource',0
        out.append(labels.setdefault(row,len(labels)))
        if row[0]=='open':pending.append((r,blc.encode(f)))
    assert len(out)==b-a
    return list(labels),bytes(out),pending


def scan(n,jobs,block=8192):
    root=Path('work')
    root.mkdir(exist_ok=True)
    total=size(n)
    counts=Counter()
    labels={}
    tasks=((n,a,min(a+block,total)) for a in range(0,total,block))
    with (Pool(jobs) as pool,(root/f'codes{n}').open('wb') as dest,
          (root/f'open{n}').open('w') as todo):
        w=csv.writer(todo,lineterminator='\n')
        for i,(keys,data,pending) in enumerate(pool.imap(batch,tasks)):
            codes=bytes(labels.setdefault(key,len(labels)) for key in keys)
            for row,r in zip(keys,range(len(keys))):counts[row[0]]+=data.count(r)
            dest.write(data.translate(codes.ljust(256,b'\x00')))
            w.writerows(pending)
            if pending:todo.flush()
            if i%128==0:print(n,counts.total(),counts,flush=True)
        assert dest.tell()==counts.total()==total
    with (root/f'labels{n}').open('w') as f:
        csv.writer(f,lineterminator='\n').writerows(labels)
    print(n,'finished',counts,flush=True)


def rank(bits):
    """Inverse of program(), for a closed BLC program."""
    def visit(t,n,k):
        if type(t)==int:return 0
        offset=int(n<=k+1)
        if len(t)==1:return offset+visit(t[0],n-2,k+1)
        i=len(blc.encode(t[0]))
        j=n-2-i
        return (offset+size(n-2,k+1)+
                sum(size(a,k)*size(n-2-a,k) for a in range(2,i))+
                visit(t[0],i,k)*size(j,k)+visit(t[1],j,k))
    return visit(blc.parse(bits),len(bits),0)


def lookup(bits):
    root=Path('results')/str(len(bits))
    r=rank(bits)
    with gzip.open(root/'strict.bin.gz','rb') as src:
        src.seek(r)
        code=src.read(1)[0]
    with (root/'labels.csv').open() as f:
        row=next(t for t in csv.DictReader(f) if int(t['byte'])==code)
    if row['proof'] == 'by-rank':
        with (root/'by_rank.csv').open() as f:
            entry = next(t for t in csv.DictReader(f) if int(t['rank']) == r)
        assert entry['always'] == row['always']
        row = entry
    return r,row['always'],row['proof'],row['input']


if __name__=='__main__':
    if sys.argv[1]=='lookup':
        for b in sys.argv[2:]:print(b,*lookup(b))
    else:
        for n in sys.argv[1:]:scan(int(n),12)
