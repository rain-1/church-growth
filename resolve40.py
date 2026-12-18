"""Finish the automatic passes and publish a compact strict ledger."""
from collections import Counter
import csv
import gzip
import json
from multiprocessing import Pool
import sys

import blc
import block40
import families40
import observe40
import ranges
import stack40
import tier35
from census40 import WORK,groups,out,point,rows,show


def probe(g,n):
    z=block40.classify(g,n,24)
    if z!='?':return z
    if n>=2 and (stack40.tail(g,n,True) or observe40.evaluate(g,n)):return '+'
    return point(g,n)


def investigate(g):
    try:
        signs=''
        for n in range(8):
            s=probe(g,n)
            if s=='-':return 'no','probe40',n,''
            signs+=s
        if signs=='++++++++':
            if stack40.prove(g):return 'yes','stack',8,''
            if observe40.prove(g):return 'yes','automaton',8,''
        for n in range(8,16):
            if block40.classify(g,n,24)=='-':return 'no','probe40',n,''
        return 'open','unresolved','',signs
    except (RecursionError,OverflowError):
        return 'open','resource','',''


def refine(n):
    with Pool(8) as pool,(WORK/f'refine{n}').open('w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        for i,v in enumerate(pool.imap(investigate,groups(n)),1):
            w.writerow((i,*v))
            dest.flush()


def supplement(g,b,signs):
    try:
        if len(signs)==8 and signs.startswith('++'):
            if rule:=families40.decide(g):return 'yes',rule,2,''
        f=blc.parse(b)
        if f!=g:
            for name,test in [('raw-stack',stack40.prove),('raw-automaton',observe40.prove)]:
                if test(f) and all(s=='+' or probe(f,i)=='+' for i,s in enumerate(signs)) and len(signs)==8:
                    return 'yes',name,8,''
    except (RecursionError,OverflowError):
        pass


def resolved(n):
    proofs={p[0]:p for file in ('div','head') for line in (WORK/f'{file}{n}').read_text().splitlines()
            if (p:=json.loads(line))}
    extra={}
    used=[]
    for (g,bs),(j,t,r,k,x) in zip(groups(n).items(),rows(WORK/f'refine{n}'),strict=True):
        witness=next((b for b,_ in bs if b in proofs),None)
        if witness:
            assert t!='yes'
            used.append(proofs[witness])
        for b,_ in bs:
            if witness:
                extra[b]=(j,'no','lambweh' if witness==b else 'same-reduct',proofs[witness][1],'' if witness==b else witness)
            elif t=='open' and (v:=supplement(g,b,x)):
                extra[b]=(j,*v)
            else:
                extra[b]=(j,t,r,k,x)
    with gzip.GzipFile(out(n)/'divergence.json.gz','wb',mtime=0) as f:f.write(json.dumps(used).encode())
    with (out(n)/'resolutions.csv').open('w') as f,(out(n)/'frontier.csv').open('w') as h:
        w=csv.writer(f,lineterminator='\n')
        u=csv.writer(h,lineterminator='\n')
        w.writerow('rank case program always proof input detail'.split())
        u.writerow('case program observed_0_to_7 original reduct'.split())
        for rank,b,t,r,k,x in rows(WORK/f'pass{n}'):
            j=''
            if t=='open':j,t,r,k,x=extra.pop(b)
            w.writerow((rank,j,b,t,r,k,x))
            if t=='open':
                g=blc.parse(b)
                u.writerow((j,b,x,show(g),show(tier35.simplify(g))))
    assert not extra


def publish(n):
    assert __debug__
    resolved(n)
    first=list(map(tuple,rows(WORK/f'labels{n}')))
    buf=bytearray((WORK/f'codes{n}').read_bytes())
    assert len(buf)==ranges.size(n)
    pending=sum(buf.count(i) for i,(t,*_) in enumerate(first) if t=='open')
    labels=list(first)
    stats=Counter()
    with (out(n)/'resolutions.csv').open() as f:
        for row in csv.DictReader(f):
            rank=int(row['rank'])
            assert ranges.program(n,rank)==row['program'] and first[buf[rank]][0]=='open'
            key=tuple(row[x] for x in ('always','proof','input'))
            if key not in labels:labels.append(key)
            buf[rank]=labels.index(key)
            stats[row['always']]+=1
    assert stats.total()==pending
    counts=Counter()
    high=0
    with (out(n)/'labels.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('byte always proof input programs'.split())
        for i,(t,r,k) in enumerate(labels):
            a=buf.count(i)
            if not a:continue
            counts[t]+=a
            if t=='no':high=max(high,int(k))
            w.writerow((i,t,r,k,a))
    assert counts.total()==len(buf) and counts['open']==stats['open']
    with gzip.GzipFile(out(n)/'strict.bin.gz','wb',mtime=0,compresslevel=6) as f:f.write(buf)
    with (out(n)/'summary.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('bits programs yes no open initial_open max_failure_witness'.split())
        w.writerow((n,len(buf),counts['yes'],counts['no'],counts['open'],pending,high))
    print(n,counts,stats,high,flush=True)


if __name__=='__main__':
    for n in map(int,sys.argv[2:]):globals()[sys.argv[1]](n)
