"""Strict numeral census at 39 and 40 bits. No growth ranking."""
from collections import Counter,defaultdict
import csv
from multiprocessing import Pool
from pathlib import Path
import signal
import sys

import blc
import dag38
import families38
import proof38
import tier35
import tier38
from tier37 import show

WORK=Path('work')


def out(n):
    p=Path('results')/str(n)
    p.mkdir(exist_ok=True,parents=True)
    return p


def rows(path):
    with path.open() as src:yield from csv.reader(src)


def prior():
    old={}
    for size in (35,36,37,38):
        for c,b,t,r,k,x in list(rows(out(size)/'resolutions.csv'))[1:]:
            g=tier35.simplify(blc.parse(b))
            assert old.setdefault(g,(t,'transfer',k,b))[0]==t
    return old


def point(g,n):
    z=dag38.classify(g,n)
    if z!='?':return z
    return {True:'+',False:'-',None:'?'}[proof38.check(g,n)]


def extra(g):
    for i in (0,1):
        s=point(g,i)
        if s=='-':return 'no','prefix',i,''
        if s!='+':return
    return proof38.infer(g) or dag38.decide(g) or families38.decide(g)


def infer(b):
    g=tier35.simplify(blc.parse(b))
    if g in old:return old[g]
    result=tier38.second(b)
    if result[0]!='open':return result
    if (k:=families38.forced(blc.parse(b))) is not None:return 'no','forced',k,''
    def stop(*_):raise tier38.Timeout
    signal.signal(signal.SIGVTALRM,stop)
    signal.setitimer(signal.ITIMER_VIRTUAL,3)
    try:
        if r:=extra(g):return r
        return 'open','probe','', ''.join(point(g,i) for i in range(6))
    except (tier38.Timeout,RecursionError,OverflowError):
        return 'open','budget','',''
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL,0)


def prepare(n,jobs=9):
    global old
    old=prior()
    pending=list(rows(WORK/f'open{n}'))
    assert (WORK/f'labels{n}').exists()
    with Pool(jobs) as pool,(WORK/f'pass{n}').open('w') as dest:
        w=csv.writer(dest,lineterminator='\n')
        for (rank,b),r in zip(pending,pool.imap(infer,[b for _,b in pending]),strict=True):
            w.writerow((rank,b,*r))
            dest.flush()
    print(n,Counter(t for _,_,t,*_ in rows(WORK/f'pass{n}')),flush=True)


def groups(n):
    d=defaultdict(list)
    for rank,b,t,r,k,x in rows(WORK/f'pass{n}'):
        if t=='open':d[tier35.simplify(blc.parse(b))].append((b,x))
    return d


def display(n):
    for j,(g,bs) in enumerate(groups(n).items(),1):
        b,x=bs[0]
        print(j,len(bs),x or 'budget',show(g) if len(blc.encode(g))<=50 else show(blc.parse(b)))


if __name__=='__main__':
    for n in map(int,sys.argv[2:]):globals()[sys.argv[1]](n)
