"""Exactly 37 bits. Run extend.py 37 first on goblin."""
import csv
import hashlib
import json
import lift36
import proof37
from replay37 import CASES
import gzip
import io
from collections import Counter, defaultdict
from pathlib import Path
from multiprocessing import Pool

import atlas
import blc
import depth36
import diagonals
import head36
import higher
import numerals
import order34
import power35
import tier35
from census32 import csvfile
import hashlib
import json
import lift36
import proof37
from replay37 import CASES

OUT=Path('results/37')
SCAN=Path('work/scan37.csv')


def first():
    with SCAN.open() as src:
        yield from csv.reader(src)


def second(b):
    f=blc.parse(b)
    if b=='0100011010000110000001011100111101010':
        return 'open','skip','',''
    g=tier35.simplify(f)
    if (clock:=diagonals.tree_clock(f)) and clock.accepts_zero:
        return 'yes','tree-clock',2,''
    for n in (0,1,2):
        if (loop:=head36.pump((g,atlas.numeral(n)))):
            return 'no','head-cycle',n,' '.join(map(str,loop))
    t,r,k=higher.decide(f)
    if t!='open':
        return t,r,k,''
    if all(numerals.concrete(f,n,15000) is True for n in (0,1)):
        for rule,test in [('right-depth',depth36.right_depth),
                          ('reversal',depth36.reversal)]:
            if test(g):
                return 'yes',rule,2,''
    for n in range(2,10):
        result=power35.abstract(g,n)
        if result and result[0] in ('short','long','fork'):
            return 'no',result[0],n,''
    return tier35.decide(f)


def prepare():
    todo=[x[0] for x in first() if len(x)==4 and x[1]=='open']
    print(len(todo),'initial',flush=True)
    with open('work/second37','w') as out, Pool(8) as pool:
        w=csv.writer(out,lineterminator='\n')
        for b,row in zip(todo,pool.imap(second,todo),strict=True):
            w.writerow((b,*row))
            out.flush()


def describe():
    with open('work/details37','w') as out, Pool(11) as pool:
        terms=(x[0] for x in first() if len(x)==4 and x[1]=='yes')
        w=csv.writer(out,lineterminator='\n')
        for b,d,a in pool.imap(order34.describe,terms,chunksize=128):
            w.writerow((b,d,*a))


def pending():
    with open('work/second37') as src:
        groups=defaultdict(list)
        for b,t,*_ in csv.reader(src):
            if t=='open':
                groups[tier35.simplify(blc.parse(b))].append(b)
    return groups


def show(t):
    if type(t)==int:
        return str(t)
    if len(t)==1:
        return 'L'+show(t[0])
    return '('+show(t[0])+show(t[1])+')'


def certificate(j,g,bs):
    if j in CASES:
        assert len(bs)==1
        return 'no','lambweh',0,''
    if j in (33,34):
        return 'yes','three',0,''
    for b in bs:
        assert all(numerals.concrete(blc.parse(b),k,15000) is True for k in (0,1))
    if result:=proof37.infer(g):
        return result
    if j in (73,74,75,170):
        return 'no','long-countdown',2,''
    if j in (87,94,171):
        return 'no','odd-reversal',3,''
    if j in (8,9,24,25,70,71,77,86,89):
        branches,_=lift36.branches(g,'')
        assert branches
        for n in range(2,8):
            a=power35.abstract(g,n)
            if not (a and a[0]=='N') and numerals.concrete(g,n,30000) is not True:
                assert j in (24,77,86)  # the two-state orbits in note 65
        return 'yes','lift',8,' ; '.join(branches)
    for name,cases in [
            ('memory',(61,93,126,138,150,154)),
            ('rank',(97,139,140,141,177)),
            ('list-pair',(156,)),('four-phase',(172,)),
            ('diagonal-map',(27,185)),('fixed-probe',(182,))]:
        if j in cases:
            return 'yes',name,2,''
    return 'yes','reduction',2,''


def decisions():
    with open('work/second37') as src:
        changes={b:(t,r,k,'',x) for b,t,r,k,x in csv.reader(src) if t!='open'}
    groups=pending()
    assert hashlib.sha256('\n'.join(map(blc.encode,groups)).encode()).hexdigest()==(
        '29656355d8990dcb31e882589b03ecebfa2c0d62a681e5b835e49fc07e24b6ed')
    for j,(g,bs) in enumerate(groups.items(),1):
        t,r,k,x=certificate(j,g,bs)
        for b in bs:
            changes[b]=(t,r,k,'C'+str(j),x)
    return changes


def publish():
    assert __debug__
    OUT.mkdir(exist_ok=True,parents=True)
    changes=decisions()
    counts=Counter()
    print(Counter((t,r) for t,r,*_ in changes.values()),flush=True)
    peak=0
    with ((OUT/'strict.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as out,(OUT/'resolutions.csv').open('w') as extra):
        w=csvfile(out,'program always proof input')
        e=csvfile(extra,'case program always proof input detail')
        for b,t,r,k in first():
            if t=='open':
                t,r,k,j,x=changes[b]
                e.writerow((j,b,t,r,k,x))
            w.writerow((b,t,r,k))
            counts[t]+=1
            if t=='no':
                peak=max(peak,int(k))
    assert counts.total()==blc.count('bits',37) and not counts['open']
    with (OUT/'summary.csv').open('w') as dest:
        w=csvfile(dest,'bits programs yes no open second_pass last_pass max_failure_witness')
        w.writerow((37,counts.total(),counts['yes'],counts['no'],counts['open'],
                    len(changes),sum(bool(v[3]) for v in changes.values()),peak))
    print(counts,peak,flush=True)


if __name__=='__main__':
    import sys
    if 'prepare' in sys.argv:
        prepare()
    if 'describe' in sys.argv:
        describe()
    if 'show' in sys.argv:
        for j,(g,group) in enumerate(pending().items(),1):
            print(j,len(group),show(g),certificate(j,g,group))
    if 'publish' in sys.argv:
        publish()
