"""Enumerate new sizes for the all-input numeral question alone."""
from collections import Counter
import argparse
import csv
from itertools import islice
from multiprocessing import Pool
from pathlib import Path

import arithmetic
import blc
import census32 as c
import numerals as nu


def classify(f):
    rule,k = nu.strict(f)
    if rule in c.SUCCESS:
        return 'yes',rule,k
    if rule!='open':
        return 'no',rule,k
    for i in range(6):
        if nu.concrete(f,i) is False:
            return 'no','shape',i
        if c.point(f,i)=='D':
            return 'no','diverges',i
    if all(nu.concrete(f,i) is True for i in (0,1)):
        schema = arithmetic.family(f)
        if schema:
            return 'yes',schema[0],2
        bad = arithmetic.failure(f)
        if bad:
            return 'no',bad[1],bad[0]
    return 'open',rule,k


def batch(terms):
    return [(blc.encode(f),*classify(f)) for f in terms]


def chunks(n):
    terms = blc.generate('bits',n)
    while group := list(islice(terms,256)):
        yield group


def scan(n,workers):
    folder = Path('work')
    folder.mkdir(exist_ok=True)
    counts = Counter()
    with Pool(workers) as pool, (folder/f'scan{n}.csv').open('w') as out:
        w = csv.writer(out,lineterminator='\n')
        for j,group in enumerate(pool.imap(batch,chunks(n))):
            w.writerows(group)
            counts.update(tag for b,tag,r,k in group)
            if j%1000==0:
                print(n,j,counts,flush=True)
    assert counts.total()==blc.count('bits',n)
    print(n,counts,flush=True)




def results(n):
    """Replay open rows only. Retain a small ledger of proof search costs."""
    import higher
    with open(f'work/scan{n}.csv') as src:
        for b,tag,rule,k in csv.reader(src):
            if tag=='open':
                tag,rule,k = higher.decide(blc.parse(b))
                yield b,tag,rule,k,1
            else:
                yield b,tag,rule,int(k),0


def publish(sizes):
    import gzip
    import io
    out=Path('results/34')
    out.mkdir(exist_ok=True,parents=True)
    with ((out/'strict.csv.gz').open('wb') as raw,
          gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=5) as buf,
          io.TextIOWrapper(buf) as ledger,
          (out/'resolutions.csv').open('w') as resolutions,
          (out/'summary.csv').open('w') as summary):
        table=c.csvfile(ledger,'program always proof input')
        extra=c.csvfile(resolutions,'program always proof input')
        stats=c.csvfile(summary,'bits programs yes no open second_pass max_failure_witness')
        for n in sizes:
            counts=Counter()
            peak=0
            for b,tag,r,k,second in results(n):
                table.writerow((b,tag,r,k))
                if second:
                    extra.writerow((b,tag,r,k))
                counts[tag]+=1
                counts['second']+=second
                if tag=='no':
                    peak=max(k,peak)
            size=blc.count('bits',n)
            assert sum(counts[x] for x in ('yes','no','open'))==size
            stats.writerow([n,size,counts['yes'],counts['no'],counts['open'],counts['second'],peak])
            print(n,counts,peak)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('bits',nargs='+',type=int)
    parser.add_argument('--jobs',type=int,default=9)
    parser.add_argument('--reuse',action='store_true')
    args = parser.parse_args()
    if not args.reuse:
        for n in args.bits:
            scan(n,args.jobs)
    if args.bits==[33,34]:
        publish(args.bits)
