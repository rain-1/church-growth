"""Replay the remaining 42-bit strict frontier and optionally test transfer."""
import argparse
from collections import Counter
import csv
import sys

import blc
import cancel42
import census41_finish as previous
import depth42
import negative42
import positive42

FIELDS = 'bits row rank program prior strict method rule input'.split()
METHODS = (positive42, depth42, cancel42, negative42)


def decide(t):
    answers=[]
    for mod in METHODS:
        result=mod.prove(t)
        if mod is positive42 and result is None:
            result=mod.prove_tail(t)
        if result is None:
            continue
        status, rule, *aux=result
        if status=='no':
            n,=aux
            if type(n)!=int or n<0:
                raise ValueError(result)
        elif status=='yes' and not aux:
            n=''
        else:
            raise ValueError(result)
        answers.append((status,mod.__name__,rule,n))
    if len({a[0] for a in answers})>1:
        raise ValueError((blc.encode(t),answers))
    return answers[0] if answers else ('open','','','')


def audit(bits=42):
    counts,replay=previous.audit(bits,transfer=True)
    saved=[list(r.values()) for r in previous.rows('strict41-transfer.csv') if int(r['bits'])==bits]
    if saved!=[list(map(str,x)) for x in replay]:
        raise ValueError(f'previous overlay mismatch at {bits}')
    inherited={r[3]:r[5] for r in replay}
    out=[]
    for i,(_,rank,_,b,prior) in enumerate(previous.sources(bits),1):
        if prior in ('yes','no') or b in inherited:
            continue
        answer=decide(blc.parse(b))
        out.append((bits,i,rank,b,prior,*answer))
        counts['open']-=1
        counts[answer[0]]+=1
    if len(out)!={42:394,43:917,44:2164}[bits] or counts.total()!=previous.ranges.size(bits):
        raise ValueError(f'incomplete coverage at {bits}')
    return counts,out


def lookup(b):
    rank,status,rule,value=previous.lookup(b)
    if status!='open' or len(b)<42:
        return rank,status,rule,value
    answer,_,method,witness=decide(blc.parse(b))
    return rank,answer,method or rule,witness


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv',action='store_true')
    parser.add_argument('--transfer',action='store_true',help='also try 43 and 44 bits')
    parser.add_argument('--archive',action='store_true',help='audit the packed 42-bit archive')
    parser.add_argument('--lookup')
    opts=parser.parse_args()
    if opts.lookup:
        print(opts.lookup,*lookup(opts.lookup))
        return
    if opts.archive:
        print('packed bytes and exceptions',previous.check_bytes(42),file=sys.stderr)
    writer=csv.writer(sys.stdout,lineterminator='\n')
    if opts.csv:
        writer.writerow(FIELDS)
    for bits in ((42,43,44) if opts.transfer else (42,)):
        counts,ledger=audit(bits)
        if opts.csv:
            writer.writerows(ledger)
        else:
            print(bits,counts)
            print('residual only',Counter(row[5] for row in ledger))
            print('methods',Counter(row[7] for row in ledger if row[7]))


if __name__=='__main__':
    main()
