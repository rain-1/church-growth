"""Strict round four. Rebuild the preceding joins and apply every new rule."""
import argparse
from collections import Counter
import csv
import sys

import blc
import census42_round3 as previous
import collapse42
import constant_round42
import descent_round42
import map_round42
import pairing42
import residue42


METHODS=(pairing42,collapse42,descent_round42,map_round42,constant_round42,residue42)
FIELDS=previous.FIELDS
base=previous.previous


def decide(t):
    return base.decide(t,METHODS)


def audit(bits=42,replay=False):
    counts,old=previous.audit(bits,replay)
    saved=[tuple(row.values()) for row in base.archive.rows('strict42-round3.csv')
           if int(row['bits'])==bits]
    if [tuple(map(str,r)) for r in old]!=saved:
        raise ValueError(f'round three mismatch at {bits}')
    ledger=[]
    for row in old:
        if row[5]!='open':
            continue
        answer=decide(blc.parse(row[3]))
        counts['open']-=1
        counts[answer[0]]+=1
        ledger.append((*row[:5],*answer))
    if (len(ledger)!={42:68,43:527,44:1249}[bits]
            or counts['open']!=sum(r[5]=='open' for r in ledger)
            or counts.total()!=base.archive.ranges.size(bits)):
        raise ValueError(f'census mismatch at {bits}')
    return counts,ledger


def lookup(b):
    rank,status,rule,witness=previous.lookup(b)
    if status!='open' or len(b)<42:
        return rank,status,rule,witness
    answer,_,method,value,_=decide(blc.parse(b))
    return rank,answer,method or rule,value


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv',action='store_true')
    parser.add_argument('--transfer',action='store_true')
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--lookup')
    opts=parser.parse_args()
    if opts.lookup:
        print(opts.lookup,*lookup(opts.lookup))
        return
    writer=csv.writer(sys.stdout,lineterminator='\n')
    if opts.csv:
        writer.writerow(FIELDS)
    for bits in ((42,43,44) if opts.transfer else (42,)):
        counts,out=audit(bits,opts.replay)
        if opts.csv:
            writer.writerows(out)
        else:
            print(bits,counts,'this round',Counter(r[5] for r in out))
            print('rules',Counter(r[7] for r in out if r[7]))
            print('all matches, exclusive matches',*base.coverage(out))


if __name__=='__main__':
    main()
