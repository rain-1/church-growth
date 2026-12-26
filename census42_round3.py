"""Strict round three, with the original source/rank join preserved."""
import argparse
from collections import Counter
import csv
import sys

import blc
import census42_next as previous
import escape42
import probe_round42
import stack_round42


METHODS = (escape42,stack_round42,probe_round42)
FIELDS = previous.FIELDS


def decide(t):
    return previous.decide(t,METHODS)


def audit(bits=42,replay=False):
    if replay:
        counts,earlier = previous.audit(bits,replay=True)
    else:
        counts,earlier = previous.prior(bits,False)
        earlier = [r for r in earlier if r[5]=='open']
    saved = [tuple(row.values()) for row in previous.archive.rows('strict42-next.csv')
             if int(row['bits'])==bits]
    width = len(FIELDS) if replay else 5
    if [tuple(map(str,r[:width])) for r in earlier]!=[r[:width] for r in saved]:
        raise ValueError(f'previous overlay mismatch at {bits}')
    out = []
    for r in saved:
        if r[5]!='open':
            if not replay:
                if r[5] not in ('yes','no'):
                    raise ValueError(r)
                counts['open']-=1
                counts[r[5]]+=1
            continue
        answer = decide(blc.parse(r[3]))
        counts['open']-=1
        counts[answer[0]]+=1
        out.append((*map(int,r[:3]),*r[3:5],*answer))
    if (len(out)!={42:94,43:539,44:1312}[bits] or counts['open']!=sum(r[5]=='open' for r in out)
            or counts.total()!=previous.archive.ranges.size(bits)):
        raise ValueError(f'census mismatch at {bits}')
    return counts,out


def lookup(b):
    rank,status,rule,witness = previous.lookup(b)
    if status!='open' or len(b)<42:
        return rank,status,rule,witness
    answer,_,method,value,_ = decide(blc.parse(b))
    return rank,answer,method or rule,value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv',action='store_true')
    parser.add_argument('--transfer',action='store_true')
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--lookup')
    opts = parser.parse_args()
    if opts.lookup:
        print(opts.lookup,*lookup(opts.lookup))
        return
    writer = csv.writer(sys.stdout,lineterminator='\n')
    if opts.csv:
        writer.writerow(FIELDS)
    for bits in ((42,43,44) if opts.transfer else (42,)):
        counts,out = audit(bits,opts.replay)
        if opts.csv:
            writer.writerows(out)
        else:
            print(bits,counts,'this round',Counter(r[5] for r in out))
            print('rules',Counter(r[7] for r in out if r[7]))
            print('all matches, exclusive matches',*previous.coverage(out))


if __name__=='__main__':
    main()
