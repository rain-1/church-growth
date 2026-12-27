"""Audit eventual challengers to R without re-enumerating programs. Notes 264–267."""
import argparse
from collections import Counter
import csv
import gzip
from pathlib import Path
import re
import sys

import arrows41
import blc
import compose41
import race41
import ranges
import record_bound
import record_extra
from tier35 import simplify

ROOT=Path('results')
R='00010101011000000001010110111011010101010'
S='00010001101000010110110000101110100110110'
FIELDS='bits rank program section row strict proof comparison reason'.split()
STAGES=('strict41-transfer','strict42','strict42-next','strict42-round3',
        'strict42-round4','strict42-round5')

# This is an explicit budget audit, not a default for all positive rules.
# Stop if there is a new proof mechanism without an accounting argument.
GROUPS={
    'data': """native-direct native-reduction direct reduction cycle dag raw-dag
        late early-4-2 fold-4-2 fold-6-6 fold-8-12 hybrid stack peel reload
        transport long-K long-append tower-self bury zero-projection strip
        erase-last suffix countdown parity""",
    'columns': """powers nested-powers pairs pairs-power pair-I pair-map
        observations carrier automaton balanced double-copy memory maps
        pull-observe actions mixed""",
    'height': """levels rank-I rank-N rank-Z ranks long-clock word-I pull-levels
        drain-rank drain-weight drain-partial drain-strip drain-delay drain-inverse
        drain-compose drain-append drain-wave stages""",
    'orbits': """orbit orbit-weight orbit-reverse orbit-square orbit-pairs
        orbit-odd-pairs orbit-binder orbit-commute orbit-right orbit-suffix
        balance-slide balance-build balance-boundary balance-diagonal balance-drop
        balance-echo balance-fixed balance-grow balance-peel balance-send balance-undo""",
    'returns': """return-consume return-mirror return-surplus return-history
        return-runs return-neighbours return-peel return-copies packet-four packet-triple""",
    'source': """source-erase source-drop source-block source-letter source-pairs
        source-boxes source-transfer source-protect source-return source-reverse
        source-double source-fixed source-positive source-staircase source-large
        source-sandwich source-seed source-powers source-suffix source-squares""",
    'shorter':'transfer',
}
BUDGET={proof:key for key,proofs in GROUPS.items() for proof in proofs.split()}
INSPECT={'arrow','right','words'}
# Additional recipes for the selected 42-bit sources, by proof family.
# Each requires the corresponding strict proof on that exact source.
RECIPES={
    'positive42':'compressed-spine-1 composition-tree',
    'cancel42':'matched-reversals erased-diagonal',
    'diagonal42':'wrapped-probe zipped-stacks nested-suffix',
    'columns42':'one-more-operand',
    'flow42':'deferred-spine shrinking-function',
    'obstruction42':'fixed-probe rank-zero',
    'stack_round42':'paired-reset staircase-self double-constant double-feed alternating-k constant-probe',
    'descent_round42':'live-operand',
    'constant_round42':'constant-descent fixed-diagonal',
    'probe_round42':'lazy-power wrapper-induction lazy-zero',
    'record_extra':'erased-copy append-power',
}


def require(ok,detail):
    if not ok:
        raise ValueError(detail)


def read(path):
    with path.open() as stream:
        yield from csv.DictReader(stream)


def index(records,key):
    result={}
    for r in records:
        k=r[key]
        require(k not in result,('duplicate',key,k))
        result[k]=r
    return result


def first_order(g,proof):
    for t in (compose41.forms(g) if proof=='words' else (g,)):
        def passes(p):
            return arrows41.prove(t,parity=p,right=proof=='right',words=proof=='words',
                                  max_order=1)
        if passes(None) or (passes(0) and passes(1)):
            return True
    return False


def special(b,proof):
    if b==R:
        require(proof=='arrow' and ranges.rank(b)==212276627,'unexpected R')
        return 'reference','shifted-diagonal'
    g=simplify(blc.parse(b))
    if first_order(g,proof):
        return 'below','first-order-'+proof
    rule=record_bound.classify(g)
    return ('below',rule) if rule else ('pending','unbounded-by-audit')


def shorter_reducts(bits):
    # A cached transfer can have its representative in an earlier size.
    reducts=set()
    for size in range(41,bits+1):
        with gzip.open(ROOT/str(size)/'proofs.csv.gz','rt') as stream:
            for r in csv.DictReader(stream):
                if r['always']=='yes' and r['proof']=='transfer':
                    b=r['source']
                    require(len(b)<=40 and blc.encode(simplify(blc.parse(b)))==r['reduct'],r)
                    reducts.add(r['reduct'])
    return reducts


def archive(bits):
    """Count ordinary labels and reconstruct only the exceptional positions."""
    folder=ROOT/str(bits)
    labels={int(k):v for k,v in index(read(folder/'labels.csv'),'byte').items()}
    counts=Counter()
    groups=Counter()
    summary,=read(folder/'summary.csv')
    detailed={}
    if (folder/'by_rank.csv').exists():
        detailed=index(read(folder/'by_rank.csv'),'rank')
    selected=[]
    for code,r in labels.items():
        require(r['always'] in ('yes','no','open'),r)
        if r['always']=='open' or r['proof'] in INSPECT|{'by-rank'}:
            selected.append(code)
        elif r['always']=='yes':
            require(r['proof'] in BUDGET,r)
            groups[BUDGET[r['proof']]]+=int(r['programs'])
            if r['proof']=='transfer':
                selected.append(code)
    shorter=shorter_reducts(bits)
    pattern=re.compile(b'['+re.escape(bytes(selected))+b']')
    pending=[]
    out=[]
    total=0
    with gzip.open(folder/'strict.bin.gz') as stream:
        while chunk:=stream.read(2**20):
            counts.update(chunk)
            for match in pattern.finditer(chunk):
                rank=total+match.start()
                r=labels[chunk[match.start()]]
                if r['proof']=='by-rank':
                    item=detailed.pop(str(rank))
                    require(item['always']==r['always'],item)
                    if item['always']=='no':
                        continue
                    r=item
                if r['always']=='open':
                    pending.append(rank)
                    continue
                require(r['always']=='yes',r)
                b=ranges.program(bits,rank)
                require(len(b)==bits and ranges.rank(b)==rank,b)
                proof=r['proof']
                if proof=='transfer':
                    require(blc.encode(simplify(blc.parse(b))) in shorter,b)
                    continue
                elif proof in INSPECT:
                    verdict,why=special(b,proof)
                else:
                    require(proof in BUDGET,r)
                    verdict,why='below',BUDGET[proof]
                out.append((bits,rank,b,'archive','','yes',proof,verdict,why))
            total+=len(chunk)
    require(not detailed and counts=={k:int(v['programs']) for k,v in labels.items()},
            ('ledger mismatch',bits))
    require(total==ranges.size(bits)==int(summary['programs']) and int(summary['bits'])==bits,bits)
    stats=Counter()
    for k,n in counts.items():
        stats[labels[k]['always']]+=n
    require(all(stats[k]==int(summary[k]) for k in ('yes','no','open')),stats)
    require(groups.total()+len(out)==stats['yes'],(bits,groups,stats))
    return groups,stats,pending,out


def overlays(bits):
    """Join all surviving rows by rank AND source, retaining strict unknowns."""
    prev=list(race41.overlay(bits))
    saved=[r for r in read(ROOT/'race41.csv') if int(r['bits'])==bits]
    require([tuple(map(str,x)) for x in prev]==[tuple(r.values()) for r in saved],bits)
    sources=index(saved,'program')
    latest={}
    for b,r in sources.items():
        if r['status'] in ('yes','no'):
            latest[b]=dict(strict=r['status'],rule=r['rule'],method='race41')
    stages=('strict41-finish',) if bits==41 else STAGES
    for stage in stages:
        data=[r for r in read(ROOT/(stage+'.csv')) if int(r['bits'])==bits]
        batch=index(data,'program')
        expected={b for b in sources if b not in latest or latest[b]['strict']=='open'}
        if stage=='strict41-transfer':
            require(set(batch)<=expected,stage)
        else:
            require(set(batch)==expected,stage)
        for b,r in batch.items():
            require(r['rank']==sources[b]['rank'] and r['strict'] in ('yes','no','open'),r)
            latest[b]=r
    for i,r in enumerate(saved,1):
        b=r['program']
        s=latest[b]
        rank=int(r['rank'])
        require(ranges.program(bits,rank)==b and int(s.get('row',i))==i,b)
        if bits==42 and s['strict']=='open':
            hit=record_extra.prove(blc.parse(b))
            if hit:
                s=dict(s,strict=hit[0],method='record_extra',rule=hit[1])
        yield i,rank,b,r['status'],r['rule'],s


def compare(b,status,rule,s):
    if s['strict']=='no':
        return 'excluded','counterexample'
    if status in ('yes','conditional'):
        return 'below',rule
    if b==S:
        return 'below','swapped-216'
    if hit:=record_bound.classify(blc.parse(b)):
        return 'below',hit
    method=s['method']
    if (len(b)==42 and s['strict']=='yes'
            and s['rule'] in RECIPES.get(method,'').split()):
        # Recheck the hypotheses of the particular recipe, not just its name.
        from importlib import import_module
        mod=import_module(method)
        require(mod.prove(blc.parse(b))==('yes',s['rule']),b)
        return 'below','recipe-'+s['rule']
    return 'pending','unbounded-by-audit'


def audit(bits):
    groups,stats,pending,out=archive(bits)
    frontier=list(overlays(bits))
    require(pending==[rank for _,rank,*_ in frontier],bits)
    for i,rank,b,status,rule,s in frontier:
        v,why=compare(b,status,rule,s)
        out.append((bits,rank,b,'frontier',i,s['strict'],s['rule'],v,why))
    totals=Counter(below=groups.total(),excluded=stats['no'])
    totals.update(r[-2] for r in out)
    require(totals.total()==ranges.size(bits),totals)
    return groups,totals,out


def transfer():
    """Only retest old frontier rows at 43 and 44. No archive-wide claims."""
    for bits in (43,44):
        for _,rank,b,status,_,s in overlays(bits):
            if status=='open' and s['strict']!='no':
                yield bits,rank,b,s['strict'],record_bound.classify(blc.parse(b)) or ''


def lookup(b):
    """Use round five for the baseline, applying this note's 42-bit additions."""
    import census42_round5
    rank,status,proof,witness=census42_round5.lookup(b)
    if len(b)==42 and status=='open':
        hit=record_extra.prove(blc.parse(b))
        if hit:
            status,proof,*rest=hit
            witness=rest[0] if rest else ''
    return rank,status,proof,witness


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--csv',action='store_true',help='write every individually reviewed case')
    options.add_argument('--pending',action='store_true',help='write only possible challengers')
    options.add_argument('--transfer',action='store_true')
    options.add_argument('--bound',help='try the new upper bounds alone on a closed BLC program')
    options.add_argument('--lookup',help='strict status at 39–44 bits, with the new 42-bit proofs')
    args=parser.parse_args()
    if b:=args.bound:
        print(b,record_bound.classify(blc.parse(b)) or 'unknown')
        return
    if args.lookup:
        print(args.lookup,*lookup(args.lookup))
        return
    writer=csv.writer(sys.stdout,lineterminator='\n')
    if args.transfer:
        writer.writerow(['bits','rank','program','strict','bound'])
        writer.writerows(transfer())
        return
    if args.csv or args.pending:
        writer.writerow(FIELDS)
    for bits in (41,42):
        groups,totals,out=audit(bits)
        if args.pending:
            writer.writerows(r for r in out if r[-2]=='pending')
        elif args.csv:
            writer.writerows(out)
        else:
            print(bits,dict(groups),dict(totals))
            print('strict',dict(Counter(yes=groups.total(),no=totals['excluded'])
                                +Counter(r[5] for r in out if r[5]!='no')))
            print('remaining frontier rows',[r[4] for r in out if r[-2]=='pending'])


if __name__=='__main__':
    main()
