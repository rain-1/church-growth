"""Verify the high-order shortlist, inspect adjacent swaps and retain unknowns.

See reports 489 and 493. No classification by sampling the numerical output.
"""
import argparse
import csv
import gzip
import io

import blc
import ranges
import reset491
from partial29 import display
import tromp_ladder
from screen37 import simplify
from wild_scan import chunks, OUT
from wild_swap import classify


def rows(n):
    with gzip.open(OUT/f"orders{n}.csv.gz", "rt") as src:
        yield from csv.DictReader(src)


def route(t):
    if hit := classify(t):
        return hit[0]
    if t != reset491.R and (result := tromp_ladder.one_h(t)):
        return "one-H-" + result
    try:
        return reset491.classify(t) or "review"
    except (RecursionError, OverflowError):
        return "review"


def paired(b, c):
    # The two neighboring programs interchange the children of one node.
    if b == c or type(b) is int or type(c) is int or len(b)!=len(c):
        return False
    if len(b)==1:
        return paired(b[0], c[0])
    x,y=b
    u,v=c
    return (x==v and y==u) or (x==u and paired(y,v)) or (y==v and paired(x,u))


def audit(n, writer=None, review_file=None):
    with (OUT/f"scan{n}.csv").open() as f:
        scan = list(csv.DictReader(f))
    totals = [0]*4
    for task, row in zip(chunks(n), scan, strict=True):
        assert task == tuple(int(row[k]) for k in ("bits","start","stop"))
        hist = [int(row[k]) for k in ("pass","binder","bounded","miss")]
        assert min(hist)>=0 and sum(hist)==task[2]-task[1]
        totals = [a+b for a,b in zip(totals,hist,strict=True)]
    assert sum(totals) == ranges.size(n)
    with (OUT/f"routes{n}.csv").open() as f:
        _,route_row=csv.reader(f)
    bits,*hist=map(int,route_row)
    assert bits==n and min(hist)>=0 and sum(hist)==totals[0]
    prev,pt = -2,None
    high=[0,0]
    review=swaps=proved=0
    for r in rows(n):
        k,src=int(r["rank"]),r["program"]
        assert k>prev and r["code"]=="0"
        assert src==ranges.program(n,k)
        f=blc.parse(src)
        g=blc.parse(r["reduct"])
        assert len(r["reduct"])>=n and simplify(f)==g
        a,e,o=map(int,(r["plain"],r["even"],r["odd"]))
        level=max(a,e,o)
        assert level in (3,4) and (not a or not (e or o))
        high[level-3]+=1
        swap=k==prev+1 and paired(pt,f)
        swaps+=int(swap)
        rule=route(f)
        review+=int(rule=="review")
        proved+=int(rule in ("transformer","feedback","readout","reset","R","one-H-above"))
        if writer is not None:
            writer.writerow([n,k,rule,int(swap)])
        if rule == "review" and review_file is not None:
            review_file.writerow([n,k,src,display(f),a,e,o])
        prev,pt=k,f
    assert high==hist[-2:]
    return [n,sum(totals),*totals,hist[0],hist[1],sum(high),swaps,review,proved]


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int,nargs="*",default=list(range(38,47)))
    p.add_argument("--write",action="store_true",help="replace the combined table and classifications")
    args=p.parse_args()
    header="bits programs retained binder bounded miss shorter unrouted high swaps review special".split()
    if args.write and args.sizes!=list(range(38,47)):
        p.error("use the entire interval with --write")
    outputs={k:io.StringIO() for k in ("routing","review","summary")}
    w,rev,summ=(csv.writer(f,lineterminator="\n") for f in outputs.values())
    w.writerow(["bits","rank","method","swap_with_previous_rank"])
    rev.writerow(["bits","rank","program","term","plain","even","odd"])
    data=[audit(n,w,rev) for n in args.sizes]
    summ.writerows([header,*data])
    if args.sizes==list(range(38,47)):
        for name,f in outputs.items():
            path=OUT/(name+".csv")
            if args.write:
                path.write_text(f.getvalue())
            else:
                assert path.read_text()==f.getvalue(),name
    print(*header)
    for r in data:
        print(*r)
    print("total",*(sum(c) for c in list(zip(*data))[1:]))
