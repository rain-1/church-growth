"""Eliminate counted iterations by reducing open terms to a fixed point."""
import csv
from functools import lru_cache
from pathlib import Path

import blc
from symbolic import I, app, lam, free, replace, small
import argparse
import io
import gzip
from ait_replay import output
from ranges import program

OUT = Path("results/unrouted")
X = "n"
PEAKS = (25747952,27305587,33137009,33137108,34778934,34778952,34822440,35657175)


def number(t,d):
    return t==d or (app(t) and number(t[0],d) and number(t[1],d))


def collapse(t, levels=2, budget=240, parity=None):
    """The input is free variable zero. Every return is convertible for n>=2."""
    fuel=budget
    @lru_cache(1024)
    def norm(u,d,h):
        nonlocal fuel
        for _ in range(35):
            if fuel<=0 or not small(u,480):
                break
            v=step(u,d,h)
            if v==u:
                break
            u=v
        return u

    def step(u,d,h):
        nonlocal fuel
        fuel-=1
        if fuel<0 or type(u)==int or number(u,d):
            return u
        if lam(u):
            return (step(u[0],d+1,h),)
        f,x=u
        if lam(f):
            v=replace(f[0],x)
            return v if small(v,720) else u
        if number(f,d) and lam(x) and (x==I or not free(x[0])):
            return x
        if h and app(f) and number(f[0],d) and not number(f,d):
            # N T X. For the first j with T^(j+1) X = T^j X,
            # n>=2 guarantees at least j iterations (j <= 2).
            y=x
            prev=None
            for j in range(3):
                if fuel<=0 or not small(y,480):
                    break
                z=norm((f[1],y),d,h-1)
                if z==y:
                    return y
                if parity is not None and prev is not None and z==prev:
                    return y if j%2==parity else z
                prev,y=y,z
        v=step(f,d,h)
        if v!=f:
            return v,x
        return f,step(x,d,h)
    try:
        return norm(t,0,levels)
    finally:
        norm.cache_clear()


def show(t):
    if t==0:
        return X
    return "("+show(t[1])+"^"+show(t[0])+")"


def prove(b,parity=None):
    for depth in range(0 if parity is None else 1,4):
        t=collapse((b,0),depth,parity=parity)
        if number(t,0):
            return depth,show(t)
        if t==I or (lam(t) and lam(t[0]) and lam(t[0][0])):
            return depth,"miss"
        if lam(t) and not free(t[0]):
            return depth,"at-most-zero"
        if not free(t):
            return depth,"constant"


def replay(write=False):
    with (OUT/"open38.csv").open() as f:
        rows=list(csv.DictReader(f))
    data,remaining=io.StringIO(),io.StringIO()
    yes,no=(csv.writer(f,lineterminator="\n") for f in (data,remaining))
    yes.writerow(["rank","program","term","split","depth_even","even","depth_odd","odd"])
    no.writerow(["rank","program","term"])
    found={}
    for row in rows:
        k=int(row["rank"])
        assert program(38,k)==row["program"]
        b=blc.parse(row["program"])
        fixed=prove(b)
        even,odd=(fixed,fixed) if fixed else (prove(b,0),prove(b,1))
        if not even or not odd:
            no.writerow(row.values())
            continue
        yes.writerow([*row.values(),int(not fixed),*even,*odd])
        found[k]=even[1],odd[1]
        for n in (2,3):
            typ=found[k][n%2]
            expected={"n":n,"(n^n)":n**n,"((n^(n^n))^n)":n**(n**(n+1))}.get(typ)
            if expected is not None and expected<=256:
                assert output(b,n,limit=250000)==expected, (k,n)
    for k in PEAKS:
        target="((n^(n^n))^n)" if k==33137009 else "(n^n)"
        assert found[k]==(target,target)
    for name,obj in [("collapse38",data),("remaining38",remaining)]:
        path=OUT/(name+".csv")
        if write:
            path.write_text(obj.getvalue())
        else:
            assert path.read_text()==obj.getvalue()
    print(len(rows),len(found),len(rows)-len(found))


def observations(src=None):
    """Finite observations never participate in a proof."""
    path=OUT/"observations38.csv.gz"
    with (OUT/"open38.csv").open() as f:
        keys=[row["rank"] for row in csv.DictReader(f)]
    wanted=set(keys)
    if src:
        with open(src) as f, path.open("wb") as target, gzip.GzipFile(
                "","wb",fileobj=target,mtime=0) as out:
            out.write(("rank,"+",".join(map(str,range(33)))+"\n").encode())
            for line in f:
                if line.partition(",")[0] in wanted:
                    out.write(line.encode())
    with gzip.open(path,"rt") as f:
        reader=csv.reader(f)
        assert next(reader)==["rank",*map(str,range(33))]
        data=list(reader)
    assert [r[0] for r in data]==keys and all(len(r)==34 for r in data)
    peaks={int(r[0]):max([int(x) for x in r[1:] if x.isdigit()]+[-1]) for r in data}
    assert max(peaks.values())==256 and tuple(k for k in peaks if peaks[k]==256)==PEAKS
    with (OUT/"remaining38.csv").open() as f:
        left=[peaks[int(r["rank"])] for r in csv.DictReader(f)]
    assert (len(left),sum(v>=0 for v in left),sum(v>0 for v in left),max(left))==(955,587,220,32)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write",action="store_true")
    args.add_argument("--observations",help="extract observer rows from the full scan in 498")
    opts=args.parse_args()
    replay(opts.write)
    observations(opts.observations)
