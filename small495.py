"""Follow-up to 495 on the smallest size, from the two native passes."""
from collections import Counter
import csv
import gzip
from pathlib import Path
import signal
import argparse
import subprocess
import portfolio495
import reject33
import io
import close37
import frontier37
import head_models
import spine_tail
import time

import blc
import partial37
import ranges
import screen37
from candidates35_grammar import grammar
from partial29 import display

WORK = Path("work/unknown")
OUT = Path("results/unrouted")


def follow(s,t,seconds=1):
    b = blc.parse(s)
    r = blc.parse(t)
    if screen37.simplify(b) != r:
        raise ValueError(s)
    def attempt():
        signal.signal(signal.SIGPROF, partial37.stop)
        signal.setitimer(signal.ITIMER_PROF, seconds)
        if grammar(b):
            return "grammar"
        label=screen37.bound(r)
        if label!="open":
            return "screen-"+label
        status, rule=partial37.bound_row({"program":s,"rep":t})
        if status!="?":
            return "tail-"+rule
        return "open"
    try:
        try:
            return attempt()
        finally:
            signal.setitimer(signal.ITIMER_PROF,0)
    except (TimeoutError,RecursionError,OverflowError):
        return "open"


def lead(n=38):
    with (gzip.open(WORK/f"{n}.csv.gz","rt") as terms,
          gzip.open(WORK/f"proof{n}.csv.gz","rt") as quick,
          gzip.open(WORK/f"deep{n}.csv.gz","rt") as deep):
        for r,q,d in zip(csv.DictReader(terms), csv.reader(quick), csv.reader(deep),strict=True):
            rank,src,rhs=r["rank"],r["program"],r["reduct"]
            if q[0]!=rank or d[0]!=rank:
                raise ValueError(rank)
            if (src!=ranges.program(n,int(rank)) or
                    blc.encode(screen37.simplify(blc.parse(src)))!=rhs):
                raise ValueError(src)
            if q[1]=="-1" and d[1]=="-1":
                yield rank,src,rhs


def discover():
    """Look for proofs. The archived replay avoids discovery timeouts."""
    start=time.monotonic()
    with (WORK/"fresh.csv").open("w") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow(["rank","method"])
        counts=Counter()
        for i,(r,s,t) in enumerate(lead(),1):
            rule=follow(s,t)
            if rule=="open":
                rule=fallback(blc.parse(s))
            out.writerow([r,rule])
            counts[rule.split("-")[0]]+=1
            if i%1000==0:
                f.flush()
                print(i,round(time.monotonic()-start),counts,flush=True)
        print(i,round(time.monotonic()-start),counts,flush=True)


FLOW = ((1,5,1),(2,5,0),(3,5,1),(4,4,0),(4,4,1),(5,6,1),(5,6,0),(6,6,1))


def extended(s,t):
    trial = subprocess.run([portfolio495.EXE,"5","6","3"], input=f"0,{s},{t}\n",
                           capture_output=True, text=True, check=True)
    _,policy,flip,cap,states = trial.stdout.strip().split(",")
    if policy=="5":
        return f"extra:{flip}:{cap}:{states}"


def fallback(b):
    for d in range(6):
        if head_models.analyze(b,d,600,0):
            return "head-"+str(d)
    for k,g in (("lookup",frontier37.lookup),("further",close37.further)):
        try:
            signal.signal(signal.SIGPROF,partial37.stop)
            try:
                signal.setitimer(signal.ITIMER_PROF,0.04)
                rule=g(b)
            finally:
                signal.setitimer(signal.ITIMER_PROF,0)
        except (TimeoutError,RecursionError,OverflowError):
            continue
        if rule!="?":
            return k+"-"+rule
    if hit:=extended(blc.encode(b),blc.encode(screen37.simplify(b))):
        return hit
    for k,m,mode in FLOW:
        if reject33.flow(b,k,m,2500,mode):
            return f"flow-{k}-{m}-{mode}"
    for j in range(12):
        try:
            count=spine_tail.trace(b,*spine_tail.POLICIES[j])
        except (spine_tail.Unknown,RecursionError):
            continue
        return f"spine-{j}-{count}"
    return "open"


def check(method,s,t):
    b=blc.parse(s)
    k,_,why=method.partition("-")
    if method.startswith("extra:"):
        return extended(s,t)==method
    if k=="flow":
        args=tuple(map(int,why.split("-")))
        if args not in FLOW:
            return False
        depth,m,mode=args
        return reject33.flow(b,depth,m,2500,mode)
    if k=="grammar":
        return grammar(b)
    if k=="screen":
        return why!="open" and screen37.bound(blc.parse(t))==why
    if k=="tail":
        status,rule=partial37.bound_row({"program":s,"rep":t})
        return status!="?" and rule==why
    if k=="head":
        return head_models.analyze(b,int(why),600,0)
    if k=="lookup":
        return why!="?" and frontier37.lookup(b)==why
    if k=="further":
        return why!="?" and close37.further(b)==why
    if k=="spine":
        j,count=map(int,why.split("-"))
        return spine_tail.trace(b,*spine_tail.POLICIES[j])==count
    return False


def replay():
    counts=Counter()
    pending=io.StringIO()
    w=csv.writer(pending,lineterminator="\n")
    w.writerow(["rank","program","term"])
    with gzip.open(OUT/"follow38.csv.gz","rt") as f:
        for i,((r,s,t),row) in enumerate(zip(lead(),csv.DictReader(f),strict=True),1):
            method=row["method"]
            if row["rank"]!=r:
                raise ValueError(r)
            if method=="open":
                w.writerow([r,s,display(blc.parse(s))])
            elif not check(method,s,t):
                raise ValueError((r,method))
            counts[method.split(":")[0].split("-")[0]]+=1
            if i%5000==0:
                print(i,counts,flush=True)
    if (OUT/"open38.csv").read_text()!=pending.getvalue():
        raise ValueError("open cases")
    print(i,counts)


def pack(files):
    """Combine successful methods in priority order, retaining every open rank."""
    rows={}
    for path in files:
        with open(path) as f:
            for r in csv.DictReader(f):
                if r["method"]!="open":
                    rows.setdefault(r["rank"],r["method"])
    OUT.mkdir(exist_ok=True,parents=True)
    counts=Counter()
    with ((OUT/"follow38.csv.gz").open("wb") as file,
          gzip.GzipFile("","wb",fileobj=file,mtime=0) as out,
          (OUT/"open38.csv").open("w") as pending):
        out.write(b"rank,method\n")
        w=csv.writer(pending,lineterminator="\n")
        w.writerow(["rank","program","term"])
        for r,s,t in lead():
            method=rows.pop(r,"open")
            out.write(f"{r},{method}\n".encode())
            counts[method.split(":")[0].split("-")[0]]+=1
            if method=="open":
                w.writerow([r,s,display(blc.parse(s))])
    if rows:
        raise ValueError("unexpected source")
    print(counts)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    opts=p.add_mutually_exclusive_group()
    opts.add_argument("--discover",action="store_true",help="new search in work/unknown/fresh.csv")
    opts.add_argument("--pack",nargs="+",help="combine rank,method CSVs into the archive before replay")
    args=p.parse_args()
    if not args.pack:
        portfolio495.compile_cpp()
    if args.discover:
        discover()
    elif args.pack:
        pack(args.pack)
    else:
        replay()
