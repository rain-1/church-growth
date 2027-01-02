"""Whole normal forms only. The strict numeral archives are not inputs."""
from collections import Counter
import csv
from multiprocessing import Pool
import sys

import blc
import dag38
import demand517
import questions680
import quote679
import tail_flow
import word_budget33
from partial29 import display
from scan683 import OUT, size678
from tier35 import simplify


def search(t):
    variants = tuple(dict.fromkeys((simplify(t), t)))
    for u in variants:
        if p := tail_flow.find((u, tail_flow.tail_input(3)), 1, 1200):
            return "excluded", f"flow3-{p['k']}-{p['mode']}",u
        if p := word_budget33.fixed_map_size(u):
            return "below-two", "map-"+p,u
        if p := questions680.prove(u):
            return "primitive", f"questions-{p[0]}-{p[1]}",u
        for n in (6,7):
            if dag38.classify(u,n,6,2,2000,8) == "div":
                return "excluded", f"dag-{n}",u
        if all(quote679.prove(u,n,6,2,2000,forget=True) for n in (6,7)):
            return "primitive","quote6",u
    for u in variants:
        if tail_flow.analyze((u,tail_flow.tail_input(2)),2,6000,1):
            return "excluded","flow2-2-1",u
        for delay in (0,1,2):
            for parity in (0,1):
                if demand517.search(u,parity,1800,delay,full=True):
                    return "excluded",f"cycle-{delay}-{parity}",u
    return "open","unknown",variants[0]


def decide(row):
    t = blc.parse(row["program"])
    k,method,u = search(t)
    return row["rank"], row["program"], k, method, blc.encode(u)


def screen(n,pool):
    with (OUT/f"methods{n}.csv").open() as methods:
        expected = sum(int(r["count"]) for r in csv.DictReader(methods) if r["result"] == "open")
    with (OUT/f"stage{n}.csv").open() as f:
        rows = list(pool.imap(decide,csv.DictReader(f),8))
    if not expected or len(rows) != expected or len({b for _,b,*_ in rows}) != expected:
        raise ValueError(f"incomplete stage at {n} bits")
    write = size678.size652.write
    write(OUT,f"ledger{n}","rank,program,result,method,representative",rows)
    write(OUT,f"pending{n}","rank,program,source,reduct",(
        (i,b,display(blc.parse(b)),display(blc.parse(u)))
        for i,b,k,_,u in rows if k=="open"))
    print(n,Counter(r[2] for r in rows),flush=True)


if __name__ == "__main__":
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4, maxtasksperchild=100) as pool:
        for n in (map(int,sys.argv[2:]) if len(sys.argv)>2 else range(35,41)):
            screen(n,pool)
