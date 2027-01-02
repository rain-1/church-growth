"""Second search on the reduced 35–40 bit family. See report 683."""
from collections import Counter
import csv
from multiprocessing import Pool
import sys

import blc
import contracts667
import quote679
import raised490
import tail_flow
from scan683 import OUT, size678


def deeper(u):
    if raised490.recognize(u):
        return "excluded","moving490"
    if contracts667.prove(u):
        return "primitive","arrows"
    if p := tail_flow.find((u, tail_flow.tail_input(5)), 3, 3000):
        return "excluded",f"flow5-{p['k']}-{p['mode']}"
    for cap,mod in ((8,6),(12,12)):
        if all(quote679.prove(u,n,cap,mod,2500,forget=True) for n in range(cap,cap+mod)):
            return "primitive", f"quote-{cap}-{mod}"
    if tail_flow.analyze((u,tail_flow.tail_input(2)),3,10000,2):
        return "excluded","flow2-3-2"
    return "open","unknown"


def main(workers):
    solved = {}
    with Pool(workers, maxtasksperchild=80) as pool:
        for n in range(35,41):
            with (OUT/f"ledger{n}.csv").open() as f:
                rows = [r for r in csv.DictReader(f) if r["result"] == "open"]
            new = [u for u in dict.fromkeys(r["representative"] for r in rows) if u not in solved]
            solved.update(zip(new,pool.imap(deeper,map(blc.parse,new),8),strict=True))
            data = [(r["rank"],r["program"], *solved[r["representative"]]) for r in rows]
            size678.size652.write(OUT,f"deep{n}","rank,program,result,method",data)
            print(n,Counter(x[2] for x in data),flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 4)
