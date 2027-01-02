"""Preserve exact closures across several steps. See report 687."""
from collections import Counter
import csv
from multiprocessing import Pool
from pathlib import Path
import sys
import blc, contracts667
from scan683 import size678

def improve(row):
    if row["result"] == "open":
        u = blc.parse(row["representative"])
        for depth, limit in ((2,10000),(4,125000)):
            for warm, block in ((1,1),(0,2),(2,2),(1,3),(3,1)):
                if contracts667.prove(u,depth,limit,warm=warm,block=block):
                    row.update(result="primitive",method=f"arrow-{depth}-{warm}-{block}")
                    break
            else:
                continue
            break
    return tuple(row.values())

if __name__=="__main__":
    folder = Path("results/size687")
    with Pool(4,maxtasksperchild=50) as pool:
        for i in sys.argv[1:] or ['35']:
            with (folder/f'pass{i}.csv').open() as f:
                rows=list(pool.imap(improve,csv.DictReader(f),2))
            size678.size652.write(folder,"ledger"+i,"rank,program,result,method,representative",rows)
            print(i,Counter(r[3] for r in rows),flush=True)
