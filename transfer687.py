"""Short-budget transfer of the two most frequent new methods. Report 687."""
from collections import Counter
import csv
from multiprocessing import Pool
from pathlib import Path
import blc, contracts667, ranges, reverse686
from scan683 import OUT, size678
from tier35 import simplify


def decide(row):
    b = row["program"]
    if ranges.program(len(b),int(row["rank"])) != b:
        raise ValueError(b)
    t = blc.parse(b)
    if reverse686.recognize(t):
        return row["rank"], b, "higher", "reverse686", b
    u = simplify(t)
    for warm, block in ((1,1),(0,2)):
        if contracts667.prove(u,2,2000,warm=warm,block=block):
            return row["rank"], b, "primitive", f"arrow-2-{warm}-{block}", blc.encode(u)
    return row["rank"], b, "open", "unknown", blc.encode(u)


if __name__=="__main__":
    folder = Path("results/size687")
    folder.mkdir(exist_ok=True,parents=True)
    with Pool(4,maxtasksperchild=100) as pool:
        for i in range(38,41):
            with (OUT/f'open{i}.csv').open() as f:
                rows=list(pool.imap(decide,csv.DictReader(f),8))
            size678.size652.write(folder,"ledger"+str(i),"rank,program,result,method,representative",rows)
            print(i,Counter(r[3] for r in rows),flush=True)
