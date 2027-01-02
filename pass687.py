"""Further whole-size comparisons. Report 687."""
from collections import Counter
import csv
from multiprocessing import Pool
from pathlib import Path
import sys
import blc, ranges, filter678, tail_flow
from scan683 import OUT, size678

def classify(row):
    b = row['program']
    t = blc.parse(b)
    if ranges.program(len(b),int(row['rank'])) != b:
        raise ValueError(b)
    k,m,u = filter678.classify(t)
    if k=='open':
        for first,depth,mode in ((8,4,1),(4,3,3),(6,5,2),(12,6,1),(3,6,0)):
            if tail_flow.analyze((u, tail_flow.tail_input(first)),depth,20000,mode):
                k,m = 'excluded',f'flow-{first}-{depth}-{mode}'
                break
    return row['rank'],b,k,m,blc.encode(u)

if __name__=="__main__":
    folder = Path("results/size687")
    folder.mkdir(exist_ok=True,parents=True)
    with Pool(4,maxtasksperchild=50) as pool:
        for i in sys.argv[1:] or ['35']:
            with (OUT/f'open{i}.csv').open() as f:
                rows=list(pool.imap(classify,csv.DictReader(f),2))
            size678.size652.write(folder,"pass"+i,"rank,program,result,method,representative",rows)
            print(i,Counter(r[3] for r in rows),flush=True)
