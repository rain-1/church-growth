"""Replay imported full-normalization failures using a separate lambweh checkout."""
import csv
import gzip
import json
from pathlib import Path
import sys

ROOT=Path('results/38')


def proofs():
    with gzip.open(ROOT/'divergence.json.gz','rt') as f:
        return json.load(f)


def replay(checkout):
    assert __debug__
    sys.path.insert(0,str(Path(checkout).resolve()))
    import survey
    with (ROOT/"resolutions.csv").open() as src:
        rows={r["program"]:r for r in csv.DictReader(src) if r["proof"]=="lambweh"}
    for j,n,bits,mode,goal,p in proofs():
        r=rows[bits[2:40]]
        assert r["always"]=="no" and r["input"]==str(n) and r["case"]=="C"+str(j)
        assert bits=="01"+r["program"]+"0000"+"01110"*n+"10"
        assert goal in survey.goals(bits,mode)
        assert survey.check(mode,goal,p)=='diverge'
        print(j,mode,p['rule'])
    assert {r["case"] for r in rows.values()}=={"C"+str(p[0]) for p in proofs()}


if __name__=='__main__':replay(sys.argv[1])
