"""Replay imported divergence proofs with a separate checkout of lambweh."""
import csv
import gzip
import json
from pathlib import Path
import sys

ROOT = Path('results/37')
CASES = (6,28,*range(186,198))


def replay(checkout):
    assert __debug__
    sys.path.insert(0,str(Path(checkout).resolve()))
    import survey
    with gzip.open(ROOT/'divergence.json.gz','rt') as src:
        proofs = json.load(src)
    with (ROOT/'resolutions.csv').open() as src:
        rows = {r['case']:r for r in csv.DictReader(src) if r['proof']=='lambweh'}
    assert set(rows)=={'C'+str(j) for j in CASES}
    for j,(bits,mode,goal,cert) in zip(CASES,proofs,strict=True):
        row = rows['C'+str(j)]
        assert row['input']=='0' and row['always']=='no'
        assert bits=='01'+row['program']+'000010'
        assert goal in survey.goals(bits,mode)
        assert survey.check(mode,goal,cert)=='diverge'
        print(j,mode,cert['rule'])


if __name__=='__main__':
    replay(sys.argv[1])
