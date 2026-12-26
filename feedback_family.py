"""Audit the tower equations in the open ledger. See notes 241 and 242."""
import csv
from pathlib import Path

import blc
from feedback42 import SOURCE, STEP, total
from tier35 import simplify

M = 0
X = ((M,(STEP,)),M)
TALL = (((M,M),(STEP,)),M)
PAIR = ((X,M),((M,X),M))
TERMS = {
    (42,38): PAIR,
    (43,392): ((M,X),M),
    (43,762): (TALL,M),
    (43,789): ((X,M),M),
    (43,912): PAIR,
}


def audit():
    path = Path(__file__).with_name('results') / 'strict42-next.csv'
    matches = {}
    with path.open() as stream:
        for r in csv.DictReader(stream):
            if r['strict'] != 'open':
                continue
            t = blc.parse(r['program'])
            if total(t):
                key = int(r['bits']), int(r['row'])
                if key in matches or key not in TERMS or simplify(t) != (TERMS[key],):
                    raise ValueError(r)
                matches[key] = r['program']
    if matches.keys() != TERMS.keys() or matches[42,38] != SOURCE:
        raise ValueError('feedback sources do not match')
    return matches


if __name__ == '__main__':
    for key, program in audit().items():
        print(*key, program, 'normalizes on all inputs')
