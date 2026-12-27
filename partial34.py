"""Compare every potential rival in the 34-bit screen. See note 293."""
import argparse
from collections import Counter
import csv
from multiprocessing import Pool
from pathlib import Path

import blc
import ceiling34
import clocks34
import fixed34
import packet34
import reject34
import rivals33
import word_budget33
from blocks_bound import eta
from screen34 import OUT
from tier35 import simplify, reduce_pass

OLD = Path('results/partial33')


def read(path):
    with path.open() as src:
        return list(csv.DictReader(src))


def save(name, rows):
    with (OUT / name).open('w', newline='') as dst:
        w = csv.DictWriter(dst, fieldnames=list(rows[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


def sharpen(f):
    """Report 285 without map loops, or one of two new bounds."""
    g = simplify(f)
    for name, a in zip(('simple', 'eta-simple', 'raw', 'eta-raw', 'step'),
                       (g, eta(g), f, eta(f), reduce_pass(f))):
        if rule := word_budget33.prove(a, maps=False):
            return name, 'data-' + rule
        if rule := ceiling34.prove(a):
            return name, 'ceiling-' + rule
    if rule := clocks34.prove(f):
        return 'raw', 'clocks-' + rule
    raise ValueError(('unbounded word rule', blc.encode(f)))


def words(screen):
    for n in range(30, 35):
        rows = screen if n == 34 else read(OLD / f'proofs{n}.csv')
        for r in rows:
            if r['rule'].removeprefix('variant-').startswith('word-'):
                variant, proof = sharpen(blc.parse(r['program']))
                yield dict(program=r['program'], old=r['rule'], variant=variant, proof=proof)


def check(row):
    """Keep the original divergence witness separate from the record proof."""
    f = blc.parse(row['program'])
    bound = rivals33.bound(f)
    result = 'below'
    if bound != '?':
        proof = 'rivals-' + bound
    elif rule := ceiling34.prove(f):
        proof = 'ceiling-' + rule
    elif rule := reject34.reject34(f):
        proof = 'reject-' + rule
    elif rule := packet34.bound(f):
        proof = 'packet-' + rule
    elif rule := fixed34.recognize(f):
        proof = 'reset-' + rule
        if rule == 'fixed':
            result = 'winner'
        if rule == 'even-strip':
            result = 'open'
    else:
        raise ValueError(('unclassified', row['program']))
    witness = row['rule'] if row['verdict'] == 'nontotal' else ''
    if proof == 'reset-even-strip':
        witness = 'note-298@6'
    if result == 'open' and not witness:
        raise ValueError(('possible total rival', row))
    return dict(**row, bound=bound, proof=proof, record=result, exclusion=witness)


def earlier():
    for r in read(OLD / 'rivals.csv'):
        if r['bound'] == '?':
            rule = packet34.bound(blc.parse(r['program']))
            yield dict(program=r['program'], term=r['term'], exclusion=r['divergence'],
                       proof='packet-' + rule if rule else '?', record='below' if rule else 'open')


def paths(rows):
    for r in rows:
        if r['proof'].startswith('packet-subterm-'):
            f = blc.parse(r['program'])
            proof = packet34.certificate(f)
            if not packet34.check(f, proof):
                raise ValueError(r)
            path, entry = proof
            yield dict(program=r['program'], entry=entry, path=repr(path))


def run(jobs):
    counts = {r['method']: int(r['count']) for r in read(OUT / 'counts.csv')}
    screen = read(OUT / 'screen.csv')
    if (sum(counts.values()) != blc.count('bits', 34)
            or len(screen) != counts['open']
            or len({r['program'] for r in screen}) != len(screen)):
        raise ValueError(counts)
    for r in screen:
        if (len(r['program']) != 34 or r['verdict'] not in ('below', 'nontotal', 'open')
                or (r['verdict'] == 'nontotal') != ('@' in r['rule'])):
            raise ValueError(r)
    with Pool(jobs) as pool:
        rivals = pool.map(check, [r for r in screen if r['verdict'] != 'below'])
    prior = list(earlier())
    costs = list(words(screen))
    for file, rows in (('rivals', rivals), ('prior', prior), ('words', costs),
                       ('paths', list(paths(prior + rivals)))):
        save(file + '.csv', rows)
        print(file, len(rows), Counter(r.get('proof', '').split('-')[0] for r in rows))
    print(Counter(r['record'] for r in rivals), Counter(r['record'] for r in prior))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    run(parser.parse_args().jobs)
