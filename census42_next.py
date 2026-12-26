"""Replay the second strict 42-bit pass and measure independent method coverage."""
import argparse
from collections import Counter
import csv
import sys

import blc
import census42
import columns42
import correlated42
import diagonal42
import flow42
import obstruction42
import odd42
import supply42

METHODS = (correlated42, supply42, odd42, columns42, diagonal42, flow42, obstruction42)
FIELDS = census42.FIELDS + ['matches']
archive = census42.previous


def decide(t, methods=METHODS):
    answers = []
    for mod in methods:
        result = mod.prove(t)
        if result is None:
            continue
        status, rule, *rest = result
        if status == 'yes' and not rest:
            n = ''
        elif status == 'no' and len(rest) == 1 and type(rest[0]) is int and rest[0] >= 0:
            n, = rest
        else:
            raise ValueError(result)
        answers.append((status, mod.__name__, rule, n))
    if len({r[0] for r in answers}) > 1:
        raise ValueError((blc.encode(t), answers))
    if not answers:
        return 'open', '', '', '', ''
    return *answers[0], '|'.join(f'{name}/{rule}/{n}' for _, name, rule, n in answers)


def prior(bits, replay):
    saved = [tuple(row.values()) for row in archive.rows('strict42.csv')
             if int(row['bits']) == bits]
    if replay:
        counts, rows = census42.audit(bits)
        if saved != [tuple(map(str, r)) for r in rows]:
            raise ValueError(f'previous overlay mismatch at {bits}')
        return counts, saved

    # Quick path. Verify every join and count, using the earlier proof results.
    summary, = archive.rows(f'{bits}/summary.csv')
    counts = Counter({k: int(summary[k]) for k in ('yes', 'no')})
    older = {r['program']: r for r in archive.rows('strict41-transfer.csv')
             if int(r['bits']) == bits}
    pending = []
    for i, (_, rank, _, b, status) in enumerate(archive.sources(bits), 1):
        if status in ('yes', 'no'):
            counts[status] += 1
        elif b in older:
            earlier = older.pop(b)
            if int(earlier['rank']) != rank or earlier['strict'] not in ('yes', 'no'):
                raise ValueError(earlier)
            counts[earlier['strict']] += 1
        else:
            pending.append(tuple(map(str, (bits, i, rank, b, status))))
    if older or pending != [r[:5] for r in saved]:
        raise ValueError(f'inconsistent sources at {bits}')
    counts.update(r[5] for r in saved)
    return counts, saved


def audit(bits=42, replay=False):
    counts, saved = prior(bits, replay)
    ledger = []
    for r in saved:
        if r[5] != 'open':
            continue
        answer = decide(blc.parse(r[3]))
        counts['open'] -= 1
        counts[answer[0]] += 1
        ledger.append((*map(int, r[:3]), *r[3:5], *answer))
    if (len(ledger) != {42: 214, 43: 623, 44: 1503}[bits]
            or set(counts) != {'yes', 'no', 'open'} or counts.total() != archive.ranges.size(bits)):
        raise ValueError(f'inconsistent census at {bits}')
    return counts, ledger


def lookup(b):
    rank, status, rule, witness = census42.lookup(b)
    if status != 'open' or len(b) < 42:
        return rank, status, rule, witness
    answer, _, method, value, _ = decide(blc.parse(b))
    return rank, answer, method or rule, value


def coverage(ledger):
    hits, unique = Counter(), Counter()
    for r in ledger:
        if r[-1]:
            methods = [s.split('/')[0] for s in r[-1].split('|')]
            hits.update(methods)
            if len(methods) == 1:
                unique.update(methods)
    return hits, unique


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv', action='store_true')
    parser.add_argument('--transfer', action='store_true', help='also try 43 and 44 bits')
    parser.add_argument('--replay', action='store_true', help='also rerun the previous overlays')
    parser.add_argument('--archive', action='store_true', help='audit the packed 42-bit archive')
    parser.add_argument('--lookup')
    opts = parser.parse_args()
    if opts.lookup:
        print(opts.lookup, *lookup(opts.lookup))
        return
    if opts.archive:
        print('packed bytes and exceptions', archive.check_bytes(42), file=sys.stderr)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    if opts.csv:
        writer.writerow(FIELDS)
    for bits in ((42, 43, 44) if opts.transfer else (42,)):
        counts, ledger = audit(bits, opts.replay)
        if opts.csv:
            writer.writerows(ledger)
        else:
            print(bits, counts, 'this pass', Counter(row[5] for row in ledger))
            print('all matches, exclusive matches', *coverage(ledger))
            print('first open', next((r[:4] for r in ledger if r[5]=='open'), None))


if __name__ == '__main__':
    main()
