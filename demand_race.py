"""Apply the power-cycle proofs to the existing strict and record frontiers. Note 274."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import subprocess
import sys
import tempfile

import blc
import power_demand
import record_extra
import record_race as previous


OPERAND = '00010101010110100000010101101101110110101010'
FIELDS = 'bits row rank program strict rule input height finite path'.split()


def replay_operand(program):
    """Run the standalone finite proof for note 273 on the original source."""
    src = Path(__file__).with_name('operand44.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp)/'operand44'
        subprocess.run(['c++', '-std=c++17', '-O3', str(src), '-o', str(binary)], check=True)
        proof = subprocess.check_output([str(binary), program], text=True)
    if '5 3125 3122 3116 10 5 36445463' not in proof.splitlines():
        raise ValueError('unexpected operand proof')


def decide(b, replay=False):
    """New evidence only. The default lookup trusts the published operand result."""
    t = blc.parse(b)
    if len(b) > 42 and (hit := record_extra.prove(t)):
        status, rule, *witness = hit
        return status, rule, witness[0] if witness else '', '', '', ''
    if hit := power_demand.certificate(t):
        n, h, proof = hit
        return 'no', 'power-demand', n, h, *power_demand.describe(proof)
    if b == OPERAND:
        if replay:
            replay_operand(b)
        return 'no', 'operand-273', 5, 3125, '', ''


def lookup(b):
    rank, status, rule, witness = previous.lookup(b)
    if status == 'open' and len(b) >= 42 and (hit := decide(b)):
        return rank, *hit[:3]
    return rank, status, rule, witness


def audit(bits, replay=True):
    summary, = previous.read(previous.ROOT/str(bits)/'summary.csv')
    totals = Counter({k: int(summary[k]) for k in ('yes', 'no')})
    sources = list(previous.overlays(bits))
    previous.require(len(sources) == int(summary['open']), bits)
    findings = []
    for row, rank, b, _, _, prior in sources:
        status = prior['strict']
        if status == 'open' and (hit := decide(b, replay)):
            status = hit[0]
            findings.append((bits, row, rank, b, *hit))
        totals[status] += 1
    previous.require(totals.total() == previous.ranges.size(bits), totals)
    return totals, findings


def pending(findings):
    """Filter the previous possible winners by witnessed failures only."""
    excluded = {r[3]: r for r in findings if r[0] == 42 and r[4] == 'no'}
    old = previous.read(previous.ROOT/'record-pending.csv')
    for r in old:
        if hit := excluded.get(r['program']):
            previous.require((int(r['row']), int(r['rank'])) == hit[1:3], r)
        else:
            yield list(r.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--lookup', help='strict status, 39–44 bits')
    group.add_argument('--csv', action='store_true', help='all new decisions and cycles')
    group.add_argument('--pending', action='store_true', help='remaining possible 42-bit winners')
    args = parser.parse_args()
    if args.lookup:
        print(args.lookup, *lookup(args.lookup))
        return
    writer = csv.writer(sys.stdout, lineterminator='\n')
    if args.csv:
        writer.writerow(FIELDS)
    for bits in (42, 43, 44):
        totals, findings = audit(bits)
        if args.pending:
            writer.writerow(previous.FIELDS)
            writer.writerows(pending(findings))
            break
        if args.csv:
            writer.writerows(findings)
        else:
            print(bits, dict(totals), 'new decisions', [r[1] for r in findings])
            if bits == 42:
                print('possible challengers', [int(r[4]) for r in pending(findings)])


if __name__ == '__main__':
    main()
