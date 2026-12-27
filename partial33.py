"""Audit possible total competitors for the partial 33-bit reset. Note 283."""
from collections import Counter
import csv
from functools import cache
import sys

import blc
import demand_table
import packets41
from blocks_bound import eta, named
from symbolic import app, free, lam
from tier35 import simplify
import partial_reset
from screen33 import OUT, decide
import word_budget33
import small_partial
import reject33


@cache
def basic(t):
    if lam(t) and not free(t[0]):
        return 'constant'
    if why := reject33.reject33(t):
        return why
    for k, mode, n in ((0, 0, 2), (1, 0, 2), (2, 1, 2), (3, 3, 2), (1, 1, 5)):
        if small_partial.no_word(t, k, mode, n):
            return f'unary-{k}-{mode}-{n}'
    if rule := word_budget33.prove(t):
        return 'word-' + rule


@cache
def more(t):
    if (method := decide(t)) != 'open':
        return method
    return basic(t)


@cache
def probes(t):
    u = t, 0
    for i in range(1, 4):
        u = u, 0
        if (why := decide((u,))) != 'open':
            return f'probe-{i}-{why}'


def prove(f):
    if f == partial_reset.source(0):
        return 'reset', 'note-278'
    g = simplify(f)
    if why := basic(g):
        return 'below', why
    variants = dict.fromkeys((g, eta(g), f, eta(f)))
    for t in variants:
        if t != g and (why := more(t)):
            return 'below', 'variant-' + why
    if proof := reject33.witness33(f):
        n, why = proof
        return 'nontotal', f'{why}@{n}'
    for t in variants:
        if why := probes(t):
            return 'below', why
    return last(f)


def shift(program):
    """Two independent numeral trees as count and seed. Reports 290-291."""
    def clock(t):
        return t == 0 or app(t) and clock(t[0]) and clock(t[1])

    if not (lam(program) and app(program[0]) and app(program[0][0])):
        return
    (count, step), seed = program[0]
    if clock(seed) and clock(count):
        return {
            named(r"\a.a (\b\c.b (c a))"): 130,
            named(r"\a.a (\b\c.a (c b))"): 133,
            named(r"\a.a (\b\c.a c b)"): 137,
        }.get(step)


# Exact sources only. A proof about a probed application need not hold
# before the probes, even if the expression is otherwise identical.
SPECIAL = {
    '000110010110000000010111101011010': 'swap',
    '000101100001101000000101101110110': 'note-288@4',
    '000101011000000101101011010011010': 'copy',
    '000101011000000101110101010000010': 'zero',
    '000101100000011001011101100011010': 'rigid',
    '000101100000010111011001100011010': 'guard',
    '000101100001100000000111101111010': 'padding',
    '000101100001100000011001110111010': 'right',
    '000101100001100000011001111011010': 'right',
    '000101100001100000010111010111010': 'triple',
    '000101100001100000010110111011010': 'packet@4',
    '000101100001100001100101101101010': 'demand@2',
    '000101100001100001011011001101010': 'demand@2',
    '000101100001100001010110110101010': 'demand@2',
    '000101011000000101011010101101010': 'copy',
    '000101010110100000010110101101010': 'copy',
    '010001101000000101110100001101110': 'append',
    '010001101000000101011011000110110': 'note-289',
}


def last(f):
    b = blc.encode(f)
    if len(b) <= 32:
        if (result := small_partial.decide(f)) and result[0] == 'bounded':
            return 'below', 'note-284-' + result[1]
    if case := shift(f):
        if case == 137:
            # At input four both clocks are >= 4. Note 290 also gives a bound.
            return 'nontotal', 'note-291@4'
        return 'below', 'note-290-compose' if case == 130 else 'note-290-impure'
    if b not in SPECIAL:
        return 'open', '?'
    tag = SPECIAL[b]
    if tag == 'demand@2':
        witness = demand_table.decide(f, 2)
        if not witness or witness[0] != 0:
            return 'open', '?'
    if tag == 'packet@4':
        witness = packets41.decide(f)
        if not witness or witness[:3] != ('no', 'packet-coupled', 4):
            return 'open', '?'
    rule = tag if tag.startswith('note-') else 'note-287-' + tag
    return ('nontotal' if '@' in tag else 'below'), rule


def run(n):
    if n not in range(30, 34):
        raise ValueError(n)
    counts = Counter()
    seen = set()
    with (OUT / f'screen{n}.csv').open() as src, \
            (OUT / f'proofs{n}.csv').open('w', newline='') as dst:
        w = csv.writer(dst, lineterminator='\n')
        w.writerow(['program', 'verdict', 'rule'])
        for row in csv.DictReader(src):
            b = row['program']
            f = blc.parse(b)
            if len(b) != n or b in seen or blc.encode(simplify(f)) != row['rep']:
                raise ValueError(b)
            seen.add(b)
            v, why = prove(f)
            w.writerow([b, v, why])
            counts[v] += 1
            if v == 'open':
                print(b, row['term'])
    with (OUT / f'counts{n}.csv').open() as src:
        first = {r['method']: int(r['count']) for r in csv.DictReader(src)}
    if first['open'] != len(seen) or sum(first.values()) != blc.count('bits', n):
        raise ValueError(n)
    print(n, counts)
    if counts["open"] or counts["reset"] != int(n == 33):
        raise ValueError("unresolved competition")


if __name__ == '__main__':
    for n in list(map(int, sys.argv[1:])) or range(30, 34):
        run(n)
