"""Numerical exclusion by an open grammar closed under powers, note 485b."""
from functools import lru_cache

from negative42 import free
from symbolic import app, lam, replace


def spine(t):
    k = 0
    while app(t):
        k += 1
        t = t[0]
    return t, k


def shield(t, i=0):
    """All occurrences of i are inside a neutral shape impossible in C_k z."""
    if type(t) == int:
        return t != i
    if lam(t):
        return shield(t[0], i+1)
    if spine(t)[0] == i:
        # A chain ending at i itself, a lambda, or two or more operands.
        a = t
        while app(a) and a[0] == i:
            a = a[1]
        if lam(a) or spine(a)[0] == i:
            return True
    return shield(t[0], i) and shield(t[1], i)


def grammar(f, fuel=4):
    """For every n >= 2, prove no positive numerical score, or decline."""
    if free(f) or fuel < 0:
        raise ValueError('expected closed program and nonnegative search fuel')

    @lru_cache(maxsize=16384)
    def kind(t, d, k):
        # The input is open at depth d. All later binders range over G.
        if type(t) == int:
            return 'N' if t == d else 'G'
        if lam(t):
            body = t[0]
            if kind(body, d+1, k) != 'G':
                return
            if shield(body) or spine(body)[0] == 0:
                return 'G'
            if lam(body):
                q = body[0]
                if shield(q) or lam(q) or spine(q)[0] == 0:
                    return 'G'
                if spine(q)[0] == 1 and spine(q)[1] >= 2:
                    return 'G'
            if app(body) and kind(body[0], d+1, k) == 'N':
                if app(body[1]) and spine(body[1])[0] == 0:
                    return 'G'
                if lam(body[1]) and spine(body[1][0])[0] == 0:
                    return 'G'
            return
        a, b = t
        left = kind(a, d, k)
        if left is not None:
            right = kind(b, d, k)
            if right == 'G' or (left == 'N' and right == 'N'):
                return right
        if k and lam(a):
            result = kind(replace(a[0], b), d, k-1)
            if result is not None:
                return result
        if (k and app(a) and kind(a[0], d, k) == 'N'
                and (kind(a[1], d, k) == 'G' or
                     lam(a[1]) and kind(a[1][0], d+1, k) == 'G')):
            x = b
            for _ in range(3):
                if kind(x, d, k-1) == 'G':
                    return 'G'
                x = a[1], x

    try:
        return kind((f, 0), 0, fuel) == 'G'
    except RecursionError:
        return False


def check_small():
    import blc
    from atlas import numeral
    from last_loss import contract
    from shortlist35 import literal
    from symbolic import small

    assert not grammar((0,))  # Identity returns its numerical input.
    assert not grammar((numeral(1),))
    assert not grammar((numeral(2),))
    assert grammar((numeral(0),))
    assert grammar(((((1, (0, 0)),),),))
    completed = skipped = positives = 0
    for bits in range(4, 21):
        for f in blc.generate('bits', bits):
            proof = grammar(f)
            for n in (2, 3):
                t = f, numeral(n)
                u = t
                for _ in range(96):
                    if not small(t, 384):
                        break
                    u = contract(t)
                    if u is None:
                        completed += 1
                        if literal(t):
                            positives += 1
                            assert not proof, (blc.encode(f), n)
                        break
                    t = u
                if u is not None:
                    skipped += 1
    print(f'{completed} finite checks, {positives} positive, {skipped} skipped')


if __name__ == '__main__':
    import argparse
    import blc
    import csv
    import ranges
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--list', action='store_true', help='show accepted ranks')
    args = p.parse_args()
    check_small()
    counts = {35: [0, 0], 36: [0, 0], 37: [0, 0]}
    with (Path(__file__).parent / 'results/round482/open.csv').open() as h:
        for row in csv.DictReader(h):
            bits, rank = int(row['bits']), int(row['rank'])
            assert row['program'] == ranges.program(bits, rank)
            counts[bits][1] += 1
            if grammar(blc.parse(row['program'])):
                counts[bits][0] += 1
                if args.list:
                    print(bits, rank, row['term'])
    assert counts == {35: [45, 92], 36: [125, 400], 37: [224, 796]}
    print('By size [accepted, total]', counts)
