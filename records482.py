"""Non-destructive update to the note 302 ledgers. See notes 480–482.

The rank identifies a source in the published enumeration. Verify each
named term against the bit string, never classify on rank alone.
"""
import argparse
import csv
from pathlib import Path

import blc
import ranges
import shortlist35
from atlas import numeral
from blocks_bound import named
from symbolic import app, lam

ROOT = Path(__file__).parent / "results"
OLD, NEW = ROOT / "partial37", ROOT / "round482"
R = named(r"\a\b.b a")
D = named("D")
F = r"(\a.a m R)"
PROBES = {
    (35, 4594691): f"m {F} " + r"(\a.m)",
    (36, 6527134): f"m (m {F} m)",
    (36, 8413520): f"m {F} Z",
    (36, 8413521): f"m {F} (m m)",
    (36, 9681755): f"m {F} m m",
    (37, 15292902): f"m {F} K",
}
BLOCKS = {
    (35, 4421929): "m (m R m) D",
    (36, 7771663): r"m (\a.a m a) (m R)",
    (36, 8001001): r"m (\a.a m (a a)) R",
    (37, 14341203): r"(\a.m (a m) a) (m R)",
    (37, 14478652): r"m R m (\a.a D)",
    (37, 14752739): r"m (\a.a m m a) R",
    (37, 14752751): r"m (\a.m a m a) R",
    (37, 14878168): "m (m R m) (K D)",
    (37, 14922971): "m R m m (K D)",
}


def src(body):
    return named("\\m." + body.replace("R", r"(\b\c.c b)").replace("(K D)", r"(\a.D)"))


def tree(t):
    return t == 0 or app(t) and tree(t[0]) and tree(t[1])


def delayed(term):
    """Recognize lambda m. H (V R m) (K^j D), H,V nonempty input trees."""
    if not lam(term) or not app(term[0]):
        return None
    operator, seed = term[0]
    if not app(operator):
        return None
    h, x = operator
    if not (tree(h) and app(x) and x[1] == 0 and app(x[0])
            and x[0][1] == R and tree(x[0][0])):
        return None
    j = 0
    while lam(seed) and seed != D:
        j += 1
        seed = seed[0]
    if seed != D:
        return None
    return h, x[0][0], j


def residue(t, n, modulus):
    """Index of a tree at n >= 3, reduced modulo 2, 3 or 4."""
    if t == 0:
        return n % modulus
    if modulus == 2:
        return n % 2
    # u v has index v^u. For 3 and 4, every exponent >= 2 reduces to 2 or 3.
    return pow(residue(t[1], n, modulus), 2 + n % 2, modulus)


def below(t, n, limit):
    """min(index(t), limit) without expanding a large tree value."""
    if t == 0:
        return min(n, limit)
    v = below(t[1], n, limit)
    if v == limit:
        return limit
    u = below(t[0], n, limit.bit_length())
    return min(limit, v ** u)


def period(n, row_mod3):
    """Return period from C_(n^n), n >= 3, at any height d >= 3."""
    if n < 3 or row_mod3 not in (0, 1, 2):
        raise ValueError((n, row_mod3))
    if n % 2:
        return 2
    if n % 6 == 0:
        return 3
    return (3, 2, 4)[row_mod3]


def scores(term, n):
    """Exact numericality on the recognized family, None outside the theorem."""
    parts = delayed(term)
    if parts is None or n < 3:
        return None
    h, v, j = parts
    if below(h, n, j+1) <= j:
        return False
    r = period(n, residue(v, n, 3))
    return (residue(h, n, r) - j - 1) % r == 0


def load(name):
    with (OLD / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


def replay():
    cases = {(35, r): (481, shortlist35.source(r)) for r in shortlist35.BODIES}
    cases.update({k: (480, src(body)) for k, body in PROBES.items()})
    cases.update({k: (482, src(body)) for k, body in BLOCKS.items()})
    assert len(cases) == 30
    old = load('frontier')
    results = []
    for row in old:
        key = int(row['bits']), int(row['rank'])
        if key not in cases:
            continue
        note, term = cases.pop(key)
        bits = row['program']
        assert bits == blc.encode(term) == ranges.program(*key), key
        assert row['bound'] in ('wide', '?') and not row['exclusion']
        results.append({k: row[k] for k in ('bits', 'rank', 'program', 'term', 'bound')}
                       | {'new_bound': 'below_L', 'note': note})
    assert not cases, cases
    done = {r['program'] for r in results}
    remaining = {name: [r for r in load(name) if r['program'] not in done]
                 for name in ('open', 'total', 'next35')}
    assert [len(remaining[k]) for k in remaining] == [1288, 549, 13]
    summary = []
    for s in load('summary'):
        bits = s['bits']
        counts = [sum(r['bits'] == bits and r['bound'] == tag for r in results)
                  for tag in ('?', 'wide')]
        new = {'bits': bits, 'total': s['total'],
               'below_L': int(s['below_L']) + sum(counts),
               'wide': int(s['wide']) - counts[1], 'resets': int(s['resets']),
               'open': int(s['open']) - counts[0],
               'open_without_witness': int(s['open_without_witness']) - counts[0],
               'total_vs_B': int(s['total_vs_B']) - sum(counts)}
        assert sum(new[k] for k in ('below_L', 'wide', 'resets', 'open')) == int(s['total'])
        for field, name in [('open', 'open'), ('total_vs_B', 'total')]:
            assert new[field] == sum(r['bits'] == bits for r in remaining[name])
        summary.append(new)
    return dict(changes=results, summary=summary, **remaining)


def write(tables):
    NEW.mkdir(exist_ok=True)
    for name, rows in tables.items():
        with (NEW / f"{name}.csv").open("w", newline="") as out:
            w = csv.DictWriter(out, list(rows[0]), lineterminator="\n")
            w.writeheader()
            w.writerows(rows)


def small():
    for key, hits in [((35, 4421929), [None, 1, None]),
                      ((37, 14878168), [None, None, 4]),
                      ((37, 14922971), [None, None, 4]),
                      ((37, 14478652), [None, None, 4])]:
        term = src(BLOCKS[key])
        for n, value in enumerate(hits):
            assert shortlist35.literal(shortlist35.nf((term, numeral(n)))) == value
    for key, residues in [((35, 4421929), [1, 3, 5, 7, 9, 11]),
                          ((37, 14878168), [2, 4, 10])]:
        term = src(BLOCKS[key])
        assert [n%12 for n in range(12, 24) if scores(term, n)] == residues
    # Rank 14922971 uses height n-1, outside the tree grammar.
    assert [n%12 for n in range(12, 24) if (n-2) % period(n, (n-1)%3) == 0] == [2, 8]
    assert scores(src("m (m R m) I"), 6) is None
    assert scores(src("m (m R m) D"), 2) is None


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="regenerate results/round482")
    args = cli.parse_args()
    small()
    shortlist35.checks()
    tables = replay()
    if args.write:
        write(tables)
    for row in tables['summary']:
        print(row)
