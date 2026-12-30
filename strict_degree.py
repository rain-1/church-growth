"""Audit the strict 39/40-bit race against F_(omega*2). Report 484.

Run from the root of the repository without -O. Existing numericality and
arithmetic labels are assumptions, not formal certificates. The strict answer
comes from joining the original packed streams and both closing ledgers.
"""
from collections import Counter
import sys

import blc
import blocks_bound
import clocks34
import growth37
import ordinal40
import tier35
import word_budget33

W = blocks_bound.named(r"\t\a.a t a a")
RECORD = ((((0, W), (0, W)), 0),)
SOURCES = {39: 60037474, 40: 88688070}
TOTALS = {39: 7893396, 40: 14589989}


def diagonal(f):
    """Recognize λm.(Q W)(P W)m, Q and P application trees of m.

    Eventually the result is in the two-call interval at omega+q(n)-1.
    This is a tail test, not a strictness certificate for arbitrary trees.
    """
    if not (isinstance(f, tuple) and len(f) == 1):
        return
    t = f[0]
    if not (isinstance(t, tuple) and len(t) == 2 and t[1] == 0):
        return
    pair = t[0]
    if not (isinstance(pair, tuple) and len(pair) == 2):
        return
    if all(isinstance(v, tuple) and len(v) == 2 and v[1] == W
           and clocks34.tree(v[0]) for v in pair):
        return pair[0][0], pair[1][0]


def strict_diagonal(f):
    """Decide the zero case on the expanded family, None for nonmembers."""
    def zero(q):
        # True means C_0. Only I applied to C_0 gives C_0.
        return q == 0 or (not zero(q[0]) and zero(q[1]))

    pair = diagonal(f)
    return None if pair is None else all(map(zero, pair))


def updates():
    # The outer loop feeds the resulting *integer* back to the same builder.
    # Neither a numerically changing builder nor a general map loop is allowed.
    for body in ("d (c d)", "c (d d)", "c d d", "d c d d",
                 r"d (\e.e c e e) d"):
        for seed in ("b", "m"):
            for arg in ("b", "m"):
                yield blocks_bound.named(
                    rf"\m.m (\b.b (\c\d.{body}) {seed} {arg}) m")

    yield blocks_bound.named(r"\m.m (\b.b (\c.m (\d.d c d d)) b b) m")


UPDATES = frozenset(updates())

# Named proof obligations in note 484, local to the cited census. The audit
# checks exact ranks against their bit strings and the archived mechanism.
CASES = {
    ('automaton', 39): {3},
    ('automaton', 40): {7, 8, 80, 81, 83, 84, 85, 86, 87, 783, 884, 886, 894, 1004},
    ('rank-Z', 39): {138},
    ('rank-Z', 40): {307, 312},
    ('ranks', 40): {710},
    ('pairs', 40): {345},
    ('powers', 39): {312},
    ('powers', 40): {647, 994},
    ('nested-powers', 40): {642, 808, 816},
    ('residue-powers', 40): {814},
}

# Rules for the final strict successes outside the archived positive labels.
FINAL = {
    "strict39": {"right-duplicate", "descending-stack-out", "descending-stack",
                 "commuting", "zero-orbit", "six-columns", "triples"},
    "strict_reversal": {"double-height", "strip-builder", "descending-map",
                        "descending-extra", "descending-power"},
    "strict40special": {"successor-left", "successor-right", "erase-I", "double-constant",
                        "oracle-word", "triangular", "ignored-square", "ignored-iterate",
                        "ignored-return", "ignored-power", "precompose", "constant-builder",
                        "two-projections", "moving-right", "reversal-rank", "constant-depth"},
    "replay": {"observations", "pull-observe", "pull-levels", "source-pairs", "source-boxes"},
}


def simple(f, originals=False):
    """Positive certificates on numeral indices. η is for upper bounds only."""
    g = tier35.simplify(f)
    if originals and g == RECORD:
        return 'moving row'
    variants = tuple(dict.fromkeys((f, g, blocks_bound.eta(f), blocks_bound.eta(g))))
    for t in variants:
        if word_budget33.prove(t, maps=False):
            return 'data words'
        if clocks34.prove(t):
            return 'independent clocks'
    if g in UPDATES:
        return 'integer feedback'
    if any(growth37.limited(t) for t in variants):
        return 'limited carrier'


def join(n, pending):
    """Use only the two overlays for pending cases, with exact identity checks."""
    def subset(path):
        return [r for r in ordinal40.rows(path) if int(r["bits"]) == n]

    initial = subset(ordinal40.LEDGER)
    final = subset(ordinal40.RESULTS / 'strict41-finish.csv')
    keys = ('rank', 'program', 'case')
    assert len(pending) == len(initial)
    for r, a in zip(pending, initial):
        assert all(r[k] == a[k] for k in keys)
        if a['strict'] == 'conditional':
            b = final.pop(0)
            assert all(a[k] == b[k] for k in keys) and b['prior'] == 'conditional'
            a = b
        assert a['strict'] in ('yes', 'no')
        if a['strict'] == 'yes':
            yield a
    assert not final


CLOSING = {
    39: {258, 276, 295, 347, 361, 372, 380},
    40: {174, 281, 393, 394, 495, 520, 521, 540, 584, 586, 589, 591, 623, 648,
         676, 677, 740, 786, 809, 812, 813, 818, 824, 825, 826, 827, 828, 836,
         854, 857, 896, 900, 903, 909, 910, 916, 919, 925, 928, 995},
}


def audit(n, verbose=False):
    stats, bounds, _, pending = ordinal40.census(n)
    totals = Counter({'arithmetic': bounds['arithmetic'], 'earlier': bounds['earlier']})
    for r in ordinal40.rows(ordinal40.RESULTS / str(n) / 'resolutions.csv'):
        if r['always'] != 'yes':
            continue
        rule = r['proof']
        if ordinal40.OLD[rule] in ('arithmetic', 'earlier'):
            continue
        f = blc.parse(r['program'])
        if rule == 'observations':
            assert r['detail'] in ('n', '0', 'n^n'), r
            label = 'exact probes'
        elif rule in ('balanced', 'double-copy'):
            label = 'cancellation'
        else:
            label = simple(f, originals=True)
            if label == 'moving row':
                assert int(r['rank']) == SOURCES[n]
            if not label:
                assert int(r['case']) in CASES.get((rule, n), ()), r
                label = 'case proofs'
        if verbose and label in ('case proofs', 'integer feedback', 'moving row'):
            print(n, r['rank'], r['case'], r['program'], rule, label)
        totals[label] += 1
    assert totals.total() == stats['yes']
    closing = CLOSING[n].copy()
    for r in join(n, pending):
        label = simple(blc.parse(r['program']))
        if not label:
            assert r['rule'] in FINAL.get(r['method'], ()), r
            closing.remove(int(r['case']))
            label = 'closing proofs'
            if verbose:
                print(n, r['rank'], r['case'], r['program'], r['method'], r['rule'])
        totals[label] += 1
    assert not closing
    assert totals['moving row'] == 1
    assert totals.total() == TOTALS[n]
    return totals

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    sys.setrecursionlimit(4000)
    for size in (39, 40):
        print(size, dict(audit(size, '--verbose' in sys.argv)), flush=True)
