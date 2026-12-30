"""Report 553. Compare variable-degree programs with different local clocks.

The signs are mathematical consequences of the note, not comparisons of
sampled outputs. Input programs here use the tuple representation in blc.py.
"""
from dataclasses import dataclass

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from ranges import rank, program
from shortlist35 import nf
from symbolic import app, lam
from tromp_ladder import H, tree, product_clock
from wild_swap import FEEDBACK, LIVE, READOUT

POST = named(r"\h\f\y.y h f y y")
START = named(r"\h\f\y.y h f (y y)")
SQUARE = named(r"\h\f\y.y (y h) f y")
SELF = named(r"\h\f\y.y y h f y")
SWITCH = named(r"\y.y (\b\u\v.b v u) (\u\v.u) ((\n\f\x.n (\g\h.h (g f)) (\u.x) (\u.u)) y) y y")

RANKS = {START: 2578384218, SQUARE: 2578386926,
         SELF: 2578386949, POST: 2578387054}
NAMES = {H: "R", POST: "Post", START: "Start", LIVE: "Live", READOUT: "Readout",
         SQUARE: "Square", SELF: "Self", FEEDBACK: "Feedback"}


def source(step, seed=0, readout=0, clocks=(0,)):
    """Each numeral tree uses only variable 0 (the input)."""
    head = step
    for q in reversed(clocks):
        head = (q, head)
    return ((((head, 0), seed), readout),)


@dataclass(frozen=True)
class Profile:
    step: tuple
    count: object
    seed: object
    readout: object
    strict: bool


def classify(term):
    """For recognized terms every positive input returns a literal numeral."""
    if not lam(term):
        return
    head = term[0]
    args = []
    for _ in range(3):
        if not app(head):
            return
        head, arg = head
        args.append(arg)
    x, c = map(tree, args[:2])
    if not x or not c or args[2] != 0:
        return
    for step in NAMES:
        q = product_clock(head, step)
        if q:
            # At zero the bracket gives Step or I. Z and I are an
            # implication algebra with I interpreted as one.
            if q.accepts_zero:
                value = step[0][0][0]

                def bit(t):
                    if type(t) is int:
                        return (x.accepts_zero, c.accepts_zero, False)[t]
                    return not bit(t[0]) or bit(t[1])

                zero = bit(value)
            else:
                zero = x.accepts_zero
            return Profile(step, q, c, x, not zero)


def compare(left, right):
    """Eventual running-record sign, None if outside the proved comparisons."""
    a, b = classify(left), classify(right)
    if not a or not b:
        return
    if a.count.compare(b.count) or a.seed.compare(b.seed) or a.readout.compare(b.readout):
        return
    if a.step == b.step:
        return 0
    if {a.step, b.step} == {SELF, FEEDBACK}:
        win = SELF if a.readout.compare(a.seed) > 0 else FEEDBACK
        return 1 if a.step == win else -1
    tier = {H: 0, LIVE: 1, READOUT: 1, POST: 1, START: 1,
            SQUARE: 2, SELF: 3, FEEDBACK: 3}
    if tier[a.step] != tier[b.step]:
        return 1 if tier[a.step] > tier[b.step] else -1


def check():
    import csv
    from pathlib import Path
    with (Path(__file__).parent / "results/wild/review.csv").open() as f:
        rows = {int(row["rank"]): row["program"] for row in csv.DictReader(f)
                if row["bits"] == "45"}
    for step, k in RANKS.items():
        bits = blc.encode(source(step))
        assert len(bits) == 45 and bits == program(45, k) == rows[k] and rank(bits) == k
        print(NAMES[step], k, bits)
    count = 0
    for clocks in ((0,), (0, 0), ((0, 0),)):
        for c in (0, (0, 0), ((0, 0), 0)):
            for x in (0, (0, 0), ((0, 0), 0)):
                def build(step):
                    return source(step, c, x, clocks)

                for step in NAMES:
                    term = build(step)
                    profile = classify(term)
                    assert profile.step == step
                    assert output(term, 0) == (0 if profile.strict else "I")
                    assert output(term, 1) == 1
                    count += 1
                win = 1 if tree(x).compare(tree(c)) > 0 else -1
                assert compare(build(SELF), build(FEEDBACK)) == win
                for middle in (LIVE, READOUT, START, POST):
                    assert compare(build(H), build(middle)) == -1
                    assert compare(build(SQUARE), build(middle)) == 1
                for larger in (SELF, FEEDBACK):
                    assert compare(build(larger), build(SQUARE)) == 1
    print(count, "sources, zero and one checked")
    assert compare(source(SELF), source(FEEDBACK, readout=(0, 0))) is None
    assert compare(source(POST), source(START)) is None
    assert classify(source(SELF, clocks=())) is None
    assert classify(source(SELF, seed=(0,))) is None
    assert classify((0,)) is None
    # Leave h and f rigid and count the h copies. Both binders are
    # present in the test, so h has index one and f has index zero.
    for y in (2, 3):
        for step in RANKS:
            term = (((step, 1), 0), numeral(y))
            v = 0
            k = {SQUARE: y*y, SELF: y**y}.get(step, y)
            for _ in range(k):
                v = 1, v
            v = v, numeral(y**y if step == START else y)
            if step == POST:
                v = v, numeral(y)
            assert nf(((term,),)) == ((v,),)
    for x in (0, ((0, 0), 0)):
        a, b = source(SELF, readout=x), source(FEEDBACK, readout=x)
        assert classify(a).strict and classify(b).strict
        print("winner", NAMES[SELF if compare(a, b) > 0 else FEEDBACK])
        for term in (a, b):
            bits = blc.encode(term)
            print(len(bits), rank(bits), bits)

    for t in range(1, 6):
        assert output(SWITCH, t) == t ** (t if t % 2 else t - 1)
    for step in (SELF, FEEDBACK):
        term = source(step, seed=SWITCH)
        assert output(term, 0) == 0 and output(term, 1) == 1
        print("alternating", NAMES[step], len(blc.encode(term)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
