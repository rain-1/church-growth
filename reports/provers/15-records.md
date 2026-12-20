# 15 · The running-maximum order and the races it cannot settle linearly

[Guide](README.md) · [First compiler](../../records.py) · [Twelve-residue compiler](../../records37.py) · [Pair comparison](../../records36.py) · [Atlas](../75-atlas37.md)

**Goal.** A strictly numerical program F gives C indexed by f(n). Its score is 5f(n)+6. At budget N let R_F(N) be the largest score for any input from 0 to N inclusive. Two programs are tied when their records agree at every sufficiently large budget. F wins strictly if R_F(N) > R_G(N) for every sufficiently large N.

A reader might expect nondecreasing records to form a linear order. They can overtake each other infinitely often. The exact timing of new peaks matters.

## Reduce an infinite prefix to a finite window

Suppose a tail is periodic in its choice of formula, with period d. For each residue, prove its formula eventually nondecreasing there. For the ordinary loop formulas this follows from increasing seeds and steps, nondecreasing counts and updates that raise the state. More elaborate [list and restart cases](../55-shifts.md) need their own arguments.

If any branch tends to infinity, the running maximum eventually exceeds every exceptional early value. Each residue's latest occurrence then matches or exceeds its earlier tail values. Hence for sufficiently large N the exact index record is

    max over 0 ≤ j < d of f(N−j).

If all tails are constant, separately evaluate the finite prefix and retain its maximum alongside the tail constants. An isolated early spike can win forever. The later [38-bit analysis](../84-ceiling38.md) found 888 early peaks exceeding the tail maximum. For an eventually increasing, unbounded function with no phase drops the newest value suffices directly.

## Compile each possible date of a peak

Use a proved eventual rank for each branch. A candidate is (branch, age). Age j means replace **every occurrence** of n in that branch by N−j, including exponents, seeds and loop counts. Two branches with the same age keep their old order. For an increasing branch at different ages, the more recent value wins.

The compiler scans backward starting at age zero. A branch no higher than one already seen at a more recent date cannot improve the answer when the relevant branch formulas are nondecreasing across those arguments. That cross-date comparison needs monotonicity on the extended formula or a separate shift argument. Mere monotonicity along a single residue suffices only for the initial window reduction. Keep candidate increases in rank and compare their shifted positions.

The function `position` uses proved insertion cuts for the delays found in the census, including some conditional on the budget residue. It encodes the gap in the current order, a branch tie-break and recency. Unsupported combinations can trigger assertions. For example, a stored peak s^(s^s) from s = N−1 can lose to 2^(N^N) even though N^(N^N) beats it. The logarithm ratio for the delayed comparison is

    ((N−1)^(N−1) log(N−1)) / (N^N log 2)
        ~ log N / (e N log 2) → 0.

A single input of delay reverses this comparison. The [shift table](../55-shifts.md) and [staircase proof](../56-stairs.md) justify such placements.

## Compare vectors, then build a browsing order

In the through-37-bit inventory all relevant periods divide twelve. Compile the winner for each N modulo twelve, using the least common alignment even for shorter periods. Group identical eventual records. To compare two vectors use corresponding coordinates.

* All strict signs in one direction give eventual strict dominance. Take the maximum of the finitely many starting thresholds.
* Both strict directions somewhere give infinitely many wins on each side.
* One strict direction and some equality give infinitely many ties. Neither side is eventually strictly larger. All equality gives one record law.

For browsing, sort each vector's positions greatest first and compare the resulting lists lexicographically. Equal lists define a **stratum**. Break remaining ties by the original vector. This is compatible with strict dominance because a coordinatewise strict increase increases every order statistic. Sorting discards phase information. A greater stratum alone cannot prove victory. A separate layer is one plus the greatest layer of a strictly dominated law, with an empty maximum of zero. This dynamic program gives longest-chain length.

## Check the smallest timing difference directly

Records 112 and 113 use the same increasing peak formula 5s^(s^s)+6. One last reached it on a multiple of six, the other on a multiple of four. At N = 4 the second peak is more recent. At N = 6 the first is more recent. These are residue examples on the eventual tail. The following reads the [published laws](../../results/records37/laws.csv) and independently derives the mask from the dates.

```python
import csv

with open("results/records37/laws.csv") as f:
    rows = {r["record"]: r["branches"].split() for r in csv.DictReader(f)}
def ages(key):
    seq = rows[key]
    assert all(t.split("@")[0] == "680000000000" for t in seq)
    return [int(t.partition("@-")[2] or 0) for t in seq] * (12 // len(seq))
mask = "".join("A" if a < b else "B" if a > b else "="
               for a, b in zip(ages("112"), ages("113"), strict=True))
assert mask == "====BBAABBBB"
```

The [final ledger](../75-atlas37.md) places 5,305,195 numerical programs in 4,886 laws and 4,873 strata. Of all pairs, 11,933,082 are strictly ordered, 884 trade wins and 89 have recurring ties with an intermittent winner. The longest strict chain has length 4,799. [All exceptional masks](../../results/records37/incomparable.csv) are published. The vector comparison is automatic given the branch order and shifted cuts. Some cuts are supplied by hand. [A correction affecting two old pairs](../69-correction.md) is a reason to keep the mathematics and the data audit distinct.
