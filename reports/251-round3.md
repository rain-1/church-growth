# Third round at 42 bits

**26 of the 94 remaining programs decided.** We proved 24 universally numerical and found two different reasons for failure. Of the [original 394](228-census42.md) strict questions, 326 are now settled. Row 38 is still open, as are 67 others. The complete strict census ends at 41 bits.

The input is $C_n=\lambda f x.f^{[n]}x$ at every natural n, starting at zero. The output must have a literal Church numeral as its full β-normal form up to α-renaming, without η. A normal form of the wrong shape or absence of a full normal form refutes this condition. The [ledger](../results/strict42-round3.csv) retains every source that was open [after round two](240-census.md), including undecided sources. No growth comparison has changed.

| Bits | Incoming | New yes | New no | Open now | All yes | All no |
|---:|---:|---:|---:|---:|---:|---:|
| 42 | 94 | 24 | 2 | 68 | 48,788,788 | 403,785,612 |
| 43 | 539 | 12 | 0 | 527 | 89,014,039 | 751,900,153 |
| 44 | 1,312 | 63 | 0 | 1,249 | 165,096,721 | 1,408,233,782 |

## What worked across sizes?

| Method | 42 bits | 43 bits | 44 bits |
|---|---:|---:|---:|
| [Lazy reduction, probe induction and argument wrappers](248-probes.md) | 10 | 11 | 59 |
| [Constant stacks, exact clocks and pairs of probes](249-stack.md) | 15 | 1 | 4 |
| [Divergence by a demanded chain of expanding powers](250-escape.md) | 1 | 0 | 0 |

All three methods ran independently. On these incoming rows no two methods claimed the same source. The [probe interpreter](../probe_round42.py) transferred best. At 44 bits alone, it found 34 proofs by induction on a finite table of arguments, 22 by lazy power evaluation and three by checking zero under the binder. This compares reach on saved frontier sets. These sets are already biased toward failures of the earlier methods.

## Two different kinds of gap

| Row | Numerical domain | First failure |
|---:|---|---|
| [64](250-escape.md) | Zero and all positive inputs coprime to three | At 3 it exposes a lambda whose body cannot normalize. At 6 and every larger multiple of three even weak-head reduction diverges. |
| [113](249-stack.md) | All even inputs plus 1 and 3 | At 5 the result has five binders. Every input has a full normal form. |

The five smallest open rows are now 38, 56, 61, 76 and 85. Row numbers are one-based in [the source frontier](../results/42/frontier.csv). Earlier reports and ledgers retain the historical results.

## Reproduce

```sh
python3 census42_round3.py --transfer
python3 census42_round3.py --lookup 000101100001100111010000111001011011000110
python3 census42_round3.py --replay --transfer --csv > /tmp/round3.csv
cmp /tmp/round3.csv results/strict42-round3.csv
python3 -m unittest discover -p 'test_*42*.py'
```

The [driver](../census42_round3.py) checks the source, rank and previous status at each join. The replay path recomputed the previous overlays and reproduced the new ledger byte for byte. All 72 tests passed. Applying the new procedures to decisions from the two previous strict passes gave 15 agreements and no conflicts. At inputs zero through six the independent graph reader with budget 4,096 returned 620 numerical answers on the 99 new positive programs and exhausted its budget 73 times. These observations check consistency. Universal claims rest on the handwritten proofs and executable sufficient tests. No proof assistant was used.
