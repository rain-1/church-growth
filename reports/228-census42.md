# Let a return table propose a theorem, then try it at two larger sizes

**180 more strict questions settled at 42 bits. 214 remain.** On the same frozen lists at 43 and 44 bits, the procedures gave 955 further decisions. All results are in the [per-source ledger](../results/strict42.csv). Prior editions remain unchanged.

## What counts as a proof?

Apply a closed source P to $C_n=\lambda f x.f^{[n]}x$ for every natural n, including zero. Use full β-normalization up to α-renaming, with no η rule. A yes requires a literal $C_k$ at every input. A no requires at least one failing input. An identity with one binder, for example, fails just as decisively as a nonterminating computation. The no column includes both kinds of evidence. The witness need not be minimal. A search timeout has no bearing on the verdict.

The [previous census](213-finish41.md) completed strict numericality through 41 bits. At 42 the [byte archive](../results/42/summary.csv) originally left 399. [Two earlier decisions](../results/race41.csv) and [three transfers](../results/strict41-transfer.csv) leave the 394 considered here. The old growth bound on 210 was conditional on the answer being numerical. We needed a fresh strict proof in every one of those cases.

| Prior knowledge at 42 | Yes | No | Still open |
|---|---:|---:|---:|
| Conditional bound | 72 | 0 | 138 |
| Open without that bound | 94 | 14 | 76 |
| Total new pass | 166 | 14 | 214 |

Exactly 42 bits now has **48,788,663 yes, 403,785,591 no and 214 open**, totaling 452,574,468. The first open program in enumeration order is rank 295220684, `000100011010010110010110000001101101000110`.

## Why this worked

The most useful combination was to compute **what a call could return if it finished**, then use those very return sets to certify that recursive calls get smaller. The [return-table proof](223-return-tables.md) treats the operator and operand heights and their maximum as three simultaneous measures. One edge may pass the only useful decrease to the other argument. Composing the inequalities around a loop recovers that decrease. This handles 51 programs, including six where a coarser choice of closure tags worked better under the search budget. A separate word termination proof discharges 24 more with the same return analysis. The remaining rules in that module cover 33 compressed powers, 17 stacks, 16 forests of operators, two constant diagonals and six composition trees. A [comparison of construction depths](229-depth.md) and two related inductive rules handle another seven. Row 2 turned out to be constant zero. [Cancellation under iteration](231-cancel.md) proves ten more, including a constant one at row 17.

The [negative searches](224-relay.md) include a two-letter invariant for non-erasing terms. A count that looks exhausted in the current value can be replenished by a pending instruction. Five such programs have no full normal form on **any positive input**. Six other failures use shared reduction. Three more have complete domains, with weak-head divergence off the domain.

| Zero-based rank | Inputs with numerical output |
|---:|---|
| 388124404 | Zero and all positive inputs not divisible by three |
| 414317051 | Zero and every odd input |
| 414189337 | Zero and one |

All positive methods run independently of the rejections at each source. A conflict aborts the census. Within the positive portfolio the first successful proof gets credit, so counts by rule do not measure unique power or subsumption.

## Do the proofs travel?

| Bits | Tested after earlier passes | New yes | New no | Open |
|---:|---:|---:|---:|---:|
| 42 | 394 | 166 | 14 | 214 |
| 43 | 917 | 289 | 5 | 623 |
| 44 | 2,164 | 637 | 24 | 1,503 |
| Total | 3,475 | 1,092 | 43 | 2,340 |

This tests reuse on existing exceptional lists. It is not a blinded trial. The population has already survived earlier methods. Some rules were developed by studying individual sources. No growth ranking follows just from a yes.

## Replay

Run from the root of Church Growth with Python assertions enabled.

```sh
python3 census42.py --archive
python3 census42.py --transfer
python3 census42.py --csv --transfer | cmp - results/strict42.csv
python3 census42.py --lookup 000001000110100101110000001011011010000010
python3 -m unittest test_census42 test_positive42 test_negative42 test_depth42 test_cancel42
```

[The dispatcher](../census42.py) checks the source-to-rank and rank-to-source bijections, verifies the preceding transfer ledger against a fresh replay and accounts for the complete population. The archive option scans all 452,574,468 label bytes and compares both the histogram and the 399 original open ranks. The CSV keeps open rows, so filtering on `bits` and `strict` gives the new work lists. The `row` field counts from one in the original frontier of the corresponding bit size. The lookup also handles inherited results.

As an independent falsification check on the 166 new positives, the graph reader with a 4,096-node budget returned a literal on 555 of the 830 inputs from zero through four, exhausted resources on 275 and contradicted none. These observations cannot establish the universal claims. The mathematical arguments in the four notes and the earlier archive are premises of this research result. There is no Lean verification here. Computations ran on kbld.uk.
