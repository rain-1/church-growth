# The smallest surviving expression is now 41 bits

This note records the intermediate results at [d6fd311](https://github.com/rain-1/church-growth/tree/d6fd311). See [note 98](98-suffix.md) for the updated census, ledger and replay command.

Of the 22,173 distinct expressions left by the [41–44 bit census](90-census44.md), **9,329 now have verdicts**. There are 1,446 all-input proofs and 7,883 rejections. Some expressions occur in several programs, so this resolves **10,701 original programs**. A further 13 earlier programs are settled, four at 39 bits and nine at 40.

As before, a yes means that on every Church input Cₙ starting at zero, the program has a full β-normal form Cₖ for some k. We count no η conversions. A no includes both nonnormalization and terminating nonnumerical output. A search timeout cannot justify either conclusion.

| Bits | New yes | New no | Open before | Open now |
|---:|---:|---:|---:|---:|
| [39](../results/39/frontier.csv) | 2 | 2 | 33 | 29 |
| [40](../results/40/frontier.csv) | 4 | 5 | 162 | 153 |
| [41](../results/41/frontier.csv) | 122 | 516 | 1,363 | 725 |
| [42](../results/42/frontier.csv) | 172 | 788 | 2,385 | 1,425 |
| [43](../results/43/frontier.csv) | 406 | 2,552 | 6,759 | 3,801 |
| [44](../results/44/frontier.csv) | 810 | 5,335 | 14,081 | 7,936 |

The last four rows now have 329,280,236 yes, 2,779,749,530 no and 13,887 open. The open programs share **12,844 distinct reducts** under the same bounded forward simplifier. Of these, 409 have length 41. The [ordered list](../results/remaining44.csv) gives each expression, its multiplicity and the first representative program and rank. The shortest remaining length refers to this set of reducts, not the older 39- and 40-bit frontiers. We have made no new growth comparisons.

## Six smallest, six decisions

These are all the reducts shorter than 41 bits in the previous 22,173. Each is also an older program in its own right. The case numbers link to the new proof labels.

| Size and case | Verdict | Explanation |
|---|---|---|
| [39 / 329](../results/39/round5.csv) | First failure at 4 | [Level 252 survives](95-folding.md) |
| [39 / 109](../results/39/round5.csv) | Always numerical | [Each operand removes at least one level until depth zero](94-pairs.md) |
| [39 / 211](../results/39/round5.csv) | Always numerical | [A stack of wrappers counts down to zero](94-pairs.md) |
| [40 / 5](../results/40/round5.csv) | Always numerical | [A constant discards the whole argument](94-pairs.md) |
| [40 / 345](../results/40/round5.csv) | Always numerical | [Induct on a pair of tower heights](94-pairs.md) |
| [40 / 329](../results/40/round5.csv) | First failure at 4 | [Level 255 survives](95-folding.md) |

## What worked across the frontier

We combined all six sizes in one search. Six of the 13 newly decided earlier programs were already represented in the newer frontier. Seven added distinct proof tasks, making **9,336** rows in the [replay ledger](../results/round5.csv). One earlier program expanded to a reduct that a previous scan had already certified. The new proof agrees with it.

| First successful procedure | Distinct proofs |
|---|---:|
| Short rigid or finite arithmetic checks | 203 |
| Keep a larger clock exact | 69 |
| [Forget changing subterms](96-forgetting.md), including two original-syntax proofs | 954 |
| [Pair induction, countdowns and discards](94-pairs.md) | 180 |
| Finite flow analysis on the original syntax | 6,275 |
| Finite flow analysis after selected head contractions | 278 |
| [Recognize intermediate numerals in an iteration](95-folding.md) | 898 |
| [Recognize them before building an iterator](95-folding.md#catching-a-numeral-one-operation-earlier) | 479 |

The order affects these counts. We stopped looking for further proofs of the same expression once one worked. These are counts of successful search paths, not minimum proof lengths.

**Why keep two versions of the same program?** The finite flow analysis in [tail_flow.py](../tail_flow.py) represents possible closures using lambda sites, variable environments and bounded call histories. It checks that its final sets include all required consequences of the evaluation rules. Absence of a possible normal form at the root then proves failure to normalize. Merging more calls can introduce spurious possibilities. The position of applications and the point at which a value is passed as an argument can influence the precision of this approximation.

Of the 6,275 direct flow rejections, 3,599 used a representative different from the shared reduct. The other 2,676 used identical syntax. Different call histories, budgets and selected inputs were also tried, so these numbers alone cannot isolate the effect of simplification. Another 278 proofs use a residual after one, three or seven head contractions. Since those are forward β steps, confluence transfers the conclusion. Full-normalization failure alone says nothing definitive about where a lazy evaluator stops.

## Replay

Run these commands in the repository with assertions enabled.

```sh
python3 round5.py
python3 -m unittest test_round5 test_census44 test_census40 test_continue40
```

The first command verifies the common reduct for each source and reruns the recorded procedure without the search timers. The second includes direct numerical controls, the independent tower evaluator, and a scan of all four new binary ledgers. The per-size proof tables retain the original rank. For compactness the byte tables combine context parameters into a single label. The full parameters and source program are in `results/round5.csv`. For a negative decision the input is a witness, not necessarily the first. For a positive decision the input column is a cutoff for the induction or residue classes.

To rerun discovery, use the code from this revision with the **results directory from commit `d98943d`**, in a separate clean checkout with an empty work directory. The collect and publish commands write results. The following order keeps the previous proofs separate and runs the new search only on unresolved keys.

```sh
python3 frontier44.py points clocks forget structural raw contexts peel folding later deeper early
python3 round5.py collect
python3 round5.py publish
```

The search uses five workers and per-case CPU limits. Timings can change the set of discoveries. Replaying the saved proofs avoids this source of variation. In the published run we also compared the decompressed byte arrays to those before this pass and verified that all changes were confined to the resolved ranks. The software is tested and the arguments are documented, without machine-checked formalization of the entire census.
