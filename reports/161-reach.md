# Which numericality proofs matter after the first success?

On the [359 original 41-bit expressions](../results/cases41.csv) we ran **37 methods separately**. At 100 ms of CPU time per method and term, they recovered 349 verdicts. Exactly **27 methods are indispensable** to reproduce those wins. Giving the ten missed terms a second pass recovered all ten, including cases 9, 83 and 132.

We ask whether F Cₙ has a full β-normal form literally equal to a Church numeral for every n ≥ 0. No η steps. A single divergence or a wrong normal form refutes this. A negative result on its own does not distinguish the two. Neither side decides eventual dominance or the ordering of running maxima.

## Who solves the hard cases?

These counts come from the [term-by-method matrix](../results/reach/church.csv). Each entry point receives just the reduct. Every positive argument includes the required prefix checks. Verdicts are compared with the archive after search. The [replay test](../test_reach_church.py) invokes each recorded winner again without the competition timer.

| Original list | Cases | Recovered | Just one method won | Minimum methods |
|---|---:|---:|---:|---:|
| Always a numeral | 221 | 212 | 124 | 17 |
| A counterexample exists | 138 | 137 | 46 | 11 |
| Both questions together | 359 | 349 | 170 | 27 |

The combined minimum can be smaller than the sum because one method can prove both kinds of result on different inputs. The [summary](../results/reach/church.json) supplies a witness per indispensable column in `41.constraints`. Each has a term on which it alone won. Taking all 27 columns covers the whole recorded union. This proves minimality and uniqueness for this run. The same calculation on [Lambweh's broad WHNF panel](https://github.com/rain-1/lambweh/blob/master/reports/87-reach.md) takes eight of 25. The two samples have different selection criteria and cannot establish a relative difficulty of the underlying decision problems.

| Method | Question on this panel | Wins | Sole wins | CPU time for 359 calls |
|---|---|---:|---:|---:|
| [DAG evaluation](../dag38.py) | Counterexample | 82 | 18 | 8.14 s |
| [Guarded cyclic applications](../guard41.py) | Counterexample | 77 | 6 | 0.83 s |
| [Orbit and induction by parity](../hybrid41.py) | Universal | 62 | 7 | 7.92 s |
| [Nested application rows](../nested41.py) | Counterexample | 55 | 2 | 3.73 s |
| [Finite demand table](../demand_table.py) | Counterexample | 49 | 0 | 0.22 s |
| [Intermediate stages](../stages41.py) | Universal | 34 | 1 | 0.38 s |
| [Depth drain](../drain41.py) | Universal | 30 | **29** | 0.008 s |
| [Countdown](../stacks41.py) | Universal | 16 | **16** | 0.003 s |

The depth drain compares two iterators against a shared depth budget. It is the strongest contributor by sole wins on this list. Guarded applications have the largest reach on the pooled sample, 103 of 184 negative cases. Cheap redundancy also has value. The small table returned 49 proofs faster in aggregate than either method that covered all 49.

## Which inclusions survive?

On the first panel six active columns have a strict superset among the others. The [directional differences](../results/reach/church_pairs.csv) record witnesses.

* Every `table` win also went to both `guard` and `nested`. Both inclusions survive all 55 table wins across both panels.
* Each of `force1` and `force2` was covered by `guard`, and `arrow` by each of `compose` and `right`. These also survive pooling.
* The ten `wide` wins were covered by `dag`. This inclusion survives the **initial** pooled run. Case 132 is a warning. On the extended pass `wide` alone recovered it.
* All 25 `levels` wins went to `stages`. This one breaks. The 25 were positive proofs. On the larger panel `levels` uniquely refutes three programs, a verdict `stages` does not produce. One witness is `0001010101010110101000000101101110110101010`. Even on the original list, retrying cases 9 and 122 gave sole wins to `levels`.

The transfer panel has 119 expressions. From rounds 10 to 16, group the reducts of length 42–44 by historical proof name and verdict. Take up to three from each group, longest first, breaking ties by bits. It deliberately tests specialist cases and uses no unseen-data claim. The first run recovered 69 of 73 positives and all 46 negatives. The frozen 27-method set missed exactly those three refutations among the 115 recoveries. The pooled optimum is 28 of 37 for 464 wins out of 478.

## What changes with time?

The [second matrix](../results/reach/retry.csv) contains **only** the 14 missed rows. We restarted all 37 methods independently with two CPU seconds each. All 14 were decided and no external timer fired. There were 17 winning cells. In the first panel, observations with a parity split handled cases 1, 2, 10, 75 and 97. Ordinary observations also handled 1, 2 and 75. Levels took 9 and 122, pull took 77, stages took 83 and wide took 132. On the larger panel levels recovered three more positives and pull one.

This is a diagnostic second pass. Its rows were selected by failure. Combining it with the first run would not measure a uniform two-second budget. In the first run 1,489 cells on the original list and 561 on the larger panel hit the external timer. An apparent sole win is always conditional on competing searches and their budgets.

## Reproduction

From Church Growth on Linux, with Lambweh in the adjacent directory for the shared analysis and optional offline viewer, run

```sh
python3 reach_church.py -j 3
python3 reach_church.py --retry --seconds 2 -j 2
python3 -m unittest test_reach_church
python3 ../lambweh/reach_analysis.py results/reach/church.csv
python3 ../lambweh/reach_explorer.py
```

The [runner](../reach_church.py) enumerates 37 entry points drawn from the historical searches, including separate forcing probes, left and right argument rules, and ordinary and parity-split observations. There is no first-success gate across columns. Methods can share subroutines, try several internal parameters and hit internal work limits. We omitted source-dependent searches, closed-index lookups, growth comparisons and some parameter sweeps. The 41 panel uses reduct lengths and case numbers, not a census of all programs of that source size.

A 1 means a matching verdict, 0 an ordinary miss including native limits, ? an external CPU timeout and ! a caught resource exception. The worker address-space limit was 950 MiB. We used CPython 3.15 on Linux. Exact timings and wins close to a timer boundary can vary. The [cost ledger](../results/reach/church_cpu.csv) includes unsuccessful attempts. The analysis treats each covered expression as one unit, regardless of how many original programs simplify to it. Equal-share credit splits the unit among all winning columns. For the minimum portfolio, the analysis intersects every nonempty winner set, discards redundant supersets, and searches the remaining choices exhaustively.
