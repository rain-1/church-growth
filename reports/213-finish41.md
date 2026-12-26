# Strict numericality through 41 bits

**Every closed binary lambda program of at most 41 bits now has a strict verdict in the research census.** Of 526,039,969 programs, 58,559,034 always return a Church numeral and 467,480,935 fail on at least one input. These are counts of programs. Several programs can compute the same function.

[The 84 closing decisions](../results/strict41-finish.csv) · [Proof dispatcher and archive reader](../census41_finish.py) · [54 further decisions at 42–44 bits](199-transfer.md)

## The question we settled

For a closed source $P$ of the specified BLC length ask

$$
\forall n\in\mathbb N\;\exists k\in\mathbb N\quad P\, C_n \longrightarrow_\beta^* C_k,
\qquad C_j=\lambda f x.f^{[j]}x.
$$

Start at zero. Use full β-normalization up to renaming bound variables. There is no η rule. For example, the identity is a normal form but fails the literal test even though its η expansion can represent one. Normal order finds the normal form if one exists. Confluence allows us to choose more convenient reductions inside proofs.

A positive verdict needs all inputs. A negative verdict needs one failure. Possible proofs include a wrong number of binders, an obstruction to ever reaching the required shape, or genuine divergence of the computation demanded at the head. We give an input for each rejection without claiming it is the least one.

This is a computer-assisted mathematical census. The new code checks source identities, finite calculations and theorem hypotheses. The inductions in the linked notes remain hand proofs. The result relies on the earlier census and is not Lean-verified. It leaves questions about unrestricted totality, exact domains and the growth order. The complete [running-maximum order](75-atlas37.md) still ends at 37 bits.

## Why the last list had 84 entries

There were 193 original exceptions in [39](../results/39/frontier.csv), [40](../results/40/frontier.csv) and [41 bits](../results/41/frontier.csv). Two previous passes settled 109 of these. In particular a *conditional* upper bound describes what happens **if** the answer is numerical. It cannot decide strict numericality by itself. We included those sources in this pass.

| Bits | Original open | Earlier yes | Earlier no | Left to decide | New yes | New no | Open now |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 39 | 29 | 11 | 4 | 14 | 12 | 2 | 0 |
| 40 | 144 | 53 | 35 | 56 | 45 | 11 | 0 |
| 41 | 20 | 4 | 2 | 14 | 5 | 9 | 0 |
| **Total** | **193** | **68** | **41** | **84** | **62** | **22** | **0** |

The [archive audit](../census41_finish.py) counts the byte labels in each packed ledger, checks them against the summaries, and recovers the open positions. It checks every exceptional program in both directions against the [BLC enumeration](../ranges.py), then joins by exact source with [the first overlay](../results/ordinal40.csv) or [the second](../results/race41.csv). On still-open and conditional entries it runs every new module and refuses conflicting results. A missing verdict at 39–41 aborts the audit. This checks coverage without rerunning the original search or modifying the historical ledgers.

| Bits | Programs | Always numerical | Fails somewhere |
|---:|---:|---:|---:|
| [Through 38](83-census38.md) | 82,811,806 | 9,688,712 | 73,123,094 |
| [39](../results/39/summary.csv) | 70,125,402 | 7,893,396 | 62,232,006 |
| [40](../results/40/summary.csv) | 130,880,047 | 14,589,989 | 116,290,058 |
| [41](../results/41/summary.csv) | 242,222,714 | 26,386,937 | 215,835,777 |
| **Through 41** | **526,039,969** | **58,559,034** | **467,480,935** |

The 39–41 links in this table point to the original counts before the two rounds of corrections. Add the verdicts in the preceding table to reproduce the current counts.

## What worked at 39 and 40 bits

* [Two descending stacks and two Boolean squares](188-columns.md) use the number of pending arguments as a budget for erasing height. [Restarting a tower](189-restarts.md) explains why that budget can become insufficient even at three. [Two clocks](190-clocks.md) give an all-input proof and a separate counterexample at seven.
* [Marked arguments](191-marked.md) use finite sets of possible outputs after first proving that each represented operation is defined. [Paired updates](192-double.md) also recover 18 older tail proofs by checking their missing prefix. [Three shape failures](193-rotations.md) and [one affordable extra level](194-reversals.md) separate superficially similar cases.
* [Moving heights](203-reversal.md) cover ten programs. Two samples suggest an equation, then the prover must discharge every recursive dependency of its induction step. The replay visits 852 rows across 34 input classes. Two key lemmas are [a uniform reset after six appends](204-reset.md) and [a descent for odd counts](205-odd.md). The latter note also covers ten shorter calculations.
* In [case 40.122](207-rotation.md) an intermediate numeral of index c creates a rotation of length $c/2$. We can follow a complete turn symbolically. The output on six normalizes to **one** leading binder, so the program fails.

## Every remaining 41-bit source

These are zero-based ranks among programs of exactly 41 bits. See the [closing CSV](../results/strict41-finish.csv) for the corresponding bit strings. The [preceding report](181-race.md) covers the other six verdicts.

| Rank | Verdict | What makes the proof work |
|---:|---|---|
| 157839678 | Yes | [Compress two gaps while preserving every comparison](209-swapped.md) |
| 163409175 | No at 2 | [Four offsets suffice in an infinite application table](202-strip.md) |
| 168226150 | No at 3 | [An odd tower keeps a single binder](196-builder.md) |
| 168241529 | No at 2 | [The middle iterate is numerical, the next is not](201-return.md) |
| 170992298 | No at 4 | [The same demanded gap returns](211-gap.md) |
| 221763933 | Yes | [The exponent pays for the whole height](200-saturation.md) |
| 221780940 | Yes | [Two small periodic tables handle all clocks](195-clock-colours.md) |
| 221828519 | Yes | [A map preserving every depth bound](197-depth.md) |
| 221830900 | Yes | [The other order of application](197-depth.md) |
| 221848685 | No at 2 | [A grammar keeps a pair at the head](208-spiral.md) |
| 221849143 | No at 2 | [A delayed copy returns before any spare argument is used](210-loop.md) |
| 221851504 | No at 0 | [An invariant excludes every numeral on every input](198-erasure.md) |
| 224120533 | No at 2 | [Arithmetic disappears and leaves a permanent head redex](206-vanishing.md) |
| 224126070 | No at 0 | [Two arguments reproduce their product](206-vanishing.md) |

Five of these nine refutations exhibit weak-head divergence. For 221848685 and 221849143 the exact domain is $\{0,1\}$. The erasure proof for 221851504 needs no conclusion about termination of the residual. And for 170992298 we can still ask what happens on odd inputs. [The odd reset calculation](212-odd-reset.md) proves a partial result there.

Of the ten ranks for which the previous pass had neither a strict answer nor a growth bound, **only 157839678 is strict**. This makes its growth an especially good next question. The four other positive answers had conditional growth bounds already. Nothing in that observation rules out faster growth among programs classified before this frontier.

## What came from ε₀?

The two existing recognizers made **zero direct matches** on the 84 originals or their simplifications. The useful idea from [the polymorphic construction](186-polymorphic.md) was to prove how a whole class of operators acts at every admissible level. That way an iterator can be justified even if we cannot compute its count. The clearest examples are the depth-preserving maps in note 197 and the table for rank 157839678 in note 209. Neither argument establishes an ε₀ growth rate.

Some of the new methods recognize whole grammars of programs. Others check a specific theorem after a source match. The [transfer experiment](199-transfer.md) measures the difference in practice. The marked-height method alone settled 37 additional sources beyond 41 bits.

## Reproduce or query

Run from the root of the repository.

```sh
python3 census41_finish.py --archive
python3 census41_finish.py
python3 census41_finish.py --csv | diff - results/strict41-finish.csv
python3 census41_finish.py --lookup 00010001010110100110101000000101101110110
python3 census41_finish.py --templates
python3 census41_finish.py --transfer
python3 -m unittest test_census41_finish test_strict39 test_strict40special \
  test_finish41 test_finish41b test_erase41 test_loop41 test_spiral41
```

The query prints the source, rank, decision, theorem label and auxiliary value. For a negative this last field is a counterexample. Older positive labels can carry a tail threshold. The archive query covers 39–44 bits. Without `--lookup` a supplied source is tested by the new rules alone, so even a previously solved program can return `unknown`. The transfer pass permits unresolved sources. It leaves 394, 917 and 2,164 at 42, 43 and 44 bits, respectively.

For a wider replay, including the previous 173 decisions or conditional bounds at 39 and 40 bits, set `LAMBWEH` to a Lambweh checkout with its through-50 lookup built as described in [the transfer report](166-through50.md). Along with the closing tests, we ran the following on kbld.uk. All 57 tests across the two commands passed. The two new CSVs also reproduced byte for byte.

```sh
python3 -m unittest test_ordinal40 test_epsilon test_polymorphic test_race41
```
