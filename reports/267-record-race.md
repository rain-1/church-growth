# The eventual winner through 41 bits and eleven questions at 42

**R is the unique eventual winner among the 58,559,034 strict programs through 41 bits**, relative to the published census and the proof arguments below. It also beats every currently established strict 42-bit program eventually. At 42 bits [eleven possible challengers](../results/record-pending.csv) remain. None has yet been shown to be a strict function.

```text
R = λn. n H n n n
H = λh f y. y h f y
00010101011000000001010110111011010101010
41 bits, zero-based rank 212276627
```

[Detailed results](../results/record-race.csv) · [Run the audit](../record_race.py) · [New upper-bound rules](../record_bound.py) · [Transfer experiment](../results/record-transfer.csv)

## What is the victory condition?

Apply a closed source P to each $C_n=\lambda f x.f^{[n]}x$, starting at zero. Require a literal $C_{u_P(n)}$ as its full β-normal form at **every** input, without η. Write $U_P(n)=\max_{m\le n}u_P(m)$. The record in unshared BLC bits is $5U_P(n)+6$.

For each strict P other than R through 41 bits there is an $N_P$ such that $U_R(n)>U_P(n)$ for every $n\ge N_P$. The set of sources is finite, so a common threshold exists. We have no practical value for it. Indeed [another program wins against R at two](216-race.md). This result does not sort every pair, count reduction steps, compare arbitrary normal forms, or allow failure on a finite prefix.

[Note 172](172-minimum.md) gave the minimum length to beat every fixed row $F_{\omega^j}$ for finite j. That left open the possibility of a second program **of that length** that beats R. [Note 181](181-race.md) covered the earlier unknowns but explicitly left the rest of the archive outside its claim. The present argument also accounts for the positive decisions in those archives.

## Why one upper bound answers so many questions

Write $J=F_{\omega^\omega}$ with the [fundamental sequences and x-fold successor rule of note 167](167-landmarks.md). At $n\ge6$ the index r of R satisfies
$$J(n-1)<r(n)<J(n).$$
In particular R eventually beats every fixed $F_{\omega^j}$ by [the comparison in note 172](172-minimum.md). The same note supplies a fixed-row ceiling for every shorter eligible program. For any one fixed source it suffices to find **some** such ceiling on numerical answers. The increasing majorant absorbs all the finite early records.

We can obtain a ceiling by reconstructing the answer with a fixed recipe on integers, lists and first-order routines, by [the budget lemma](169-words.md). Counted loops may rebuild a routine from its predecessor. If a loop can instead replace a transformer that takes arbitrary routines as inputs, the argument stops. R uses this extra freedom. An especially useful alternative proof ignores the original shape of the output. If it is $C_k$ with $k\ge2$, appending M at input $M=C_n$, $n\ge2$, gives $C_{n^k}$. We can sometimes bound this **larger** number more easily.

That is why [row 38](247-barriers.md), despite its difficult stabilization question, can already be set aside here. It passes a [height bound](170-blocks.md) on a β reduct. If it fails strictness it cannot compete. If it passes, the bound already rules out a win.

## Audit of the archived positive decisions

The starting point is the packed [41-bit](../results/41/summary.csv) and [42-bit](../results/42/summary.csv) census. These counts refer to exact sizes. They include every original source even when many share a β reduct.

| Original proof mechanism | 41 bits | 42 bits |
|---|---:|---:|
| Data calculations and structural reductions | 26,375,383 | 48,768,241 |
| First-order routines and finite columns | 10,929 | 19,148 |
| Heights and stages | 388 | 827 |
| Finite orbits and balance | 23 | 9 |
| Returns and repeated blocks | 9 | 3 |
| Source equations, including five positive per-rank exceptions at 41 | 74 | 69 |
| Common β reduct with a program through 40 | 88 | 135 |
| Individually rechecked word, right and arrow proofs | 34 | 61 |
| **Archived yes** | **26,386,928** | **48,788,493** |
| Archived no | 215,835,766 | 403,785,576 |
| Archived open, examined below | 20 | 399 |

The [audit](../record_race.py) requires a recognized positive label, re-counts the bytes, checks the per-rank exceptions, and compares totals with both the census and the combinatorial count. It reconstructs the original sources at the selected ranks. The 223 shorter transfers all have a shared forward β reduct with a source through 40. Representative proofs can be filed under an earlier size. The checker searches both sizes and verifies both reductions. Confluence transfers strictness and the index, so the shorter ceiling applies.

For the other ordinary labels use the following translation of their mathematical proofs. These are **hand arguments about the proof mechanisms**. The audit assumes the archived labels were correctly assigned. It does not redo hundreds of millions of semantic decisions.

* **Data.** Use the [derivation translation of note 172](172-minimum.md) for the numerical interpreter, reduction, cycles, shared evaluation, structural erasures and stacks. Restore actual indices, letter counts, wrapper lengths and power exponents at each use of a proof slot. The [native pass](90-census44.md) uses the same positive repetition and exponentiation. The [folding](95-folding.md) and [suffix](98-suffix.md) variants unroll finite prefixes and counted repetitions or discard a prefix proved irrelevant. A later starting cutoff only changes a finite prefix. [Countdown](102-countdown.md) and [parity](117-parity.md) use arithmetic tests on these data and the surviving result. Never evaluate an opaque argument erased in the proof.
* **Columns.** For [pairs](94-pairs.md), [observations](99-observations.md), [mixed states](127-mixed.md) and [actions](129-actions.md), keep a first-order routine for each guaranteed probe. Its arguments are indices, lengths and finite tags, including any inner column parameters. An occurrence of self in a test names the state under construction. No column must accept an arbitrary external evaluator. Use the fixed update derivation on the preceding tuple of routines for the actual number of iterations. The same translation covers numerical maps, carriers, powers and their finite cycles as in note 172.
* **Height.** [Levels](109-case-nine.md), [draining](110-depth.md) and [stages](130-stages.md) construct an application table in height order. A table entry takes the exact counts as data. Build its row using the lower routines and a counted scan of the indicated operands, including explicitly repeated copies and precomposed updates. One dispatcher with height arguments suffices. For [right ranks](116-right.md) use increasing maximum height and then increasing smaller height.
* **Orbits.** Restore actual numerical indices in each [return orbit](107-return.md). The two preceding orbits, residue, position and remaining counts are ordinary data or a fixed tuple of numerical columns. The [balance equations](132-balance.md), [boundary](133-boundary.md), [two-cycle](134-two-cycle.md), [runs](135-runs.md) and [transport](136-transport.md) remove known blocks, shift a level or reduce to the previous columns. Iterate the equations on the computed lengths. A period controls the shape alone, so retain the arithmetic updates on every lap.
* **Returns.** [Copies](144-copies.md), [surplus](145-surplus.md), [neighbours](146-neighbours.md), [runs](149-runs.md) and [the spare step](152-spike.md) use block counts and columns of this kind. In [the whole-history case](148-history.md) a previous numerical value p selects the square through height p. Build each new lower-argument row before the new column, in its given order. Then return to the outer counted iteration. Its depth of recipe nesting stays fixed as p changes. For [triple](138-three.md) and [four-step](142-fixed.md) resets, represent $H_k$ by k. Construct $H_k$ on numerical data by k routine replacements. At each successive j construct $G_j$ on numerical or $H_k$ data by iterating the old routine and the already available H evaluator. The new numerical value may select the next height.
* **Source equations.** The [original syntax](154-origin.md) recovers steps erased by simplification. The [block equations](155-blocks.md) reduce to fixed answers, numerical powers, repeated operand blocks or routines built up a single height. A closed source reducing to a fixed positive numeral $C_p$ gives $n^p$ on the tail. The [staircase algebra](156-staircase.md) encodes each power by its level and multiplicity. Build the new row on lower operands first, then evaluate the new right column by that row and the preceding square. Each finite application tree is now a calculation on data.

### The danger of inferring growth from an arrow proof

R itself has a successful unrestricted [arrow proof](114-arrows.md). For every `words`, `right` or `arrow` source other than R we first rerun the prover with `max_order=1`. The only general map retained as an invariant then takes numerical data to numerical data. The [composition words](125-words.md) are finite sequences with repetition and the right-base blocks use the two-height order above. Unfold finite applications of the remaining syntax and implement the repeated step at its selected invariant. A split by parity just makes two fixed recipes.

All 18 word and 15 right proofs at 41 pass. The sole arrow source is R. At 42, all 26 word and 15 right proofs pass, as do 9 of 20 arrow proofs. **All eleven other arrow sources** admit independent ceilings, eight by [size change](264-size-change.md) and three by [marked maps](265-marked.md). Failure to find a low-order typing was a poor indicator of who could actually win.

## The former unknowns

At 41, [the old comparison](181-race.md) and [the completed census](213-finish41.md) give 11 rejections and 9 strict successes among the 20. Eight successes already had fixed-row bounds, four originally conditional. The ninth is S at rank 157839678. Its [direct comparison](216-race.md) puts its record below R for every input from three onward. This accounts for every program at 41 and proves the claimed uniqueness through that size.

At 42 there were 399 original questions. After [round five](263-round5.md), 161 still needed growth analysis once prior exclusions and bounds were applied. Here is how they fared, including the new strict proofs.

| First applicable reason | Strict yes | Strict no | Strict open |
|---|---:|---:|---:|
| [Return tables with a size bound](264-size-change.md) | 55 | 0 | 0 |
| [Marked maps](265-marked.md) | 38 | 0 | 4 |
| [History words](266-history-bound.md) | 0 | 0 | 3 |
| Specific first-order calculations below | 47 | 0 | 0 |
| [Demanded divergence](268-record-divergence.md) | 0 | 3 | 0 |
| Remain possible | 0 | 0 | 11 |

Each of the 47 calculations requires the indicated strict recognizer to succeed again on the source. These are the translations for the selected rows, numbered from one in [the original frontier](../results/42/frontier.csv).

| Rows | How to reconstruct the numerical answer |
|---|---|
| 54, 55, 115, 116, 253, 254, 370, 392, 393, 395, 381 | [Compressed spines and composition trees](223-return-tables.md) keep exact rigid chain lengths, repeat by the actual counts and concatenate finite words. |
| 17, 32, 48, 100, 187, 189 | [Cancellation](231-cancel.md) deletes paired reversals or the unused diagonal. Reconstruct the surviving identity action and its fixed suffix. |
| 34, 51, 191, 234, 262 | [Wrapped probes](232-diagonal.md) use the preceding height with an arithmetic copy count. Zipping returns the seed. A nested suffix is a counted list with skipped entries. |
| 69, 207 | [One more operand](238-columns.md) uses the numerical map at the preceding depth and the diagonal on smaller depth sums. Store constructor stacks as data and iterate the lower map. |
| 104, 141, 196, 118, 119 | [Deferred spines](233-flow.md) cancel pending operands against wrappers. In the shrinking-function argument only a counted residual and the final zero matter. |
| 107, 194, 195 | [Word ranks](234-obstruction.md) order application by the two sorted ranks. The fixed probe and rank-zero readout use explicit compositions and multiplication. |
| 121, 276, 277, 334, 339, 354 | [Stack equations](249-stack.md) reduce to fixed results, counted copies and the arithmetic state at a paired reset. |
| 282, 329, 336 | [Live operand](253-descent.md) returns the input. [Constant descent and the fixed diagonal](257-constant.md) lower the level or give the prescribed fixed value. |
| 346, 358, 375, 377, 378 | [Lazy powers](248-probes.md) unroll finite symbolic steps and repeat the stable data update by its count. The wrapper induction needs only the I column and returns M. |
| 347 | [Erasure](269-erasure.md) gives three successive self-powers from n. |

[Row 335](269-erasure.md) also has a new strict proof. Its independent size-change calculation is counted in the first line of the preceding totals.

## What is still worth investigating?

| Exact size | Strict yes | Strict no | Strict open, ceiling known | Strict open, still in play |
|---|---:|---:|---:|---:|
| 41 | 26,386,937 | 215,835,777 | 0 | 0 |
| 42 | 48,788,821 | 403,785,619 | 17 | 11 |

That is **107,347,855** established strict programs through 42. The remaining candidates are **56, 140, 177, 321, 323, 332, 338, 342, 345, 349 and 352**. Each needs either a counterexample, a conditional comparison, or a positive proof and a growth analysis. The [short list](../results/record-pending.csv) gives every BLC string and zero-based rank.

Here are their actual sources before reduction, with $D=\lambda x.x\,x$. The m in the last three lines is locally bound. Those sources first build the function by self-application and only then receive the input.

```text
 56    λm. m (λa. a a a) (λa. m (λb. b m a))
140    λm. m (D (λa b. b a m a)) m
177    λm. D (m (λa b. b (a m) a)) m
321    λm. m (λa b. a (λc. c b a)) m m m
323    λm. m (λa b. a (λc. c a b)) m m m
332    λm. m (λa b. b (b a) b a) m m m
338    λm. m (m (λa b. b a b a)) m m m
342    λm. m m (λa b. b a b a) m m m
345    D (λm a. m a (a m (λb. m) a))
349    D (λm a. m (a m) (λb. a (b a)))
352    D (λm a. m (a (m a)) (a (λb. m)))
```

A particularly useful comparison is 338 versus 342. Put $G a b=b\,a\,b\,a$, $X_0=M$, $X_{i+1}=G X_i$. The answers are exactly
$$X_{n^2} M M\quad\text{and}\quad X_{n^n} M M\qquad(n\ge2).$$
The first clock is $M(M G)$ and the second is $(M M)G$. This pair holds the update fixed while changing how long it runs. A theorem uniform in the height could answer both. A larger clock alone proves no ordering, since application can erase a previously enormous value.

## Transfer and reproduction

Apply only the three new general bounds to the 43–44-bit rows left unbounded in [note 181](181-race.md) and still eligible after round five. No rule names from the later strict proofs are used to award bounds here.

| Bits | Selected | New bounds on strict yes | New conditional bounds on open | Without new bound |
|---|---:|---:|---:|---:|
| 43 | 431 | 163 | 74 | 194 |
| 44 | 1,000 | 371 | 150 | 479 |

This is a transfer experiment on saved cases. The later archives have no whole-size comparison here. A blank bound is an abstention. The methods have seen related terms in earlier work, so these fractions should not be extrapolated to arbitrary programs.

```sh
python3 record_race.py
python3 record_race.py --csv | cmp - results/record-race.csv
python3 record_race.py --pending | cmp - results/record-pending.csv
python3 record_race.py --transfer | cmp - results/record-transfer.csv
python3 -m unittest test_record_race test_race41 test_positive42 test_ordinal40.Words test_ordinal40.Blocks
```

The detailed CSV contains exceptional archive rows and every old frontier row. The main tally adds the ordinary positive groups and the archived rejections. `below` on an open row means **if strict**, and `pending` means the audit found no sufficient reason. The historical ledgers stay unchanged. These are computer-assisted results and handwritten proofs, without Lean verification.
