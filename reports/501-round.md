# 501. The search for a universal running record at 38–41 bits

We revisited **732,393** open candidates from [the 65 million program experiment](495-unrouted.md). The new searches excluded **719,488** of them. There are **12,905** left in this subset, including **517** of the 955 we started with at 38 bits.

No new universal program emerged. [The 93-bit interpreter](499-shorter.md) remains our smallest proved construction. The general size interval from [the unrestricted census through 34](302-census.md) and that construction remains **35–93 bits**.

| Bits | Open before | Newly excluded | Still open, with BLC and ordinary syntax |
|---:|---:|---:|---:|
| 38 | 955 | 438 | [517](../results/round501/open38.csv) |
| 39 | 116,073 | 114,811 | [1,262](../results/round501/open39.csv) |
| 40 | 215,469 | 211,976 | [3,493](../results/round501/open40.csv) |
| 41 | 399,896 | 392,263 | [7,633](../results/round501/open41.csv) |
| **Total** | **732,393** | **719,488** | **12,905** |

The initial pools were different. The 955 at 38 bits had already survived much more work. At 39–41 the previous count was taken immediately after the uniform pass. Counting from the original **2,803,829 unrouted programs** of these four sizes, cumulative coverage is 99.54%. Over all 65,055,964 unrouted programs through 46 bits, 46,510,773 are now excluded and 18,545,191 remain. The [42–46 lists](../residual495.py) are unchanged.

These denominators matter. We started from programs where one particular routing algorithm failed. The [earlier search](489-wild.md) also has other review lists, including [2,543 higher-order candidates](../results/wild/review.csv). No minimum size or complete census follows from the percentages here.

## What we are trying to find

Supply a closed BLC program P with $C_n=\lambda f x.f^{[n]}x$ at no cost. Use full normal-order β normalization without η. Only a literal $C_k$ scores k. Keep the highest score so far,

$$
R_P(N)=\max\left(\{-1\}\cup\{k:\exists n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\right).
$$

We want $R_P$ eventually strictly above **every total computable function**. The individual evaluations remain partial computable. Universality as an interpreter with an efficient input encoding suffices by [499](499-shorter.md). The record property by itself does not demand that P implement an interpreter.

Any computable upper bound on successful indices from some input onward rules out the target. Take its bounded maximum through N and include a constant for all earlier hits. A proof of normalization on a tail also suffices, since then we can compute all answers in that tail through the cutoff. Neither argument has to find the constant or settle the finitely many early inputs. A large observation, a timeout and an irregular pattern of misses all leave the question open.

## What the search found

* **Three equal answers with different explanations.** Three programs return 65,536 on input two. The earlier finite test recorded no numeral at all for rank 27834382. [The frame theorem](502-frames.md) separates a single tower from two Ackermann-scale diagonals. One of the latter normalizes on every input and produces a numeral only at positive even inputs.
* **A type that can include divergence.** [The guarded grammar](503-guarded-tables.md) searches 8,362 three-grade and 34,604 four-grade application tables. Its numerical grade can contain a divergent term. The proof uses what an observation with two arguments forces, avoiding any assumption of totality for that grade.
* **Two clocks in one iteration.** [Transporting an observation](504-transport.md) reveals $n^n$ on inputs $6,11,16,\dots$ in a program with no recorded hit through 32. Another program runs its inner counter backwards by two at every outer step.
* **A graph can count through a stack of unbounded length.** [Restoring a saved block](505-blocks.md) gives a cap of four for 41-bit rank 205438544. A four-state calculation proves the cap is attained on every positive multiple of four. The general family has the same period with peak $k^k$.
* **Self-application and the triangular numbers.** The first two ranks remaining after the preceding passes share a cancellation law from [294](294-words.md). [Adding their operators to the frame grammar](506-triangular.md) proves normalization of arbitrary finite application trees in the larger class and adds 65 exclusions.

## How much did the methods overlap?

The [955-row matrix](../results/round501/matrix38.csv) records the first four methods independently. The final column credits just one proof in the order shown. A cap of $-1$ means no numerical exit on the covered tail. A blank cell means no saved proof by that method. The `observed_max` field comes from [the earlier finite test](498-period.md), where $-1$ means no completed score. Observations play no role in proof selection.

| First round at 38 bits | Successful | Only success among these four | Credited |
|---|---:|---:|---:|
| Weighted stack graph | 192 | 135 | 192 |
| Guarded tables | 224 | 169 | 172 |
| Frame grammar | 23 | 15 | 16 |
| Transport | 13 | 6 | 6 |
| **Union** | **386** | **325** | **386** |

Every method contributes unique cases. Transport has the fewest unique exclusions and supplies the most detailed answers. At rank 28516405, for example, the graph caps the score at one, the frame proof establishes eventual normalization and transport gives the exact tail score of one on $3\bmod4$, with misses elsewhere.

The second round gives another 36 graph proofs, seven further table proofs after overlap, and nine triangular proofs. The tables were also tried with more β contractions, with the simplified program and on the two programs
$$
\lambda j.P(\lambda f x.f(j f x)),\qquad \lambda j.P(\lambda f x.j f(f x)).
$$
Both supply $C_{n+1}$ when given $C_n$, by β alone. A table accepting either from input three therefore excludes positive scores for P from input four. At 38 bits this shift gave two proofs, both also found by the larger graph. The refinement files record the view as 0 for deeper search, 1 for simplification, 2 and 3 for the two shifts in order.

Among the 517 still open, 332 have at least one numeral recorded through input 32. Just 131 have a positive one, with a maximum completed value of 32. The two hidden large examples above are a warning against prioritizing on that column alone.

## Reproduction and accounting

The [summary CSV](../results/round501/summary.csv) partitions each old open count into credited methods and the new open list. Counts in a row after the first two columns sum to the old open count.

* `deep` credits the additional native exclusions at 39–41. [The driver](../sweep501.py) checks the count and SHA-256 digest of the entire decompressed native decision stream, checks that every new survivor belonged to the previous open ranks, then regenerates the source and β simplification for those ranks.
* `follow` credits 399,073 more exclusions from [the earlier follow-up checks](../small495.py). The archived `follow*.csv.gz` files cover every deep survivor at these sizes. They include the grammar, closed-source weak-head flow, shape and arithmetic tests, variants and application tables. Timing cutoffs in fresh discovery only control what is attempted. Replay has no discovery timeouts.
* `graph` through `retry` use the [first graph batch](../graph505.py) and [additional proofs](../finish501.py). The `blocks*.csv.gz` files store the graph policy, original or reduct flag, score cap and task count. The `extra*.csv.gz` files give labels on every first-batch candidate. At 38 bits multiple labels are separated by a vertical bar. At larger sizes the first saved proof wins. `fixed` is [symbolic collapse](500-eight.md). `retry` credits longer trials of earlier methods.
* `wide` is the larger graph batch. `refine` credits the other [guarded-table views](../refine501.py) on the same pool after subtracting overlap. `triangular` is the [clock extension](../tri506.py) on the remaining programs. [The publisher](../publish501.py) reconstructs the matrix and all four open lists, checking coverage and rank identities.

For replay on Linux use Python 3.10 or later, g++ with C++17 and gzip. From the repository root, with assertions enabled,

~~~sh
ulimit -s 32768
python3 unknown495.py 39 40 41 --jobs 3
python3 sweep501.py --native --jobs 4
python3 graph505.py
python3 finish501.py --jobs 4
python3 graph505.py --wide
python3 refine501.py
python3 tri506.py
python3 publish501.py
python3 frames502.py
python3 transport504.py
python3 -m unittest test_tri506 test_blocks505 test_guard503 test_path495 test_widen497 test_universal496 test_wild
~~~

The first two commands regenerate the earlier streams and replay the extra native and Python proofs. For a quick check with the archived candidates, begin at `graph505.py`. To rebuild the original starting populations see [495](495-unrouted.md). For new discovery use a separate checkout, add `--discover` to the sweep, both graph commands, finish and refine, then add `--write` to tri506 and publish501. Scheduling can change which proofs are found, so keep the resulting files together.

These are mathematical arguments and executable checks. The results inherit the prior proofs and census assumptions. There is no Lean verification of this round.
