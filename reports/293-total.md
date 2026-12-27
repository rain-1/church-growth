# 293. The fastest total program through 34 bits

The new winner among programs that normalize on every Church input is

```text
0001011000011000000101101101111010
B m = m (λx.x (λa b.b a m)) m
```

The [33-bit reset](278-reset.md) D is still faster. It uses x in place of that last m inside the closure. Both score exactly at multiples of six. D fails to reach a weak head on odd inputs from three. B always finishes.

We charge the binary length of a closed program P. Supply $C_n=\lambda f x.f^{[n]}x$ at every $n\ge0$. Use full normal-order β-normalization without η. Only a literal $C_k$ counts, up to renaming. Define
$$R_P(N)=\max\big(\{-1\}\cup\{k:0\le n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).$$
A wrong-shaped answer and divergence both leave this score unchanged. Only the second rules out totality. A failed search does neither.

**Result.** Among all **7,199,335** programs through 34 bits, B eventually beats every other total program, and D eventually beats B. More precisely, for $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md), every other total Q in budget satisfies, eventually,

$$
R_Q(N)<L(N)<R_B(N)<F_{\omega\cdot2+1}(N)<R_D(N).
$$

The [proof about B](297-fixed.md) gives the stronger lower bound $L^{[\lfloor N/6\rfloor]}(N)$ already from six. [Note 283](283-minimum.md) bounds D from below by $F_{\omega^2+\omega}(N)$ there. The intervening row comparison follows by the successor and diagonal rules, since $F_{\omega\cdot j}(x)$ increases with positive finite j at $x\ge2$.

There is also a short list for the unrestricted question. **Every program except B, D and the five in the table below eventually scores below L.** All five have proven failures, but they might also have large successes. We have no proof of an unrestricted winner.

## The new census

[screen34.py](../screen34.py) reads the [strict census](../results/34/strict.csv.gz), selects length 34 and checks closed parsing, encoding and uniqueness against the independent BLC count. It uses **only positive** strict results as growth bounds. The other programs, including all proved failures of strict numericality, get a fresh comparison. The first two stages are [the same as at 33](283-minimum.md).

| Stage | Programs entering | Upper bounds obtained | Continue |
|---|---:|---:|---:|
| Strict, shape, arithmetic and data tests | 3,288,605 | 3,275,504 | 13,101 |
| 33-bit search for bounds and point failures | 13,101 | 12,938 | 163 |
| [Tail tables, powers and flow](292-rivals.md) | 163 | 74 | 89 |
| [Words with constant functions](294-words.md) | 89 | 21 | 68 |
| [Growing squares and unused arguments](295-layers.md) | 68 | 40 | 28 |
| [Subterm cycles and three other reductions](296-subterm.md) | 28 | 19 | 9 |
| [Neighbouring programs](299-neighbours.md) | 9 | 7 | 2 |

The two final sources are B and [the new partial rival](298-strip.md). The columns count first successful methods in this order. The 163 include 125 programs with an individual failure and 38 without one at that stage. The later stages compare both groups. The [wrapped word checker](../ceiling34.py) alone covers 22 of the 38, one of them also covered earlier. A point failure can settle the total comparison but gives no bound on a partial record.

## Why the old growth bounds needed another pass

The [33-bit theorem](283-minimum.md) allowed $F_{\omega\cdot r}$ for any fixed finite r. That does not suffice against B. It would leave room for an entire extra diagonal. We revisited the cost of the proof rules at **all five sizes 30–34**.

* Through 29, [H and P](280-exchange.md) suffice. Their records are eventually below $F_\omega^{[2]}(N+1)$, hence below L. The strict comparison through 34 gives $F_\omega^{[2]}(N)$ eventually by [notes 39](39-diagonals.md) and [167](167-landmarks.md).
* All first-pass rules other than strict either exclude high numerical answers or use the primitive recursive bounds of [note 276](276-budget.md). The probes, β and η variants and data folding are justified in [note 283](283-minimum.md). In particular only forward η contractions are used for transfer of successes of index at least two. The scoring convention itself has no η rule.
* In the second pass, constants, shape exclusions, [small bounds](284-small.md), [tail flow](286-reject.md) and [period three](289-period-three.md) need at most primitive recursive bounds. The [appender stack](287-append.md) and [composition letter](290-shift.md) use the ordinary word operations and loops carrying only data. By step 1 of [the budget argument](285-word-budget.md), starting with $F_{\omega+1}$ these cost only finitely many successor steps. For the finite set of rule applications there is therefore some fixed c with an eventual $F_{\omega+c}$ bound, strictly below L.
* We replayed **all 949** uses of the general word rules, including variants. With map loops forbidden, 887 succeeded and three more used [the new words](294-words.md). Of the 59 remaining, 55 iterate maps using a count known independently of any map. The [clock theorem](300-clocks.md) puts these below $F_{\omega+c}$ too. The same note treats three reversals and one fixed feedback level. This is the material difference from simply rerunning the earlier tests.
* For the earlier individual exclusions, [note 284](284-small.md) supplies the primitive recursive bounds through 32 and [note 292](292-rivals.md) handles 77 at 33 by eventual exclusions, bounded or identity tails. For two of the six left, [the new graph proof](296-subterm.md) rules out any hit from two onward. For all the new bounds in the table the linked arguments give eventual exclusion, primitive recursion or a fixed $F_{\omega+c}$.

Each conditional bound on successful indices also bounds the running record eventually, since the majorant is increasing and unbounded and finitely many earlier hits add at most a constant. There are finitely many source programs, so all these individual eventual bounds hold together beyond some common input. The audit gives no estimate of the earliest such input.

## Five comparisons remain

| Bits | BLC | A failing input | What is known |
|---:|---|---:|---|
| 33 | `000101100001101000000101101110110` | 4 | [Every even input from four](298-strip.md) |
| 33 | `000101100001100000010110111011010` | 4 | [Coupled calculation](141-loop.md) |
| 33 | `010001101000000101110011011000110` | 6 | [Multiples of three from six](286-reject.md) |
| 33 | `010001101000000101011101011000110` | 7 | [One modulo six from seven](286-reject.md) |
| 34 | `0001011000011000000101101111011010` | 6 | [Every even input from six](298-strip.md) |

The first and last share the constructor $T a b=b\,M\,a$. The new proof replaces a calculation specialized to the number 256 with an induction on a strip whose width grows with the input. On odd inputs the even number of iterations used in the strip is lost. [A common obstruction on odd inputs](301-return.md) gives a sufficient criterion for ruling out the same input for **both** sources. It remains to prove when that criterion fires or to bound the other successful calls.

## Replay

From the repository root with the archived comparison files through 33 present, run

```sh
python3 screen34.py --jobs 5
python3 partial34.py --jobs 3
python3 -m unittest test_partial34 test_partial33 test_partial29 test_finish41b test_round10.Mathematics
```

To start from the saved 13,101 rows omit the first command. To rebuild the earlier comparison see [note 283](283-minimum.md). The complete new sweep and comparison were repeated with matching file hashes.

* [counts](../results/partial34/counts.csv) and [screen](../results/partial34/screen.csv) record the first pass and the 33-bit rules. Here `open` means pass on to a later stage.
* [rivals](../results/partial34/rivals.csv) keeps those original fields, the older secondary `bound`, the new `proof`, the final `record` relative to the 34-bit total winner, and any individual `exclusion` used. An empty exclusion makes no totality claim. [prior](../results/partial34/prior.csv) revisits all six earlier open rows.
* [words](../results/partial34/words.csv) makes the stronger cost audit reproducible. [paths](../results/partial34/paths.csv) stores all 18 successful graph paths with their zero-based cycle entries. The tests replay each edge and reject broken paths.

The conclusions combine exhaustive finite searches, earlier archived results and handwritten mathematical proofs. They have no Lean verification. This comparison does not classify the full domain of each program.
