# 302. The unrestricted winner through 34 bits, and the next 37 million programs

> **Update.** [Note 597](597-frontier.md) extends the unrestricted championship through 35 bits. [Note 606](606-census.md) identifies the first four through 36, updates the polynomial table and gives the new queues at 37. The counts below describe the earlier pass.

The [five surviving rivals](293-total.md) have **four numerical answers between them**. Two of those answers are zero. This settles the first two places through 34 bits, including arbitrary partial programs. At 36 bits a delayed reset takes the lead over the old winner at two cutoffs in every six. At 37 bits we can beat it at every sufficiently large cutoff. The maximum beyond 34 is open.

## What we compare

Count only the bits of a closed BLC program P. Supply $C_n=\lambda f x.f^{[n]}x$ at every input $n\ge0$. Use full normal-order β-normalization without η. Write
$$
R_P(N)=\max\big(\{-1\}\cup\{k:0\le n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).
$$
A literal numeral of index k has unshared BLC size $5k+6$. Divergence and other normal forms both leave the running numerical maximum unchanged. They differ for the **total** race, which requires a normal form at every input. **Strict** means a numeral at every input. **Unrestricted** admits both kinds of failure, including infinitely many. A win means strict inequality for every sufficiently large cutoff.

Among all **7,199,335** programs through 34 bits the order begins

```text
1   33   000101100001100000010110110111010     D m = m (λx.x (λa b.b a x)) m
2   34   0001011000011000000101101101111010    B m = m (λx.x (λa b.b a m)) m
```

Both hit precisely at multiples of six. D diverges at weak head on every odd input from three. B normalizes everywhere. Write $L=F_{\omega\cdot2}$, $T=F_{\omega^2+\omega}$, $G=F_{\omega^2+\omega+1}$ in [our convention](167-landmarks.md). For any other P in budget, eventually

$$
R_P(N)< L(N) < R_B(N) < F_{\omega\cdot2+1}(N) < T(N) < R_D(N) < G(N).
$$

[Note 293](293-total.md) gives the upper bound on every other P except the five below. Their records are bounded by four, finishing the proof. [Note 297](297-fixed.md) gives the estimates on B. [Note 306](306-reset.md) bounds D from both sides. The intervening row comparison follows by diagonalizing the increasing finite ladders. Since there are finitely many rivals, these eventual conclusions hold together. We have no estimate for the earliest common cutoff.

## The five old mysteries

The [five-row ledger](../results/partial37/prior.csv) gives full BLC, ordinary notation, rank, hit set and final record. The reference column links to the individual proofs.

| Size and rank | Program | Numerical answers | Inputs diverging at weak head |
|---|---|---|---|
| 33 · 1192553 | [Square of appenders](303-odd.md) | None | All from 3 |
| 33 · 1481335 | [Coupled reset](305-coupled.md) | Zero at 0 | All from 4 |
| 33 · 1611425 | [Thread](304-period.md) | One at 1 | 6 and all from 8 except $1\bmod6$ |
| 33 · 1611436 | [Double](304-period.md) | Four at 4 | From 7 in residues 1 and 2 modulo 6 |
| 34 · 2755797 | [Fixed swap](303-odd.md) | Zero at 0 | All from 6 |

For these five every remaining input normalizes to another shape. The old [conjectured shortcut](301-return.md) in the first and last cases fails. Powers of $q=n^n$ **miss** the return times. The spacing of these times places the calculation at a predictable height. Two successive calls at distances $2q+1$ and $2q+3$ force the return higher up. In the coupled reset a different device works. On odd inputs give one letter weight $n^2+1$. Every ordinary step decreases both active weights by one after exchanging them. Each local phase must finish, yet each long phase leaves more work on the waiting stack. These are complementary uses of termination inside a divergence proof.

## How many bits does divergence buy?

Here are bounds on the **minimum program length** whose record eventually beats each indicated target at equal cutoff. Intervals include both endpoints. The four bits in the first row come from allowing normal forms of other shapes. The second and third rows isolate a gain from actual divergence.

| Target | Strict | Total | Unrestricted | Saving from admitting divergence over total |
|---|---:|---:|---:|---:|
| $F_\omega$ | 33 | 29 | 29 | 0 |
| $L$ | 39–41 | 34 | 33 | **1** |
| $T$ | 39–41 | 35–41 | 33 | **2–8** |

The first row is [note 275](275-partial.md). For the others, [the strict ceiling through 38](84-ceiling38.md) is below L by [note 167](167-landmarks.md). The [41-bit strict witness](172-minimum.md) beats both targets. The two leaders and the ceiling on everyone else through 34 supply all the other endpoints. Thus the savings against the stricter requirement of a numeral on every input are six to eight bits on both higher targets. Only the comparison with **total** isolates divergence.

For G, the upper bound on D now implies **35–37** unrestricted bits. Two different 37-bit clocks clear G. [The seven-way order](306-reset.md) distinguishes those clocks and also gives two perpetual exchanges of the lead lower down. The comparison algorithm accepts arbitrarily large pure application trees as counts and seeds. Run `python3 reset37.py` to see all seven BLC sources and their signs by cutoff residue. No unrestricted maximum at 35, 36 or 37 bits follows from these examples.

## The new search

The search covered all **37,540,573** sources of exactly 35, 36 or 37 bits. There are **44,739,908** closed sources through 37. The following entries are counts still awaiting a bound below L after successive passes. A weaker bound can be retained for use against D.

| Size | Closed programs | After first screen | After earlier bounds | After contraction and family tests | After extra tail tests | After new vectors and contexts |
|---|---:|---:|---:|---:|---:|---:|
| 35 | 5,977,863 | 17,197 | 208 | 150 | 128 | 112 |
| 36 | 11,148,652 | 37,045 | 648 | 516 | 483 | 436 |
| 37 | 20,414,058 | 68,761 | 1,542 | 1,053 | 943 | 857 |

[screen37.py](../screen37.py) reads every archived strict string, checks the actual bits against an independent [rank enumerator](../ranges.py) and checks the total against the BLC counting recurrence. Only strict **successes** supply bounds. For every other program we simplify by forward β reduction and reuse the shape, arithmetic and data arguments of [notes 283](283-minimum.md) and [293](293-total.md). An unused input gives a constant record. An unused first numeral binder allows at most zero. Three leading lambdas left after supplying the input cannot be a numeral.

[partial37.py](../partial37.py) tries simplified, η-contracted, raw and one-pass forms, keeping only the first occurrence of each. The shorter-source rule conservatively sets aside all seven exceptions of note 293. Each other program through 34 has the required bound. As in note 283, a literal success of index at least two survives forward βη simplification for transfer, since that numeral is already βη normal. This does not change scoring. Use [the word bound](285-word-budget.md) with map loops disabled, [independent clocks](300-clocks.md), [wrapped words](294-words.md), [layers](295-layers.md), [the three captured arguments](290-shift.md), [fixed neighbours](299-neighbours.md), [tail flow](286-reject.md) and the other 33-bit tests. A remaining general word proof with map loops enabled gives only $F_{\omega\cdot r}$ for some fixed finite r. That is below T eventually, with no deduction about L.

[frontier37.py](../frontier37.py) performs shrinking β steps from the inside out. Under the input binder also replace $Q I$ by I and $Q(\lambda z.u)$ by $\lambda z.u$ if z is unused and Q is an application tree of the input. Indeed Q denotes a positive numeral for $n\ge2$ and both functions are fixed by every positive composition power. The rule tracks the de Bruijn depth of the input under each binder. Each change decreases the bit length. This often exposes an archived source. The other tests use the three new family proofs above, the [earlier application tables](292-rivals.md) and [checked subterm cycles](296-subterm.md). The first-success counts include 251 contractions, 405 earlier table proofs, 18 cycles and **five more** applications of the new tower and coupled proofs. The latter five all occur at 37 bits.

[close37.py](../close37.py) retries the family tests on additional variants, combines independent exclusions on all residues at a common threshold, then widens the flow search. A single uncovered residue defeats the combined proof. The final two procedures run independently on exactly 1,554 survivors. [Note 307](307-probes.md) gives their soundness arguments and a coverage comparison. Their union settles another 149.

## Which questions remain?

A program with a **wide** bound eventually loses to D. It might still beat B. Six further new programs are recognized members of [the reset comparison](306-reset.md). The residual column counts programs still unranked against Clock, the fastest **proved example here**. An exclusion is one proof of failed totality. It never removes a row from the unrestricted race.

| Bits | Below L | Wide | Known resets | Residual | Residual with no failure proved |
|---|---:|---:|---:|---:|---:|
| 35 | 5,977,751 | 5 | 0 | 107 | 28 |
| 36 | 11,148,216 | 34 | 1 | 401 | 130 |
| 37 | 20,413,201 | 53 | 5 | 799 | 329 |
| All three | 37,539,168 | 92 | 6 | **1,307** | **487** |

The [open list](../results/partial37/open.csv) contains **1,307** rows. The [total shortlist](../results/partial37/total.csv) of 579 includes the wide cases without a witness as well, since those still matter against B. Neither list counts confirmed record breakers. A candidate may have no numerical hits at all.

[witness37.py](../witness37.py) separately searches for failures of totality in the late survivors. It rechecks small inputs with the [normal-form flow test](286-reject.md), extends the graph budget through selected inputs up to 16, and tries longer stack cycles and [Lambweh head-flow proofs](154-origin.md). A larger graph at input seven rules out 35-bit rank 5036461, $P=\lambda m.m\,(\lambda a.a\,(\lambda b c d.a\,(d\,d)))\,m$. It reaches a weak head, then [readback](../reject33.py) demands a cycle while normalizing the result. It remains in the unrestricted race.

[Point witnesses](../results/partial37/witness.csv) carry the proof method, parameters and input after the `@`. Discovery has a CPU budget. The census replays each saved point witness at that input without the discovery timer. The same witness may have several proofs. The larger search found 39 additional witnesses. Of these, 38 exclude possible total rivals in the residual column. The remaining one also has an independent low growth bound.

## The next question is smaller than the leaderboard

A way to strengthen the two-bit saving at T is to rule out the [28 remaining potential total rivals at 35 bits](../results/partial37/next35.csv). Any one divergence, or a conditional upper bound below T on all numerical successes, suffices per program. If all 28 can be ruled out, the saving at T will be at least three. Establishing an unrestricted winner at that size would require a comparison on all 107 residual rows, including 79 with individual failures already known.

## Reproduction and scope

From a checkout with the published earlier results, run

```sh
python3 screen37.py --jobs 5
python3 partial37.py --jobs 5
python3 frontier37.py --jobs 5
python3 close37.py --jobs 5
python3 witness37.py --jobs 5
python3 census37.py --pack --jobs 5
python3 -m unittest test_partial37 test_reset37 test_period37 test_odd37 test_coupled37 test_coupledodd37
```

The last command alone checks the archived comparison. To repeat both new searches with the saved point witnesses, run the last two commands. The first four commands also accept individual sizes. [The archive](../results/partial37) stores first-screen counts and survivors, secondary bounds, `rivals` and `extra` by size. To save space, `screen` and `bounds` use gzip. Each stage prefers freshly produced CSV over the compressed snapshot. The [last-stage ledger](../results/partial37/frontier.csv) includes both independent certificates and the eventual signs against D and Clock, ordered by cutoff modulo six. See also the [summary](../results/partial37/summary.csv). A question mark means no comparison.

On the designated computation host the 35- and 36-bit first screens were run twice, with matching survivors. Sharing repeated subexpressions in [indices.py](../indices.py) avoids unfolding exponential trees when checking lower bounds and variable occurrence. One 36-bit row, rank 7195769, moved from a later table proof to a direct archive proof with no effect on the residual set. CPU limits on difficult checks can change the first proof found or leave a row open. No time limit or numerical experiment proves a loss. These results combine archived censuses, new executable searches and handwritten proofs. They have no Lean verification.
