# 636. Five challengers to Cascade

> **Update.** The [next round](640-frontier.md) leaves four open comparisons and 17 possible total rivals. This page preserves the five-program snapshot.

**Two of the seven programs eventually stop scoring.** Another two fail on infinitely many inputs and could still win. The hardest comparison remains the tiny permutation of Cascade, rank 17237989. We can now prove termination of entire families of calculations inside its third update.

[Five remaining](../results/round636/open37.csv) · [Total race](../results/round636/total37.csv) · [Proof ledger](../results/round636/ledger.csv) · [Three larger programs](../results/round636/transfer.csv) · [Saved replay](636-replay.txt)

Supply the Church numeral $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. The running maximum at cutoff N is

$$ R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big). $$

The comparison asks for strict inequality at **every sufficiently large cutoff**. A divergence leaves the record alone, just like a wrong-shaped normal form. In the separate total race a full normal form is required on every input starting at zero.

## Does the tiny permutation beat Cascade?

~~~text
37.17237920   0001011000011000000101100110110111010
Cascade       λm.m (λx.x (λb c.c (c b) x)) m

37.17237989   0001011000011000000101100110111011010
Challenger    λm.m (λx.x (λb c.c (c x) b)) m
~~~

Both programs take n updates from $C_n$. When $c=C_t$ arrives, the first repeats b exactly $t^2$ times on x. The second repeats **the saved state x** exactly $t^2$ times on b.

[Cascade](628b-depth.md) has a proved four-update return on even numerical states of sufficiently large index. For $G=F_{\omega^2+\omega+1}$ its record at cutoff N is strictly between $G^{[\lfloor N/4\rfloor]}(N)$ and $G^{[\lfloor N/4\rfloor+1]}(N)$ on a tail. This is the target to beat. Cascade itself is partial.

For 17237989 a preliminary three-update prediction failed two checks. A partially applied operator had been used in place of its constructor, and a large count had been shortened without justifying the effect on a countdown. **No numerical return or eventual comparison is established.**

Here is what survives the checks. With $M=C_n$, write $D_x b c=c(c x)b$, $A=D_M$, $U=M A$ and $W_j=(D_U)^{[j]}M$. Inside the third update there is a chain of subterms $W_j^{[2]}M$ with j reaching $2n^{n^2}-2$. Even a pair of applications can require evaluating a generated power with a huge exponent.

* [A table with 463 cells](632-mixed.md) proves $W_2^{[d]}M$ normalizes for every finite d, for every $n\ge2$. Each cell can have several possible answers. The proof keeps all of them and proves termination separately by an ordering of the actual heights.
* [Two levels per call](632b-even.md) reaches **$W_4^{[d]}M$ for every finite d on even inputs**. To add a level to a smaller closed alphabet, it suffices to check a single paired application to U. A waiting power of length at least n can absorb an unwanted tower of height $2n-1$, since each copy removes at least two levels until the result is back in the alphabet. A bare operator may lack that budget. Classifying where a bare result can come from gives the fourth level.
* At the next level the new bare case is an even tower of A built on $W_1$. This gives a concrete test for another extension. Even a theorem covering all these inner levels would still leave the surrounding applications and the size of any numerical returns to analyze.

## What happened to the seven?

| Rank | Result | Consequence |
|---:|---|---|
| 13772261 | [Even countdown jumps at height two](635-square.md). Its new height depends on a generated numeral. | Open against Cascade, [already partial](621-strip.md) |
| 17237989 | [Swapped arguments](632-mixed.md) and [the even extension](632b-even.md) | Open in both races |
| 18672415 | [No full normal form](633-fixed.md#the-other-source-18672415) on odd multiples of three from 12 onward | Leaves total race only |
| 18673733 | [No weak head normal form](633-fixed.md) from input 10 onward | Eventually constant record |
| 18675781 | [No full normal form](634-more.md#18675781-a-second-family-needs-only-six-finite-products) on every positive multiple of 60 | Leaves total race only |
| 18675853 | [Tower gap of two](635b-gap.md). A 59-rule table proves an internal split by parity. | Open in both races |
| 18890751 | [No full normal form](634-more.md) from input 40 onward | Eventually constant record |

At 18673733 erasure makes it unsafe to infer divergence from an arbitrary looping subterm. The [search](../fixed633.py) finds the first height where an orbit settles into the numerical class, four for even inputs and five for odd. That apparent success creates a trap. While waiting for its first lambda, the machine must solve the same problem with an increased power count. A finite head reduction would have a strictly shorter one inside it, indefinitely.

At 18890751 the [search](../more634.py) checks 373,118 product equations. One or two additional right operands suffice to turn a tall tower into a numeral. Three more copies then expose the same four-state loop regardless of that numeral's index. All binders are used, so an infinite subreduction suffices to refute full normalization here. We make no weak-head claim for this case.

## Standings and transfer

| 37-bit question | [Previous](631-frontier.md) | Now |
|---|---:|---:|
| Unrestricted comparisons open against Cascade | 7 | **5** |
| Without a proved computable ceiling | 7 | **5** |
| Possible total rivals to [P](596-pairs.md) | 22 | **18** |
| In both queues | 6 | **2** |
| Distinct sources in either queue | 23 | **21** |

The 16 other total candidates already lost to Clock. Prior eliminations against Clock carry over because [Cascade beats Clock](631-frontier.md). Neither race is settled. The five unrestricted challengers are exactly the five missing computable ceilings. The [37–90 bit interval](606-census.md#minimum-lengths) for beating every total computable function is unchanged.

The [driver](../frontier636.py) checks the source by rank, then tests both recognizers on the source and [bounded forward reductions](620-frontier.md#how-the-proofs-transfer). All four new decisions at 37 matched the original sources. In the ledger, cascade and total flags describe the **incoming** lists. The bound column is this round's result. The two partial rows remain on the unrestricted list, which retains the original ceiling field.

In the saved 38–41 pool the proof of 18890751 transfers to 39.64191718, 40.88682547 and 41.225914918 after three, one and one forward steps respectively. The selected pool falls from 3,586 to [3,583](../results/round636/remaining.csv), split 178, 345, 887 and 2,173. This is a replay on previously selected candidates.

## Reproduction

Run from the repository root with assertions enabled.

~~~sh
set -e
python3 -B -m unittest test_mixed632 test_fixed633 test_more634 test_square635 test_gap635 test_frontier636 test_periods627 test_updates628 test_depth628 test_fixed629 test_more630 test_frontier631 test_strip621
python3 -B frontier631.py
python3 -B frontier636.py
~~~

[Saved output](636-replay.txt) includes 48 passing tests and byte-for-byte reproduction of both rounds. Use **python3 -B frontier636.py --write** to regenerate this round. The checks cover finite products, symbolic equations, selected β identities, recognition and bookkeeping. The unbounded inductions and the proofs that the sources reach the relevant products are handwritten. These results have no Lean certificate.
