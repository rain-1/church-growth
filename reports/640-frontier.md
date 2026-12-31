# 640. Four challengers to Cascade

> **Update.** The [next round](645-frontier.md) leaves two open comparisons. This page preserves the four-program snapshot.

**One of the five can never catch Cascade.** Rank 18675781 fails to normalize on every input from 240 onward. Its record freezes by input 239, though we have not computed that record. Of the four remaining challengers only 17237989 could still be total.

[Four remaining](../results/round640/open37.csv) · [Total race](../results/round640/total37.csv) · [Proof ledger](../results/round640/ledger.csv) · [Replay](640-replay.txt)

Supply the Church numeral $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal Church numeral up to renaming earns an index. We compare

$$R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big)$$

by strict inequality at every sufficiently large cutoff. Failures and other normal forms do not affect the maximum. The separate total race requires a full normal form on **every** input, starting at zero.

## Can swapping two arguments beat Cascade?

~~~text
37.17237920   0001011000011000000101100110110111010
Cascade       λm.m (λx.x (λb c.c (c b) x)) m

37.17237989   0001011000011000000101100110111011010
Challenger    λm.m (λx.x (λb c.c (c x) b)) m
~~~

On $c=C_t$ the old body repeats b exactly $t^2$ times on x. The new one repeats the **saved state x** exactly $t^2$ times on b. [Cascade](628b-depth.md) has a proved four-update return on sufficiently large even numerical states. With $G=F_{\omega^2+\omega+1}$ and $q=\lfloor N/4\rfloor$, its record eventually satisfies

$$G^{[q]}(N)<R_{\rm Cascade}(N)<G^{[q+1]}(N).$$

**The comparison remains open.** What we gained is a growing range of levels at which the challenger is guaranteed to finish an internal calculation. Set $M=C_n$, $D_x b c=c(c x)b$, $U=M D_M$ and $W_j=(D_U)^{[j]}M$. Then

$$\text{odd }n\ge3,\quad 1\le j\le(n+3)/2
\quad\Longrightarrow\quad W_j^{[d]} M\text{ normalizes for every finite }d.$$

The [descent proof](637-descent.md) follows the last copy in a repeated application. An exceptional answer before the last copy settles into a two-state orbit. Only an exception on the last copy can carry the effect of deeper levels back to the caller. The argument also gives a [sufficient test at any level](637-descent.md#a-sufficient-test-at-arbitrary-levels) based on the shape of the return from just two applications.

At input 101 we can now handle all 52 initial levels. The [third update](632-mixed.md#descent-from-the-actual-source) contains calculations at levels up to $2n^{n^2}-2$ **at the same input**. Covering each fixed level for sufficiently large odd n leaves this gap. At the proof boundary the set of possible answers includes a power of $V_1$. Showing whether this value can actually be returned would be more informative than increasing a simulation limit. The earlier [even theorem](632b-even.md) reaches level four. Neither argument establishes the size of any numerical return by the entire source.

## What happened to the five?

| Rank | Result | What remains |
|---:|---|---|
| 13772261 | [A third call returns a numeral](639b-return.md) inside the second square for even $n\ge10$. Already [partial](621-strip.md). | The next numeral changes the countdown. No whole-source ceiling. |
| 17237989 | [A growing number of levels](637-descent.md) for the argument swap. | Both races open. |
| 18672415 | [On odd inputs from 240](638-fixed.md#the-other-permutation-on-odd-inputs), numerical exactly off the multiples of three, with a bound below $F_{\omega\cdot2}$ on the odd tail. | The even scores could still win. |
| 18675781 | [No full normal form](638-fixed.md) for any $n\ge240$. | Eliminated. No weak-head conclusion required. |
| 18675853 | [No full normal form](639-gap.md) on odd inputs from 40. | Eliminated from the total race. Even branch open. |

Two techniques have uses beyond the sources that suggested them.

* **Follow a moving obstruction.** In 18675781 a mandatory calculation visits a diagonal $i+j=n$. On odd inputs the obstruction lies on one of three lines $j-2i=c$, with $c=-9,10,5$ according to n modulo three. Their intersection picks the right depth for each input. A fixed depth search would miss the moving witness. On even inputs a [checker](../fixed638.py) closes 229 equations, including three in which four steps return the same state six levels lower.
* **Keep two tower heights independent.** For 18675853 the [checker](../gap639.py) splits the smaller height and the gap between heights into small values and residue classes. It verifies 2,137 symbolic cases of a piecewise affine product law. In one column the height alone loses information. A weight estimate proves exactly when the available copies suffice, and the calculator accepts the count explicitly when needed. The odd branch reaches a nine-call cycle. The [even branch](639-gap.md#where-the-even-branch-goes) reaches a power applied to a growing list of operands.

## What crossed over to Lambweh?

The [closed-term proof](https://github.com/rain-1/lambweh/blob/master/reports/280-guards.md) tracks exposed copies of a particular letter in a composition word. Two copies force a return to the same family. Tracking the spare operands separately determines when the return must happen before the first lambda. This distinction matters because a full-normalization obstruction may be hidden under a binder.

On the [5,255-source archive](https://github.com/rain-1/lambweh/blob/master/results/paper270/holdouts.csv), [103 new decisions](https://github.com/rain-1/lambweh/blob/master/results/guards280.csv) leave [5,152 open](https://github.com/rain-1/lambweh/blob/master/results/remaining280.csv). There are 30 successes at 48 bits and 73 at 50 bits. Thirty of the latter are padded copies, so 73 successes are unpadded. Of the 103, 31 lack even a weak head normal form, while 72 expose a lambda and fail to normalize fully. There are no changes to the champions. The transfer uses the return argument and a new word calculation. None of the archived programs contains a literal Church numeral of index two or more.

## Standings and replay

| 37-bit question | [Before](636-frontier.md) | Now |
|---|---:|---:|
| Unrestricted comparisons open against Cascade | 5 | **4** |
| Without a proved computable ceiling | 5 | **4** |
| Possible total rivals to [P](596-pairs.md) | 18 | **17** |
| In both lists | 2 | **1** |
| Distinct sources in either list | 21 | **20** |

The 16 other total candidates already lost to Clock, which [loses to Cascade](631-frontier.md). The [37–90 bit interval](606-census.md#minimum-lengths) for beating every total computable function is unchanged.

The [driver](../frontier640.py) checks ranks and runs the two source recognizers on each incoming program and [bounded forward reductions](620-frontier.md#how-the-proofs-transfer). Both 37-bit decisions match the original source. In the ledger, cascade and total indicate incoming membership. The bound column records only new source decisions. Internal returns and odd-branch progress for programs already known partial cannot remove them from the unrestricted list. Neither recognizer matched any of the [3,583 previously selected 38–41-bit programs](../results/round636/remaining.csv), so that file remains current.

~~~sh
set -e
python3 -B -m unittest test_descent637 test_fixed638 test_gap639 test_square639b test_frontier640 test_mixed632 test_fixed633 test_more634 test_square635 test_gap635 test_frontier636 test_periods627 test_updates628 test_depth628 test_fixed629 test_more630 test_frontier631 test_strip621
python3 -B frontier636.py
python3 -B frontier640.py
~~~

[Saved output](640-replay.txt) includes 65 passing tests and byte-for-byte reproduction of both rounds. Use **python3 -B frontier640.py --write** to regenerate this round. The tests cover finite and symbolic products, source matching, selected β identities and bookkeeping. The unbounded inductions and reachability arguments are mathematical proofs written by hand. These results have no Lean certificates.
