# 344. How fast does the 61-bit hydra grow?

**It beats the exact $\varepsilon_0$ diagonal, the 81-bit quadratic-clock program, and even the small Veblen diagonal.** All three comparisons hold at the same input from seven onward. There is also a stronger iterated lower bound below. The exact growth rate remains open.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{i+1}=H X_i$. The [all-height proof](340-paths.md) gives $D M=X_n M M M=_\beta C_{p(n)}$ for every positive n. At zero D returns the identity. Its five [65-bit relatives](341-nine.md) return $C_0$ there and satisfy all the growth lower bounds here. The score for a positive input is the output index p, equivalently the unshared BLC size $5p+6$.

## Results at a glance

Use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$ with the project's [finitary Veblen sequences](221-arity.md). Put $\theta_m=\varphi(1,0,\ldots,0)$ with m zeros. Then $\theta_1=\varepsilon_0$, $\theta_2=\Gamma_0$, and the small Veblen ordinal $\mathrm{SV}$ has $\mathrm{SV}[x]=\theta_{x+1}$.

For **every** $n\ge7$ and **every** $2\le x\le n^n$, each entry in the right column is strictly below $p(n)$.

| Landmark | Lower comparison |
|---|---|
| First epsilon number | $F_{\varepsilon_0}(x)$ |
| First fixed point of the epsilon enumeration | $F_{\zeta_0}(x)$ |
| First common fixed point of all finite Veblen rows | $F_{\varphi_\omega(0)}(x)$ |
| Feferman–Schütte ordinal | $F_{\Gamma_0}(x)$ |
| Small Veblen ordinal | $F_{\mathrm{SV}}(x)$ |
| x consecutive calls to that last function | $F_{\mathrm{SV}+1}(x)$ |

These use separate projections of one source. No comparison rests on the generally invalid inference that a larger ordinal always gives a larger value at a fixed small input.

There is more. With the continuation of the fundamental sequences specified below,

$$
\boxed{p(n)>F_{\mathrm{SV}\cdot\omega^j+1}(x)
\qquad(0\le j\le n^n,\quad 2\le x\le n^n).}
$$

In particular $p(n)>F_{\mathrm{SV}\cdot\omega^\omega}(n^n)$ by taking $j=x=n^n$ and dropping the extra successor. The results are **lower bounds**, with no matching upper bound. Reaching the benchmarks of the [198-bit](220-gamma.md) and [238-bit](221-arity.md) programs does not order D against their actual outputs.

## Preparing a wide tree

Use the [tree notation of 342](342-projection.md). In $T V$, T is the last child of V. The quantity $\nu(V)$ counts outer M applications saved in evaluating $V M M M$. We are allowed to prune whole subtrees, lower labels and perform valid β steps in any context for lower bounds on this quantity. A fan spends an active positive leaf and makes up to $n^{\nu(Y)}$ copies of its residual parent, where Y is the third ancestor without its last child. A zero in the same position makes n copies.

Write S for a **bare 1**. Define

$$
U_0=1[S],\qquad U_{i+1}=2[U_i,S],\qquad
B_j=U_3\text{ with j additional children S appended}.
$$

Given a nonincreasing list of nonnegative integers J and a code for $\alpha<\mathrm{SV}$ from [343](343-slots.md), let $P(J,\alpha)$ have root 1, children $B_j$ for $j\in J$ in list order, then the items of the code, then the spare S. Write $P(J)$ for $\alpha=0$. Empty argument lists are allowed. The code $P((0))$ is just $1[U_3,S]$.

Assume $2\le x\le\nu(V)$ and take $f=2x+4$, $w=x+3$. Append a block of exponent zero to J, apply the resulting program to V, and widen the last block while retaining all of J.

1. Prune the outer spare. Fan on the spare of $U_3$, making f spent copies. Continue with the last one and fan successively on the spares of $U_2,U_1,U_0$. The first fan uses V. Each deeper fan sees at least x earlier siblings left by the preceding one.
2. Now there are f copies of the bare 1 at the bottom. Retain w and one additional 1. Fan on that extra child to obtain f updated copies of the parent. Delete the obsolete spent copies left over from the way down.
3. Do the same at the next two levels, using a lowered surplus copy for the extra child. At the outer root just keep w children and the original prefix. Each return fan sees the same clock as its corresponding outward fan.

Seven fans produce a complete tree of width w and height four beside the prefix. The root is 1, the three intermediate levels have label 2, and the leaves have label 1. We can now prune to the exact code for $\theta_{x+1}$. Its outer list contains one item and a spare. That item has one slot and a spare. The slot has $x+1$ markers 2, the item $1[1]$ for the entry 1 and a spare. **Exactly $x+3$ places suffice.**

We can just as easily retain a single marker and x copies of the item for 1 to obtain $\varphi_x(0)=\varphi_\omega(0)[x]$. Two such items give $\zeta_0=\varphi_2(0)$. Keeping just one or two markers with a single item gives $\varepsilon_0$ or $\Gamma_0$ directly.

## What the extra spares mean

Let $\beta(J)$ be the sum of $\mathrm{SV}\cdot\omega^j$ for j in J, in that order. Use the following continuation above SV, retaining any preceding aligned prefix.

* For a positive suffix $\alpha<\mathrm{SV}$ use its ordinary predecessor or limit step.
* A last block with $j=0$ steps to $\theta_{x+1}$.
* A last block with $j>0$ steps to x consecutive blocks with exponent $j-1$.
* At $\mathrm{SV}\cdot\omega^\omega$ use $\mathrm{SV}\cdot\omega^x$.

These give increasing cofinal sequences at the specified limits by ordinal multiplication on the right. The last two rules specify the choices beyond the old benchmark.

**Claim.** For every such J, $\alpha$, V and $2\le x\le\nu(V)$,

$$
\nu(P(J,\alpha)\,V)\ge F_{\beta(J)+\alpha}(x).
$$

Induct on the displayed ordinal index. At a positive suffix the [code step](343-slots.md#reading-the-result) preserves all earlier blocks. In the successor case it iterates the entire predecessor code, so every iteration can ask for its own new value of x. With no suffix and no blocks, the extra zero lemma gives successor. For last block zero use the seven fans just proved. For a positive last exponent j, discard the outer spare and fan on **one** of the added spares of $B_j$. We now have f copies of $B_{j-1}$. Keep x intact, trim another to S and finish. This realizes the required branch exactly.

The distinction between retaining a live block and deciding all the arities at the start matters. The next block is widened only when reached. It can choose its arity using the enormous result returned by its right neighbor.

## Extracting the program from D

Here the base n is fixed and $n\ge7$. Let $0\le j\le n^n$. We show

$$
X_n M M M \succeq
\big((M^{[n]}P((j))) M\big)\,M M M.
$$

There are **four** arguments M on the right. The innermost one supplies the initial clock. The other three read out the answer.

1. Start at the path $0,0,0,n$. Expand at depths 3 through 8 in order, discarding the copied third ancestor on the first five expansions. The active labels are $n,n-1,\ldots,n-5$. After the sixth expansion the spine at depths 3 through 9 has labels $n-1,n-2,n-3,n-4,n-5,n-6,n-6$. A copied ancestor begins at depth 10.
2. Trim that copy to zero and fire it. Lower depth 3 to zero. At depth 8 keep $U_0$ with one extra S, using two of the n children at depth 9. Use the extra as zero, restoring $U_1$ with an extra at depth 7. Repeat to obtain $U_2$ with an extra at depth 6. The smallest required label 2 occurs as deep as depth 7, where $n-5\ge2$.
3. Fan at depth 7 for $j+3$ copies of $U_2$. Keep one intact and $j+2$ as S. This makes $B_j$ with one extra S at depth 5. Fan at depth 6 for $n+2$ copies. Both fans can use the universal lower bound $\nu(Y)\ge n^n$, since $n^{n^n}$ covers both requests.
4. Lower depth 4 to label 1. Keep one $B_j$, one spare S and n bare zeros. Thus the operator at depth 4 is $M^{[n]}P((j))$. The four nodes above it are all zeros, as required.

Put $Z=(M^{[n]}P((j))) M$. By the iteration identity Z is $P((j))^{[n^n]} M$. Since $\nu(M)=n^n$, we may request any $2\le x\le n^n$ on the first call. Use the preceding lower bound as the next request, for x calls. Any additional calls only increase the observation. Therefore

$$
\nu(Z)\ \ge\ F_{\mathrm{SV}\cdot\omega^j}^{[x]}(x)
=F_{\mathrm{SV}\cdot\omega^j+1}(x).
$$

The contextual comparison between the two **finished numerals** gives $p(n)\ge\mu(Z)=n^{n^{\nu(Z)}}>\nu(Z)$. This proves strictness. For each of the smaller landmarks take $j=0$ and use the indicated alternative pruning on the first call alone.

## Which actual programs does it beat?

* The [117-bit exact program](182-epsilon.md) has index $F_{\varepsilon_0}(n)$. D beats it from seven.
* The [81-bit Q](183-copy.md) has index below $F_{\varepsilon_0}(n^2-1)$ for $n\ge6$. Request $x=n^2-1\le n^n$. This proves the direct comparison from seven too. The 77-bit and original 79-bit programs are below the exact diagonal on this tail.
* For running maxima, D at n already beats the comparison values at all earlier inputs from seven through n by the same range of x. The finite prefix is eventually absorbed since the lower bounds are unbounded.

This is growth of the **returned numeral**. Neither the width of one intermediate tree nor the cost of checking a projection would alone imply any of these results.

## More than six programs

In the [marked grammar of 317](317-census.md) take $H_{3,2}$, at least one initial left application on the path from H, and at least four right applications. On input $n\ge7$ every input-only sibling is a numeral of index at least n. The initial left run iterates H at least n times. The first right argument supplies the seed and the next three give the saturated tree. Intermediate left steps add numerical children. This tree therefore embeds D's starting tree, allowing larger seed indices.

For clarity, compare the two raw traces as in [342](342-projection.md#what-we-observe). A matched positive label retains its own seed upon decrement. When both labels are zero, retain the smaller multiplicity and match any saved outside powers in order. At termination the larger base and the larger sequence of powers give at least the smaller index. Subsequent applications on either side to positive numerals of index at least n only increase it. Thus **each such source has index at least $p(n)$**.

The [classifier](../hydra_programs.py) now returns the growth tag **above_small_veblen** for this family. Through 100 bits the [new ledger](../results/hydra-veblen.csv) counts 6,082,374 sources. Of these 2,102,080 are strict and 3,980,294 return the identity at zero. These are counts of syntax, with no assertion of extensional distinctness. The 61-bit source and the five strict 65-bit examples are the shortest in their respective classes **within this recognized family**.

## Reproduction and open questions

~~~sh
python3 hydra_programs.py 0001010101011000000000010101010110111101111011101101010101010
python3 hydra_veblen.py
python3 hydra_veblen.py --csv | diff - results/hydra-veblen.csv
python3 -m unittest test_hydra_veblen test_hydra_programs test_gamma
~~~

[Raw projections](../hydra_projection.py) · [Ordinal compiler](../hydra_veblen.py) · [Tests](../test_hydra_veblen.py)

The launch trace uses six positive moves, three ordinary repetitions and two fans. Starting separately from a block with $j=x$, reaching the rightmost $\theta_{x+1}$ and taking its first step costs $2x+8$ fans, x positive moves and $7x$ ordinary repetitions, besides pruning. The tests replay through $x=32$ and reconcile the new growth ledger with the archived unresolved cases. These are finite checks of a handwritten lower-bound proof. The tests do not evaluate the full numerals, certify normal-order step counts or establish a minimum across all BLC programs.

The biggest missing comparison is an **upper bound**. The extractor used only six consecutive positive heads of D before pruning down to labels at most two. A quantitative version of the [directional path proof](340-paths.md) would have to price what we discarded. That would help distinguish the growth of the hydra from the growth of this particular projection.
