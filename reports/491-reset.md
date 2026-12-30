# 491. Reset every argument and the degree still grows

I searched the **412** sources carrying an `arrow` or `right` proof in the [41](../results/41/proofs.csv.gz), [42](../results/42/proofs.csv.gz), [43](../results/43/proofs.csv.gz) and [44](../results/44/proofs.csv.gz) archives. Exactly **two** outrun every fixed polynomial row below $\omega^\omega$. The second is an old numericality success whose growth was easy to miss.

~~~text
R m = m (λh f y.y h f y) m m m    41 bits, rank 212276627
00010101011000000001010110111011010101010

A m = m (λh f y.y h f m) m m m    44 bits, rank 1381181561
00010101011000000001010110111011011110101010
~~~

Compare the last variable inside the parentheses. R builds a function of y and uses it **at y**. A uses y to decide how powerful a function to build, but then tests it **back at the original input m**. This happens at every level, including inside the iterations. Intuitively, one might expect continually resetting the argument to destroy the hierarchy. It preserves even the degree selected at each input.

Use full normal-order β reduction without η. Write $C_n=\lambda f x.f^{[n]}x$, with brackets counting iterations. Both programs return literal numerals on every input starting at zero. Let a and r be their numerical indices. In the [convention of note 167](167-landmarks.md), for $n\ge6$,

$$
\boxed{F_{\omega^{n-1}}(n)<a(n)<r(n)<F_{\omega^{n-1}}^{[2]}(n).}
$$

In particular both fall between $F_{\omega^\omega}(n-1)$ and $F_{\omega^\omega}(n)$. This is an ordering **within the selected archive labels**. Other numericality proofs, unresolved sources and partial programs are outside the ranking.

## The exact recursion

Fix the original input n. At zero, $C_0$ discards its first operand and the answer of each source is $C_0$. At one both give $C_1$ by β. For $n\ge2$ start with $g_n(x)=x^n$ on $x\ge n$. Define two sequences of transformations on numerical functions,

$$
\begin{aligned}
(A_0g)(x)&=g^{[n^x]}(n), & (B_0g)(x)&=g^{[n^x]}(x),\\
(A_{j+1}g)(x)&=(A_j^{[x]}g)(n), &
(B_{j+1}g)(x)&=(B_j^{[x]}g)(x).
\end{aligned}
$$

The answers are $a(n)=(A_{n-1}g_n)(n)$ and $r(n)=(B_{n-1}g_n)(n)$. At the first stage $C_x C_n$ supplies the count $n^x$. Thereafter $C_x$ repeats the previous transformation x times on the supplied numerical function. The last operand controls the input to that resulting function. Finally $C_n C_x=C_{x^n}$. This proves the formulas by induction on the stages and the two counts, exhibiting finite β conversions to the claimed numerals. For n at least two the functions carry arguments at least n to arguments at least n. All iterations are finite even though the count in one call can depend on previous results.

## The difference at a tiny input

At two both start with $g_2(x)=x^2$. The outermost operation makes four calls starting at two. In A the step is
$$
(A_0g_2)(y)=2^{2^{2^y}},
$$
while in R it is
$$
(B_0g_2)(y)=y^{2^{2^y}}.
$$
Both reach 65,536 on the first step. Already on the second step the changing base gives R a strict advantage. The original source of A always resets to two, yet every step increases the **number of times** that two will be squared.

## A lower bound that survives resetting

Hereafter $n\ge6$. Use strictly increasing functions on $x\ge n$ that dominate successor. Recall
$$
(D_0 h)(y)=h^{[y]}(y),\qquad (D_{j+1}h)(y)=(D_j^{[y]}h)(y).
$$
Thus $D_j s=F_{\omega^j}$ for $s(y)=y+1$.

First observe that every $A_j$ preserves this class and
$$
(A_jg)(x)\ge g^{[3x]}(x).
$$
At zero the $n^x$ calls from n can spend x reaching x, with at least $3x$ left. For the induction, each transformation by $A_j$ increases its argument function pointwise and supplies at least $3n$ calls of it everywhere on the tail. Thus $A_{j+1}g$ is strictly increasing, and evaluating its x updates at n gives at least $(3n)^x$ calls of g from n. Again this exceeds the budget required.

**The key is to reserve one extra iteration wherever a reset could matter.** Put $q(y)=2y-n$. It fixes n, and $q(y)\ge y+1$ everywhere else. Suppose for all $y\ge n$ that
$$
g(q(y))>q(h(y)).
$$
Then, uniformly through all j,
$$
(A_j g)(q(y))>q((D_j h)(y)).
$$

At zero, spend $q(y)$ calls from n to reach at least $q(y)$. At least y further calls remain to simulate the y steps of h with strict inequality. For the induction, put $u=A_j^{[y]}g$, $v=D_j^{[y]}h$. The induction hypothesis iterated y times gives $u(q(y))>q(v(y))$. At $y=n$ the argument of u is already n, and that finishes this case.

For $y>n$ the cost of the reset can be paid **after** constructing u. Indeed
$$
u(n)\ge n+(3n)^y>q(y).
$$
One extra transformation therefore gives $(A_j u)(n)\ge u(u(n))>u(q(y))$. The argument $q(y)$ bought at least that one extra transformation, and any remaining ones only help. This proves the induction. Starting from $g_n(q(y))>q(s(y))$ and reading at $y=n$ gives the desired lower bound with no loss of a level or a shift in the final argument.

## The upper bound and the race

$A_jg\le B_jg$ everywhere, strictly away from n, by induction on j. Indeed one can switch successively to the larger transformations and finally use x in place of n. The transformations preserve pointwise inequalities. At $x=n$, $A_0g$ and $B_0g$ tie. But $(A_0(A_0g))(n)<(B_0(B_0g))(n)$, since after the first inner call their common argument exceeds n. The outer iterations keep this strict inequality. Thus $A_1g<B_1g$ even at n. The same strict inequality persists for all later levels, since $B_j$ preserves strict pointwise order and each level uses at least one transformation. The remaining upper estimate is [the two-call bound for R](167-landmarks.md).

The same lower proof works for a family. Replace the reset by any numerical readout $\rho_n(y)$ satisfying $n\le\rho_n(y)\le y$ for all $y\ge n$. Use that argument in both clauses for $A_j$. Even without monotonicity of the readout, the resulting values lie between the two extremal simulations. Induct on the level, bounding any intermediate function between increasing lower and upper functions. For iteration, if $l\le u\le v$ with l and v increasing, then $l^{[i]}(n)\le u^{[i]}(\rho_n(y))\le v^{[i]}(y)$. Iterating the corresponding transformer inequalities gives the same conclusion one level up. This bounds all such numerical implementations on their tail. The small inputs require their own checks.

The output of A increases with the original input n on the stated tail. For fixed $n'\ge n$, compare both recurrences at $x'\ge x$ in their respective domains. The seed power, reset value, iteration counts and transformed functions all preserve the inequality by induction. At the final step the larger input also supplies more transformations, so the inequality is strict. Hence the displayed separation also orders the running maxima eventually.

## Removing apparent higher orders automatically

An iteration in the [arrow prover](114-arrows.md) may carry data N, numerical routines $P=N\to N$ or transformers $T=P\to P$. The [first-order budget](169-words.md) bounds numerical results by a fixed $F_{\omega^j}$ if there is an implementation using data and first-order routines as loop state. A fixed recipe can construct and call higher-order expressions along the way. The interesting question is what state must be **replaced on each iteration**.

The [new checker](../reset491.py) recognizes expressions formed by iterating a step S on a base transformer h, applying the result to a numerical routine f, then reading at a numeral. It permits input-tree clocks, products of those clocks and a further counted power of the resulting numerical routine. Each tree is made by application from m alone and therefore denotes a numeral for $n\ge2$. The allowed bases are a numeral, identity and $C_0$, the last sending any routine to identity.

* **Precomposition.** If $S h f=h(V f)$ for a fixed recipe V taking routines to routines, $(S^{[k]}h)f=h(V^{[k]} f)$. The loop can update just the routine f. For example $V f y=f\,y\,y$ sends the numerical index y to $y^{f(y)}$.
* **Constant.** If $S h f$ computes a routine without needing f, the first update gives a constant transformer. Thereafter carry just its one result p. To perform the next update, supply $\lambda f.p$ for h in the fixed computation. For example $S h f y=y\,h\,y\,y$ looks close to R. But once $h=\lambda f.p$, the y iterations in this body return p immediately and the whole routine is unchanged.
* **Stable seed.** For the original H of R, take f to be identity or the constant routine returning the input numeral. A numeral transformer fixes either such f. If h fixes f, then $H h f y=(h^{[y]}f)(y)=f(y)$ on every numerical y. The whole hierarchy is invisible at these seeds.
* **Erasure.** If a step ignores even h, its positive power immediately yields the fixed body. In the one archived case, simplifying leaves an instance of the above rules followed by a numerical application.

To check the first two rules we infer N, P and T only for the fixed body. A numeral can be used at all three sorts. An abstraction raises the sort by one when its body has the sort of its argument. Application lowers the operator's sort by one with an operand of the corresponding sort. Numerical repetition of P or T is allowed, since implementing the resulting action loops over data or routines respectively. A positive numeral repeating a constant can discard even an unknown operand. Forbidden dependencies have no sort, so an ignored variable can only survive in an unneeded argument. This constructs the required recipes by induction on fixed syntax. In particular a power of a transformer is implemented on its supplied routine by a loop updating that routine. The checker never infers a uniform first-order budget merely from extensional membership in T.

The fallbacks use the original arrow proof with `max_order=1` or a [word bound](285-word-budget.md). At order one, loop invariants are numbers, identity, zero, constant numerals, [right-base blocks](116-right.md) or first-order routines. The right-base application evaluator uses the two-height induction, implemented by successively constructing first-order routines for smaller pairs as in [note 285](285-word-budget.md). A counted power on these states is a first-order recipe. Static closures, multiplication of power counts, peeling at most two steps and pairing steps on one parity branch require no other loop state. Unclassified subexpressions can only be used where no answer depends on them. This is the same budget argument applied to the successful derivation, with the old judgments taken as hypotheses.

| Bits | First-order arrows | Words | Precompose | Constant | Stable seed | Erasure | Above every fixed row | All |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 41 | 14 | 1 | 0 | 0 | 0 | 0 | R | 16 |
| 42 | 12 | 13 | 4 | 3 | 0 | 0 | — | 32 |
| 43 | 63 | 35 | 11 | 4 | 1 | 0 | — | 114 |
| 44 | 137 | 60 | 35 | 15 | 1 | 1 | A | 250 |

The counts give the first applicable proof in the checker's order. No disjointness of the mathematical rules is assumed. By [note 167](167-landmarks.md), even $F_{\omega^{n-1}}(n-1)$ eventually outruns each fixed $F_{\omega^j}(n)$. This proves that the other 410 records all lose to A and R.

## Replay and limitations

~~~sh
python3 reset491.py
python3 -m unittest test_reset491
~~~

The audit checks each source against its BLC rank, including those identified by a smaller reduct, and fails on any unclassified source in the two selected proof categories. The [tests](../test_reset491.py) check both special ranks, the boundary inputs for A, the base iteration count and reset operand with a rigid function, and positive and negative controls for the new rules. The two large-output proofs stand independently of the archive labels. The coverage claim uses the archived proof selection and mathematical rules above, without Lean verification. No inference about the maximum across all programs of these sizes follows from that selection alone.
