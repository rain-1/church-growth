# 309. An ordinal ceiling on the self-copying operator

> **Later result.** [The word evaluator](311-words.md) and [the matching lower bound](312-double.md) place the 47-bit program below the hyper-Ackermann diagonal. The original argument below is preserved.

The 47-bit program from [note 186](186-polymorphic.md) generates operators that can take themselves as arguments. We can bound the result by allowing **two more levels of ordinal exponentiation per generated operator**. One level pays for the length of a word of operators. The other pays for the type at which we test it.

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{i+1} a y=y X_i X_i a y$ and $p_i(n)=\operatorname{index}(X_i M M)$. In the [hierarchy of note 175](175-towers.md), let $T(\xi)=\omega^\xi$, $T_j$ its j-fold composition, $\tau_j=T_j(1)$ and $E(n)=F_{\tau_n}(n)$. For **every** $n\ge16$ and $i\ge2$,

$$
\boxed{F_{\omega^{i-1}+n-1}(n^n)<p_i(n)<F_{\tau_{2i+1}}(n).}
$$

The [lower bound](308-feedback.md) has a different proof. The upper bound here is uniform even when i is much bigger than n. At $i=n$ it implies $p_n(n)<E(2n+1)$. In particular the [81-bit copy program with quadratic clock](183-copy.md) eventually wins against P, since its lower bound has height $n^2-2$. We still have a wide gap. This theorem leaves both $p_n(n)$ versus $E(n)$ and $p_n(n)$ versus $F_{\omega^\omega}(n)$ undecided.

## Why measure words?

Consider a calculation of $X_i f y$. Before acting on f we need $y X_{i-1} X_{i-1}$. In [the qualitative proof](186-polymorphic.md) this could be an arbitrary application tree on earlier operators. That is a poor description for bounding growth. If an application of an operator of degree $\alpha$ to an operand of degree $\beta$ costs the new degree $\beta+\omega^\alpha$, unrestricted binary trees on degree zero already generate all Cantor normal forms below $\varepsilon_0$.

Use these smaller classes instead. All descriptions of terms are up to β-equivalence. A bound on size means the **existence** of a description within that bound.

* $B_0$ consists of literal numerals $C_m$ with $m\ge n$, of size m.
* At $h>0$, $B_h$ consists of words ending in $X_h$, with any finite number of letters prepended. A letter is $X_j$ for $1\le j\le h$ or $C_m$ with $m\ge n$. Prepending A to W gives **$A(W)$**. Size is the maximum of the number of letters including the endpoint and all written numeral indices, with n included.

Prepending a single permitted atom has cheap cost. We never assume that applying two words gives a word of affordable size. The key assertion will be that $y X_h X_h$ has a word description at h. We prove that assertion together with a bound on the size.

## Numerical bookkeeping

Use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and the limit rule $F_\lambda(x)=F_{\lambda[x]}(x)$. Splitting off one final power, use

$$
(\rho+\omega^{\eta+1})[x]=\rho+\omega^\eta x,\qquad
(\rho+\omega^\lambda)[x]=\rho+\omega^{\lambda[x]}
$$

for limit $\lambda$. Write $c(\alpha)$ for the largest finite coefficient anywhere in Cantor normal form, recursing into exponents, with $c(0)=0$. We use increase in the natural input from [note 175](175-towers.md) and this comparison from [note 183](183-copy.md),

$$
\alpha<\beta,\quad c(\alpha)<x\quad\Longrightarrow\quad F_\alpha(x)\le F_\beta(x).
$$

Indeed if a limit exceeds $\alpha$, its branch at x still exceeds $\alpha$ by the coefficient test on its last power. Descend at this same x until reaching $\alpha$. We do **not** use unrestricted monotonicity in the ordinal.

During one stage let $\Lambda$ be a fixed nonzero pure power with $c(\Lambda)\le2$, specified below. For a cost label $\theta$ put

$$
K_\theta(x)=F_{\Lambda+\omega\cdot\theta+5}(8x),\qquad x\ge n\ge16.
$$

Here $\omega$ multiplies **on the left**. We use three elementary facts.

1. For labels with coefficients at most $x+1$, K respects increasing the label or the input. The index of $K_\theta$ has coefficients at most $c(\theta)+8$. To see this, multiplying by $\omega$ on the left replaces each exponent e by $1+e$, increasing its coefficients by at most one. Prepending $\Lambda$ and appending five cost at most another seven. Apply the coefficient test at $8x$.
2. **Payment rule.** From a current budget $u\ge x$ one may make a move to $K_\eta(u)$ with $\eta<\theta$ and $c(\eta)\le u+1$, or to $F_\Lambda(u)$. A phase of at most u such moves, counting from the start of the phase, fits within $F_{\Lambda+\omega\cdot\theta+2}(u)$ for $\theta>0$. Indeed put $G=F_{\Lambda+\omega\cdot\theta}$. We have $G(u)\ge8u$ by comparison with $F_2$. The index of $K_\eta$ is strictly below that of G and its coefficients are below $G(u)$, so $G(G(u))$ covers the move. One successor over G permits u calls, two permit at least $2u$. Up to eight successive phases, with a **fresh** length bound at the start of each, therefore fit strictly within $K_\theta(x)$. The extra successors leave ample room. This permits words whose length is known only after an earlier calculation.
3. If $\Lambda+\omega\cdot\theta+7<\Xi$ and this smaller index has coefficients below x, then $K_\theta(x)<F_\Xi(x)$. The first two calls of $F_{\Lambda+\omega\cdot\theta+5}$ at x already cover a call at $8x$. The two spare successors give strictness before applying the coefficient test.

## The projection stages

Prove the following assertion in order $(a,b)=(0,0),(1,0),(1,1),(2,1),(2,2),\ldots$. Define

$$
A_0=0,\qquad A_1=1,\qquad A_{j+1}=\omega^{A_j+1}\quad(j\ge1),
\qquad \Xi_{a,b}=T_{b+2}(A_{a+1}+1).
$$

For a starting size $x\ge n$, the two conclusions of the stage are

* $y\in B_j$, $j\le a$, of size at most x implies $y X_h X_h\in B_h$ of size at most $F_{\Xi_{a,b}}(x)$ for all $h\le b$.
* For $h\le b$ and $U\in B_h$ of size at most x, **one** application $U X_h$ is in $B_h$ within that same bound.

At $(0,0)$ both statements follow from $C_m C_n=C_{n^m}$, with at most two exponentiations. For instance two calls of $F_2(t)=t2^t$ exceed $t^t$ and four suffice for the double power. For a later stage set $\Lambda$ equal to the **previous** $\Xi$. The ceilings strictly increase and have coefficients at most two. The previous stage always covers first index b and second index $a-1$. This is the reason for the two stages per level.

## The tests at one stage

For each positive rank r define a test $R_r(\beta,x)$ with ordinal degree $\beta$ and numerical budget $x\ge n$ satisfying $c(\beta)\le x$. The test is on closed terms. The following clauses specify the permitted operands of a term f passing this test.

* At positive rank $d<r$ take any $y\in R_d(\gamma,v)$.
* At rank zero take any $y\in B_h$ of size at most v for **$r-1\le h\le b$**, and put $\gamma=0$. If $r>b+1$ this clause is empty.

In both clauses let $z=\max(x,v)$, with $v\ge n$. Form

$$
\delta=\gamma+T_{r-d}(\beta),\qquad
\theta=T_d(\delta).
$$

At positive d require $f y\in R_d(\delta,K_\theta(z))$. At zero require $f y\in B_h$ of size at most $K_\theta(z)$. This is a definition by increasing r. It is legitimate to enlarge a budget or a degree, keeping the coefficient condition. Induct on rank. The smaller output label has coefficients at most $z+1$ since we add just one pure power. Fact 1 compares the budgets, and the induction hypothesis weakens the positive-rank result. The increase of $T_{r-d}$ in the actor's degree is strict. The numerical cost still records all d remaining exponentiations, even if the next test skips ranks.

**Atom claim.** Every $C_m$, $m\ge n$, passes every positive rank with degree zero and budget m. For $1\le i\le a$, $X_i$ passes every rank $r\ge i+1$ with degree $A_i$ and budget n.

A consequence as soon as the relevant atoms are proved is the **word rule**. For a word in $B_j$ use any $r\ge j+1$. Start the last atom at rank r. For each prepended letter use its test at $r+1$ on the rank r result, adding $\omega^{A_l}$ to the degree for a letter $X_l$, or one for a numeral. A word in $B_0$ has just degree zero. For $j>0$ the resulting degree is strictly below $A_{j+1}=\omega^{A_j+1}$ because there are only finitely many additions of powers with exponent at most $A_j$. At length at most u and starting size u, this uses at most u moves with labels $T_r(\text{new degree})$. Each move's coefficients are at most the current budget plus one.

## Proof of the atom claim

Raw operands are easy. A permitted letter prepends to a word, or two numerals give an index at most $z^z$ on a raw $B_0$ test. This is covered by K. For positive-rank operands take $f\in R_s(\beta,x)$, $1\le s<r$. For an atom of degree A the required degree of the map after acting on f is

$$
\sigma=\beta+T_{r-s}(A).
$$

We must check that map on each permitted y of rank $d<s$ and degree $\gamma$ (zero in a raw test). The final cost label is

$$
\Theta=T_d\big(\gamma+T_{s-d}(\sigma)\big)\ \ge\ T_r(A).
$$

The starting budget for this final test includes the size or budget of y, x and the atom's own budget. We can ignore the extra allowance in the intermediate test on f.

For a numeral $C_m$, apply f to y successively m times. At positive d the degree after l steps is $\gamma+T_{s-d}(\beta)\cdot l$. This is strictly below $\gamma+T_{s-d}(\sigma)$, since $s-d\ge1$, $\sigma>\beta$ and any finite multiple of the smaller power is below the larger. At rank zero each call simply stays in the same raw class. In either case all m moves have labels below $\Theta$ and fit in one phase. Weaken the last result to the required test.

Proceed now by increasing i, simultaneously at **all** $r\ge i+1$. Put $h=i-1$. For the input y we need a word for

$$
t=y X_h X_h,\qquad X_i f y=t f y.
$$

There are three possibilities.

1. At $d=0$ the raw y belongs to some $B_j$ with $j\le b$. The previous stage gives t in $B_h$, since $h\le a-1$.
2. At $1\le d\le i$, y acts on raw $B_h$. Its first application to $X_h$ returns a word there at cost label $T_d(\gamma)<\Theta$. Apply the **one-application** part of the previous stage to finish.
3. At $d>i$, use $X_h$ at rank $i=h+1$, already proved. Thus $y X_h$ passes that rank at degree $A_h+T_{d-i}(\gamma)$. Apply it to raw $X_h$. Both moves have label $T_i(A_h+T_{d-i}(\gamma))<\Theta$. Indeed $T_{d-i}(\gamma+T_{s-d}(\sigma))$ is a pure power strictly larger than each of $A_h$ and $T_{d-i}(\gamma)$, so their sum is smaller too.

Now compile t by the word rule at rank r. Its degree $\eta$ is **strictly below $A_i$**, including the numerical case $i=1$. All the compilation labels are below $T_r(A_i)\le\Theta$, and its length fits the budget just obtained. Acting on f gives degree $\beta'=\beta+T_{r-s}(\eta)<\sigma$ at cost label $T_s(\beta')<\Theta$. Finally act on y at label $T_d(\gamma+T_{s-d}(\beta'))<\Theta$. The output degree at positive d can be weakened to the desired one. These are at most two moves to get the word, one phase to compile it and two final moves. The payment rule covers all of them. The case $i=1$ uses only the already proved numerals. This proves the claim without any induction on a possibly expanding β reduction.

## Closing the triangle

Use the word rule on y at $r=b+2\ge a+1$. Its degree $\eta$ is below $A_{a+1}$. On an argument $X_h$ at rank $h+1$ it yields a test there with degree

$$
A_h+T_{r-h-1}(\eta)<T_{r-h-1}(A_{a+1}).
$$

The right side is a pure power larger than both summands. One last application to raw $X_h$ therefore gives a word in $B_h$. For the single application of U, compile U at rank $h+1$ and apply it directly to raw $X_h$. In both calculations every move has label below $\theta_*=T_{b+2}(A_{a+1})$. The word costs one phase and there are at most two further moves. Thus $K_{\theta_*}(x)$ covers the whole computation.

Both $\Lambda$ and $\omega\cdot\theta_*+7$ are below $\Xi_{a,b}$, which is additively indecomposable. The coefficients in their sum are below 16. Fact 3 proves the stage. This closes the induction and also explains why the variable-length word could be paid for even when its length depended on the operand.

Finally take $(a,b)=(i,i-1)$ and use just the **single atom** $X_i$ at rank $i+1$. Its two applications to M have the same cost label $\theta=T_{i+1}(A_i)$, first on M at rank one with degree zero, then on raw M. To pay for two moves take $\theta'=T_{i+1}(A_i+1)$, strictly bigger. The preceding ceiling $\Lambda$ equals this $\theta'$. For $i\ge2$ we have $A_i+1<\tau_i$ by induction from $A_2=\omega^2$. Thus $\Lambda+\omega\cdot\theta'+7<\tau_{2i+1}$ with coefficients below 16. Facts 2 and 3 give the strict upper bound on the literal index at $x=n$. Confluence turns the final membership in $B_0$ into full normalizability.

## An automatic comparison

For the clock family of [note 308](308-feedback.md) write k for its height. Compare it with a strict, unforced [stack generator](183-copy.md) of clock t, including the [exact generator](182-epsilon.md). Whenever $t>k$ eventually, the stack wins. Indeed the clocks are powers of the common integer n with integer exponents, so $t\ge nk$. Eventually $t-2>2k+1$. The stack already exceeds $F_{\tau_{t-2}}(n)$, and the tower rows increase in height. The clocks and these bounds increase on the tail, so the comparison also holds for running maxima. This gives a sufficient rule with no verdict when the clocks are equal.

~~~sh
python3 omega47.py --audit 50
python3 -m unittest test_omega47
~~~

[The code](../omega47.py) uses Cantor normal forms for the ordinal arithmetic. The audit checks the stage ceilings. The tests also check intermediate degree comparisons, small word reductions and clock ordering. These are finite checks of a handwritten argument. In particular they neither normalize the 47-bit output at two nor certify the universal proof in a theorem prover.
