# 550. Bachmann–Howard at five and a crossover at ten

[Lean proof](../OrdinalBridge/Bridge/Crossover.lean) · [The seven-constructor row](549-seventh.md) · [The adaptive cutoff](548-width.md) · [Independent replays](546-replay.txt)

There are two ways to ask how far the 61-bit program has reached. Fix a large ordinal, say Bachmann–Howard, and ask how early the program gets past its row. Or move the ordinal up on every input, and ask how closely the program follows that diagonal. The same calculation gives **a new small-input result** for the first question and **an exact limitation** for the second.

## A comparison to keep straight

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply $C_n$ separately and fully β-normalize without η. Write $p(n)$ for the output index and $L(n)$ for the shortest full normalization length in ordinary β-steps. As in [352](352-branches.md), $F_0(x)=x+1$, $F_{d+1}(x)=F_d^{[x]}(x)$ and $F_d(x)=F_{d[x]}(x)$ at limits. Bracketed exponents count iterations.

$$
B_j=D_0D_j0,\qquad E(j)=F_{B_j}(j),\qquad \mathrm{BH}=B_2.
$$

The [ordinal identification](357-buchholz.md) uses our particular branches. At five the two benchmarks are $F_{B_2}(5)$ and $F_{B_5}(5)$. A proof about the first leaves the second open.

For $j\ge2$ write

$$
R(j,h)=D_0D_{j-1}^{[h+1]}0,\qquad
N(n)=n^{n^{n^n}-1},\qquad
A(n,j,h,x)=F_{R(j,h)}^{[N(n)]}(x).
$$

The frame allowance $h$ counts the consecutive constructors **after** taking one branch. The row itself has one more. [549](549-seventh.md) gives, for $n\ge5$ and $2\le x\le n^n$,

$$
A(n,n-3,6,x)<L(n),\qquad n^{A(n,n-3,6,x)}\le p(n).
$$

That compiler theorem uses handwritten arguments as well as Lean lemmas. Every numerical comparison below between explicit expressions is checked in Lean independently of the compiler.

## Consequences for the 61 bits

**Bachmann–Howard.** Both $L(5)$ and $p(5)$ strictly exceed $F_{\mathrm{BH}}(x)$ for **every** $2\le x\le6$. In particular the comparison at equal inputs now starts at five. For $n\ge6$ the [earlier result](533-branch.md) already gives the same-input comparison, with a much stronger bound from a different construction. We have no minimality result at four.

**Moving diagonal.** At every input from five through nine, both $L(n)$ and $p(n)$ beat $E(n-3)$. We can see where the proof runs out by comparing the number of copies of $D_{n-4}$ in two ordinal descriptions.

| Input $n$ | Target $E(j)$ with $j=n-3$ | Branch used by the target | Row supplied by 549 | Result for the expression |
|---:|---|---|---|---|
| 5 | $E(2)$ | $D_0 D_1^{[2]}1$ | $D_0 D_1^{[7]}0$ | One call wins |
| 6 | $E(3)$ | $D_0 D_2^{[3]}1$ | $D_0 D_2^{[7]}0$ | One call wins |
| 7 | $E(4)$ | $D_0 D_3^{[4]}1$ | $D_0 D_3^{[7]}0$ | One call wins |
| 8 | $E(5)$ | $D_0 D_4^{[5]}1$ | $D_0 D_4^{[7]}0$ | One call wins |
| 9 | $E(6)$ | $D_0 D_5^{[6]}1$ | $D_0 D_5^{[7]}0$ | One call wins |
| 10 | $E(7)$ | $D_0 D_6^{[7]}1$ | $D_0 D_6^{[7]}0$ | Even $N(10)$ calls and two extra powers lose |

The 1 on the left is $D_0 0$. At ten the target has that **one extra unit**. From ten onward, [`loses`](../OrdinalBridge/Bridge/Crossover.lean) gives for every $2\le x\le n^n$

$$
\boxed{n^{n^{A(n,n-3,6,x)}}<E(n-3).}
$$

The expression on the left deliberately includes even more than the lower bound on $p(n)$ above. It is **not an upper bound on the program**. The projections discard children, decrease labels and take only the number of calls we can explain. The discarded work may decide the real comparison.

## The exact theorem for any number of slots

**Theorem** ([`threshold`](../OrdinalBridge/Bridge/Crossover.lean)). Suppose $6\le j\le n\le j^j+2$. Then for every $h\ge0$,

$$
\boxed{E(j)<A(n,j,h,n^n)\quad\Longleftrightarrow\quad j\le h.}
$$

On the winning side the very first call suffices. On the losing side even two additional powers of $n$ after the whole iteration fail, at any allowed starting request.

### Why one more constructor wins

The stronger positive lemma [`reach`](../OrdinalBridge/Bridge/Crossover.lean) allows $j\ge2$, $2\le t\le h$, $y\ge t+4$ independently. It gives

$$
F_{B_j}(t)<F_{R(j,h)}(y).
$$

Put $d=B_j[t]=D_0D_{j-1}^{[t]}1$. The first $t$ inner principals agree. Next the unit at index zero loses to another $D_{j-1}$. Even a successor appended at the outermost level cannot change that first difference, so $d+1<R(j,h)$.

Comparing the ordinal names alone would miss the change of numerical argument. The notation $d$ has $t+2$ constructors. The [two-call lemma](537-gap.md#why-comparing-two-inputs-is-delicate) applies at $y\ge t+4\ge6$. The [uniform comparison](358-uniform.md) charges at most $t+4$ for $d+1$. Thus

$$
F_{B_j}(t)=F_d(t)\le F_d^{[2]}(y)\le F_{d+1}(y)<F_{R(j,h)}(y).
$$

Take $t=j$, $y=n^n$ for the positive direction of the theorem and [`wins`](../OrdinalBridge/Bridge/Crossover.lean) at $5\le n\le9$. All further calls increase the value. For [`atFive`](../OrdinalBridge/Bridge/Crossover.lean) instead take $j=2$, $h=6$, $y=5^5=3125$ and each $2\le t\le6$. This avoids assuming that an arbitrary row increases with its input.

### Why all the calls can still lose

If $h<j$, the expanded notation has $h+2\le j+1$ constructors. Its leading indices are at most $j-1$. Thus it is below or equal to $D_0D_{j-1}^{[j]}0$, the [losing ceiling of 548](548-width.md). That theorem uses a grant calibrated to $j$. Our machine starts at the **larger** input $n$, so we must show that its initial value, its call count and its descriptions are affordable.

Put $d=B_j[j-1]$, $t_0=j$, $t_{r+1}=F_{d+1}(t_r)$ and $T=t_{j-2}$. This $T$ is the grant. For every $y\ge j$ the known power bound, uniform comparison and successor rule give

$$
y^y<F_{B_2}(y)<F_d(y)\le F_{d+1}(y).
$$

Thus $t_{r+1}\ge t_r^{t_r}+2$. The first four steps alone give

$$
t_1\ge n,\quad t_2\ge n^n+2,\quad t_3\ge n^{n^n}+2,\quad t_4\ge N(n)+2.
$$

Here we used $n\le j^j+2$. Since $j-2\ge4$, the grant covers the start and all $N(n)+2$ operations. The row charge is at most $j+3$, also affordable. The value after $N(n)$ calls exceeds $n$ since $N(n)\ge n$ and each call advances the value. Each extra exponentiation $v\mapsto n^v$ is then allowed by the self-power rule. Consequently the entire calculation fits under the losing ceiling. This is [`short`](../OrdinalBridge/Bridge/Crossover.lean).

### What the same-input problem needs

Set $j=n$. In this family of rows **ending in zero** the exact threshold is $n+1$ nested $D_{n-1}$ inside $D_0$. With a unit instead, [548](548-width.md) shows that $n$ such constructors already suffice for two calls. Both use $n+2$ principal constructors overall.

The physical result now supplies seven nested $D_{n-4}$. It improves the length of the run and leaves the index unchanged. Even arbitrarily extending a run at that lower index would leave the leading index too small under the description and iteration budgets of 548. A promising test is whether the [tall internal node of 546](546-folds.md) can supply an **acting** higher-index frame after the [periodic path of 547](547-skip.md) has been edited and reactivated. This asks for a reusable operation on a forest with different earlier children at each position. Producing a long path once is already possible.

~~~sh
bash OrdinalBridge/replay.sh
~~~

The [transcript](546-replay.txt) includes the hypotheses of each comparison, the axiom audit and independent checker totals.
