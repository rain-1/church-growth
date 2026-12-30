# 490. Two enormous running maxima that keep overtaking one another

The [37-bit Clock](306-reset.md) returns numbers on multiples of six. Spending three bits on a delay moves its hits to **both other even residues**. The resulting race never stabilizes. At every sufficiently large cutoff N, the winner is ahead of the loser by **more than N iterations of $F_{\omega^2+\omega}$**. The winner changes twice every six inputs.

We can also spend four bits on the **interior** of the repeated operation. This solves [37-bit holdout 17240150](../results/round488/open.csv), produces a 41-bit program which beats Clock at every sufficiently large cutoff, and gives a new family with an exact number of iterations at each cutoff.

These are results for a particular infinite family. The [41-bit strict program R](162-transformers.md) eventually outruns each fixed member of this family. The distinction between long-run upper bounds and the behavior of individual records is especially clear here.

## Four sources

Give a closed BLC program the free input $M=C_n=\lambda f x.f^{[n]}x$, using brackets for iteration. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. Its unshared BLC size is $5k+6$. The record through cutoff N is the largest k seen so far, initially $-1$. A divergent input or a normal form of another shape leaves the record unchanged.

Let $T_X a b=b\,a\,X$. In the table $S_r X=X^{[r]}T_X$, where r counts applications of the current value X to an initial operand $T_X$. For r equal to the original input n, write $m\,X\,T_X$ under the input binder.

~~~text
37 · 17240150     λm.m (λx.x (x (λa b.b a x))) m
0001011000011001100000010110110111010

38 · 32144183     λm.m (λx.m x (λa b.b a x)) m
00010110000101110100000010110110111010

40 · 101513046    λm.m m (λx.x (λa b.b a x)) (λz.m)
0001010110100001100000010110110111000110

41 · 207468131    λm.m m (λx.x (x (λa b.b a x))) m
00010101101000011001100000010110110111010
~~~

Write $T=F_{\omega^2+\omega}$ in [our convention](167-landmarks.md). The **depth** d at cutoff N means the strict window $T^{[d]}(N)<R(N)<T^{[d+1]}(N)$. In each line n is the **most recent hit**, possibly different for different programs. All statements in this table hold eventually.

| Bits and rank | Copies r | Body at M | Hit residues mod six | Depth d |
|---|---:|---|---|---|
| 33 · [D](278-reset.md) | 1 | $M S_1 M$ | 0 | $n/3-1$ |
| 37 · 17240150 | 2 | $M S_2 M$ | 0 | $n/3$ |
| 38 · 32144183 | n | $M S_n M$ | 0 | $n/3$ |
| 37 · [Clock](306-reset.md) | 1 | $M M S_1 M$ | 0 | $n^n/3-1$ |
| 40 · 101513046 | 1 | $M M S_1(K M)$ | 2, 4 | $(n^n-1)/3-1$ |
| 41 · 207468131 | 2 | $M M S_2 M$ | 0 | $n^n/3$ |

Here $K a b=a$. In the first three lines the growth order is the order displayed. The 37-bit answer at the second line loses to the earlier [Seed](306-reset.md), $M S_1(M M)$. The 38-bit answer **beats Seed**, although all three have depth $n/3$. Clock beats all four of these linear clocks, including Seed.

## Why the largest value so far still oscillates

One application of $S_1$ to $K M$ leaves M. On even input n the remaining $n^n-1$ applications finish an integral number of three-step rounds exactly when $n\equiv 2,4\bmod 6$. Here we use $n^n\equiv1\bmod3$ when n is even and not divisible by three. On odd inputs from three, the [weak head divergence of the third update](139-odd.md) prevents an answer.

For $u=6\lfloor N/6\rfloor$ the comparison now follows just from the two input dates.

| Cutoff mod six | Last Clock hit | Last delayed hit | Larger record |
|---|---:|---:|---|
| 0, 1 | u | $u-2$ | Clock |
| 2, 3 | u | $u+2$ | Delayed |
| 4, 5 | u | $u+4$ | Delayed |

Two more units in the base and exponent make the depth difference greater than $N+1$ on a tail, even allowing the subtraction of one for the delay. The depth windows therefore imply $R_\mathrm{win}(N)>T^{[N]}(R_\mathrm{lose}(N))$. Both records are between $F_{\omega^2+\omega+1}$ and its second iterate on a tail. This follows from the depth windows since the depths eventually exceed N and are primitive recursive in N. The name of that ordinal interval alone hides both the permanent crossings and the size of the gaps.

## The family and its numerical domain

Allow an outer count h formed as the product of the indices of one or more pure application trees of m. This is the [clock grammar](306-reset.md), giving a source $Q_1(Q_2(\cdots(Q_d S_r)\cdots))$ applied to V or to $K V$. The seed V is another such tree, with index v. Each tree uses only m and binary application. At $n\ge2$ an application of expressions of indices a and b has index $b^a$.

In the step $S_r$, allow any positive sum of products of tree indices as r, with the empty product one. Concretely, end the body with $T_X$ and wrap it with a nonempty sequence of operators. Each is X or $Q_1(Q_2(\cdots(Q_e X)\cdots))$, with the trees referring to the original input. One such wrapper applies X a product of counts many times. Concatenating wrappers adds these products. The value r remains fixed while X changes.

Put $\delta=1$ for the delayed seed and zero otherwise. The first update with delay gives $S_r(K V)=V$ for every positive r. We prove below that at all sufficiently large n,

* Odd n give no weak head normal form.
* At even n there is a literal numeral exactly when $3\mid h(n)-\delta$. All other even inputs give a normal form of a different shape.
* If $\delta=0$, the hits are the multiples of six. If $\delta=1$, residue four always hits, and residue two also hits precisely when an even number of the outer factors $Q_i$ are bare m.

Indeed every tree has the parity of n and is divisible by three exactly when n is. On residue two, each composite tree gives one modulo three because the exponent at its root is even, while a bare m gives two. Consecutive hits have gaps at most six.

## The change inside a round

Fix a current seed $M=C_s$, possibly much larger than the original input. Put
$$
k=s^r,\quad t=rk,\quad A=T_M,\quad U=A^{[k]},\quad B=T_U,\quad E_j=A^{[j]}B.
$$
Unapplied powers stand for functions waiting for an argument. Starting with M, the first two updates give **U and $E_t$**. Applying M to a composition power multiplies its length by s. Applying U to a term adds k copies of A. This is why the first height is exponential in r and the second is only r times the first. Neither U nor $E_t$ can be a numeral. Their finite payloads normalize under the leading binders, leaving a bound variable with two operands.

In the third update the first of r calls gives
$$
E_t T_{E_t}=M E_{t-1} E_t=E_{t-1}^{[s]} E_t.
$$
With $[M]_j$ denoting j trailing operands, cancellation gives
$$
E_{t-1}E_t=E_1^{[s]}U\,[M]_{2t-3},\qquad E_1 U=E_k M .
$$
Indeed $E_j b=b E_{j-1} M$ for $j>0$, so $E_j E_{j+1}=E_{j-1}E_j M M$ until we reach $B E_1$. Its first trailing M gives $M E_1 U$.

Here is why the old swap calculation still works with **two separate heights** k and t. Let $D_j=B^{[j]}M$, $R_y=A^{[y]}$, $N_x=C_x$. Then
$$
D_1 N_x=R_{k s^x},\quad D_{j+1} N_x=D_j^{[x]}U,\quad
D_{j+1} R_y=(A^{[y+k-1]}D_j)M .
$$
For even s, $D_j$ at $j\ge1$ swaps even numerals and even powers. The first and third equations start the induction, with $A^{[i]} M$ preserving numerals. For later steps, $(A D_j)N_x=D_j^{[x]}M$ is numerical because x is even. Each further A preserves this numerical action. Thus both directions of the swap persist. Also
$$
E_1 N_x=D_x,\qquad E_1 D_j=(A^{[2k-1]}D_{j-1}) M M .
$$
The second expression is numerical, so $E_2$ and every higher E preserve even numerals. In $E_1^{[s]}U$ the first call gives $E_k M$, and the remaining odd number leaves a $D_j$. Three trailing M operands turn it into a power, then an A tower on M, then a numeral. Further operands and the remaining $E_{t-1}$ calls preserve numerals. The final $r-1$ calls to $E_t$ in the third update do too. Each new seed stays even and at least s, as also follows from the numerical bounds below. This proves the return for even $s\ge6$.

For odd $s\ge3$, the [forced loop](139-odd.md) is insensitive to the new k. In detail $D_1$ still swaps the odd classes. With $P_j=A^{[j]}D_1$, $P_1 M=R_y$ for some $y\ge2$, and the next call gives $P_1 R_y=P_y M$. Thus $P_2 M$ forces itself since each higher $P_j M$ forces the previous one. These are head demands because every positive A or B tower is an appender which puts its argument in head position. A finite head calculation would strictly shorten on the return.

Now $D_2 U=P_{2k-1}M$ diverges, while $D_2 N_x$ is a numeral by odd swapping. Consequently $D_3 N_x$ diverges and $D_3 U$ is numerical, so $D_4 N_x$ also diverges. For $j\ge5$, $D_j N_x$ forces $D_{j-1}U$ and hence $D_{j-2} M$. Thus $E_1 D_j$ diverges for $j\ge4$ and is numerical for $j=3$. For $s\ge5$, $E_2 M$ forces $E_1 D_s$. At $s=3$, $E_2 M=D_q$ with odd $q\ge3$, and $E_2 D_q=(A^{[2k-1]}D_{q-2})M M U M$ forces the P loop or the divergent D case. Hence $E_k M$ diverges for every odd seed here. The cancellation above forces this computation and all later updates demand it. This proves the asserted domain on a tail.

## How much work one round buys

Let $b_r(s)$ be the index after a complete round from an even seed $s\ge6$. Put $Jf(x)=f^{[x]}(x)$, $P_i=F_{\omega\cdot i}$, $Q=F_{\omega^2}$, so $P_{i+1}(x)=(J^{[x]}P_i)(x)$, $Q(x)=P_x(x)$, $T(x)=(J^{[x]}Q)(x)$. All the reference functions are increasing above the identity on the range considered. The key estimates are
$$
\boxed{b_r(s)\ge(J^{[u]}Q)(s)\quad(2u\le t-3),\qquad
f_r(b_r(s))<T(f_r(s)),\quad f_r(s)=4r s^r.}
$$
In the second inequality r is fixed during the round and when measuring its result. The dependence on r in the upper bound is what lets us repeat the comparison without losing a level each time.

### Scalar equations

Use even weights at least s. Write $D_j N_x=R_{p_j(x)}$, $D_j R_x=N_{d_j(x)}$ for positive j, $(A^{[i]}D_j)N_x=N_{h_{j,i}(x)}$ at $j=0$ or $i\ge1$, and $E_i N_x=N_{e_i(x)}$ for $i\ge2$. Put $K_s g(x)=g^{[x]}(s)$. The preceding β equations give
$$
\begin{aligned}
h_{0,0}(x)&=x^s, & h_{j,i+1}&=K_s h_{j,i},\\
p_1(x)&=k s^x, & d_{j+1}(x)&=h_{j,x+k-1}(s),\\
p_{j+1}(x)&=(p_j\circ d_j)^{[x/2]}(k),&
h_{j,1}(x)&=(d_j\circ p_j)^{[x/2]}(s) &&(j\ge1),\\
w(x)&=s^{h_{x-1,2k-1}(s)},&
e_2(x)&=w^{[x/2]}(s),\qquad e_{i+1}=K_s e_i.
\end{aligned}
$$
Here w counts two consecutive $E_1$ calls. Starting $E_1^{[s]}U$ at $E_k M$ gives the readout
$$
\begin{aligned}
y&=e_k(s),\qquad a=w^{[s/2-1]}(y),\qquad p=p_a(s),\\
z&=(x\mapsto s^x)^{[2t-6]}(h_{0,p}(s)),\\
b_r(s)&=e_t^{[r-1]}\big(e_{t-1}^{[s-1]}(z)\big).
\end{aligned}
$$
The one remaining $E_1$ call leaves $D_a$. Its first three M operands account for $p$ and $h_{0,p}$. Each additional M raises s to the preceding index.

### Lower bound

Use the [fixed-seed lemma](278-reset.md). If $g(x)\ge x+2$ on the even weights and g dominates an increasing reference function F above the identity, then $K_s^{[2]}g\ge JF$. In one scan half the calls reach x, leaving half to simulate F. In a second scan the last two such simulations already buy x calls.

The proof that $d_j(p_j(x))\ge P_j(x)$ in [note 278](278-reset.md#an-entire-omega-level-per-swap) works with the new k. To spell out the dependence, the first half-swap now gives $p_1(x)=ks^x\ge s+2x$ and each further $p_{j+1}$ starts x swaps at k instead of s. Every half increases weight by at least two. The ladder on the previous level gives $h_{j,i}(x)\ge x+2i$ and $h_{j,i}(x)\ge(J^{[u]}P_j)(x)$ for $i\ge2u+1$. Indeed the first line at positive j uses the $x/2$ double swaps, of which all but the last suffice to reach x. At zero start with $x^s$. The fixed-seed lemma propagates the bounds. Thus $i\ge2x+2$ gives $h_{j,i}(s)\ge P_{j+1}(x)$ by spending one call reaching x and another evaluating the ladder there. In the next double swap $i=p_{j+1}(x)+k-1$ is large enough. This completes the simultaneous induction.

In $w(x)$ the first two calls at height $2k-2$ suffice to reach $P_{x-1}(s)\ge x$ and then $P_{x-1}(x)$. Consequently $w^{[2]}(x)\ge Q(x)$. In $e_2(x)$ the first $x/2-2$ calls reach x and the last two give Q. Applying the fixed-seed lemma up to $e_{t-1}$ gives the first boxed bound, since $z\ge s$ and the remaining calls only increase their inputs. For $r\ge2$ we have $t\ge2s^2\ge2(s+6)+3$. Taking $u=s+6$ gives
$$
b_r(s)>T(s+5).
$$
Indeed the first call of $J^{[s+5]}Q$ reaches above $s+5$ and the second already beats T there.

### Upper bound

Run the [upper induction of note 306](306-reset.md#the-new-upper-bound) with an initial floor of $4t$. Whenever $Y\ge\max(x,4t)$, both $p_j(x)$ and $d_j(x)$ are at most $P_{2j+1}(Y)$ and $h_{j,i}(x)\le(J^{[i]}P_{2j+1})(Y)$. To see this, both initial operations $x^s$ and $ks^x$ fit in $P_1(Y)$. The x swaps in $h_{j,1}$ or $p_{j+1}$ start at s or k, both covered by Y. Each $K_s$ step costs one J. The new $d_{j+1}$ uses $x+k-1\le 2Y$ levels. Two calls to $P_{2j+2}$ suffice because the second starts above $2Y$, and those two calls fit in $P_{2j+3}$. Increase Y after every call, retaining the floor.

The same estimate at $j=x-1$ shows $w(x)\le P_{2Y+2}(Y)\le Q^{[2]}(Y)$, including the final power. Hence $e_i(x)\le(J^{[i-1]}Q)(Y)$ for $i\ge2$. Set $H=J^{[t-1]}Q$ and $Y_0=4t$. We get $y\le H(Y_0)$. Starting with that bound, at most $s-2$ calls to Q cover a, two cover p since $P_{2a+1}$ fits, one covers $h_{0,p}(s)$, and $2t-6$ cover the remaining powers. The total is less than $4t$, so one H call on $H(Y_0)$ covers z. Each final e call also fits in H. Thus
$$
b_r(s)\le H^{[s+r]}(Y_0).
$$
Another H call absorbs $f_r$ since $H(Y)>4r Y^r$ for $Y\ge4t$ by $r\le Y$ and the finite $F_3$ bound. As $s+r+1<4t$, all these calls fit inside $(JH)(Y_0)<T(Y_0)$. This proves the second boxed inequality.

## Exact depth and the extra call

For the most recent hit n through N put $l=(h(n)-\delta)/3$. The answer at n is $b_r^{[l]}(v)$ with r and v evaluated at n. The number of complete calls of T from N is eventually
$$
\boxed{d=l-\mathbf 1_{\{r=1,\ V=m\}}.}
$$

For r equal to one, [note 479](479-rounds.md) gives $b_1(s)<T(s)$ and the preserved margin $s\ge2x+5\Rightarrow b_1(s)\ge2T(x)+5$. With a single leaf, $b_1(n)\ge8n\ge2N+5$ and the depth is $l-1$. A larger seed supplies the margin in advance and remains below T at N. These proofs use only the number of rounds and the gap of at most five, so they also work after a delay.

For $r\ge2$ the new lower bound covers the initial gap in one call, giving more than $T^{[l]}(N)$ after l rounds. The upper bound iterates with r held fixed throughout that hit. Its initial argument $4r v^r$ is primitive recursive in n, hence eventually less than $T(N)$. This gives the strict upper bound $T^{[l+1]}(N)$. At earlier hits the round count is smaller and the depth correction unchanged, so their upper bounds fit as well. Finitely many early values are eventually absorbed. The counts are primitive recursive in N, so every member eventually lies below $G^{[2]}(N)$ for $G(x)=T^{[x]}(x)$. Indeed $G(N)$ eventually exceeds the depth by at least one, so another G call provides more than enough iterations. This also proves the stated comparison with R by [note 167](167-landmarks.md).

## A decision procedure for the small races

For any two fixed sources in the family, compare the effective round counts first. **One extra round beats any change to the starting parameters** on a tail. For the shorter computation use its bound $f_r(v)$. The first round of the longer computation beats $2 f_r(v)+7$ eventually because it dominates an Ackermann function on an input at least $N-5$, while $f_r(v)$ is primitive recursive in N. Every subsequent round preserves that margin over T. For r equal to one this follows from the proof in [479](479-rounds.md), where there are at least two spare doublings, and for larger r it follows from the stronger lower bound. Thus the longer computation beats even the upper estimate for the shorter one.

At equal counts the scale of the **first** round is $t=r v^r$. Suppose one source has first scale $t'\ge 2 f_r(v)+7$. Its lower bound permits $u=f_r(v)+2$. In the first two calls of $J^{[u-1]}Q$ it passes $f_r(v)$ and then $T(f_r(v))$. Four more doublings are available. Hence its new seed exceeds $2 f_r(b_r(v))+7$, and its next scale is at least this seed. Induct on the shared number of rounds. In particular any eventual separation by an unbounded factor in the first scales suffices.

The [enumerator](../raised490.py) covers **all 25 literal sources through 41 bits in this grammar**. Every extra leaf among the outer clock trees or in the seed costs four bits, counting from one clock leaf and one seed leaf. Writing a delayed seed as a direct abstraction with an unused argument costs $2+a$ extra bits on a seed with $a$ leaves. In the body of the update every wrapper beyond the first costs four bits, plus five for each leaf of each tree used to power a wrapper. The base is 33. Through 41 the only copy counts are $1,2,3,n$.

* On each cutoff residue separately, write $x=N-g$ for the last hit. The possible clocks at x are $x,x^2,x^3,x^x,x^{x+1},x^{x^2},x^{x^x}$. Their order follows the displayed list except for $x^x$ versus $x^{x+1}$. Compare these by the offsets of their exponents from N, then by the larger base. An exponent advantage of one suffices since the ratio from bounded shifts of the base raised to N stays bounded above and away from zero. When the exponent offsets and base agree the powers coincide. For equal shapes compare the bases. Subtract the delay before counting rounds. For the linear clock even adjacent distinct even bases differ by at least two, so this subtraction cannot reverse their order.
* Equal round counts here imply the same last input, clock value and delay. The possible pairs $(v,r)$ in increasing order are
$$
(n,1), (n,2), (n,3), (n^n,1), (n,n), (n^n,2),
(n^{n^2},1), (n^{n^n},1).
$$
Their first scales differ by unbounded factors. Identical pairs give the same answer at that hit.

Through 39 bits Clock wins inside this grammar. Through 40 the lead is split between Clock and the delayed version as above. Through 41 the winner within the grammar is rank 208094991 with $h(n)=n^{n^n}$ and one copy in the step, already covered by the [pure clock theorem](306-reset.md). The new two-copy rank 207468131 beats the old 37-bit Clock while keeping its outer clock unchanged.

~~~sh
python3 raised490.py
python3 raised490.py --compare 0001010110100001100000010110110111000110 0001010110100001100000010110110111010
~~~

The second command prints `<<>>>>`. The checker verifies source ranks, the open β identities, small power calculations with rigid variables, the family enumeration and the comparisons by cutoff residue. Pass other BLC strings for depth formulas. Comparison is restricted to this grammar through 41. The depth theorem applies at arbitrary sizes. The unbounded claims use the hand proofs, with no Lean verification and no claim of a global record.
