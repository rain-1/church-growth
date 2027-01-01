# 655. A missed numeral can still contain two Ackermann diagonals

How large is a program's answer **at this input**, counting the whole normal form even if it is not a number? The [32-bit numerical record holder J](478-diagonal.md) misses every odd input after three in the numerical race. Those misses have a surprisingly precise size. They contain **two** Ackermann diagonals, however large the input. On even inputs its depth instead grows without bound. At 34 bits we get unbounded depth on *both* parities on a higher scale.

Give the closed program P the Church numeral $M=C_n=\lambda f x.f^{[n]}x$ for free. Let $S_P(n)$ be the BLC length of the full unshared β-normal form of $P M$, with no η. Thus $|C_x|=5x+6$. We prove pointwise inequalities. No maximum over previous inputs is taken. Each of J, B and P normalizes at every input.

Use the [hierarchy of note 167](167-landmarks.md), with $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $A(x)=F_x(x)=F_\omega(x)$ and $L(x)=F_{\omega+x}(x)=F_{\omega\cdot2}(x)$. Square brackets count iterations.

~~~text
J m = m (λa.a (λb c.c b) m) m    00010110000101100000011011011010
B m = m (λa.a (λb c.c b m)) m    0001011000011000000101101101111010
P m = m (λa.a a (λb c.c b a)) m  0001011000010110100000010110110111010
~~~

For $n\ge17$ except where marked eventual, the following are **strict** lower and upper bounds on size. Write $c(x)=5x+6$.

| Source | Input | r | Lower | Upper |
|---|---|---:|---|---|
| J, 32 bits | even | $\lfloor n/3\rfloor$ | $c(A^{[r]}(n))$ | $c(A^{[r]}(n+1))$ |
| J | odd | $2$ | $c(A^{[2]}(n))$ | $c(A^{[2]}(n+1))$ |
| B, 34 bits | even | $\lfloor n/3\rfloor$ | $c(L^{[r-1]}(n))$ | $c(L^{[r]}(n))$ |
| B | odd | $\lfloor(n+1)/4\rfloor$ | $c(L^{[r-1]}(n))$ | $c(L^{[r]}(n))$ |
| P, 37 bits | even | $n/2$ | $c(L^{[r]}(n))$ | $c(L^{[r+1]}(n))$ |
| P | odd | | $c(L(n))$ | $c(L^{[2]}(n))$ eventually |

**P and B trade places at every sufficiently large input.** The faster numerical record of P in [596](596-pairs.md) conceals its permanent disadvantage on odd inputs. Another trap is [the 33-bit moving reset D](278-reset.md). D's record clears $F_{\omega^2}$ but D diverges at every odd input from three. It cannot witness an eventual pointwise inequality.

## J. How much does an unfinished excursion retain?

Use $R\,a\,b=b\,a$, $X_0=M$, $X_{i+1}=R X_i$, $b=n^n$ and $U(a)=a R M$. J applies U exactly n times to M. The [block proof][276] gives totality. A state $(0,w)$ is $C_w$. At positive height i the state $(i,w)$ is the waiting power $\lambda t.X_i^{[w]}t$. At weight one this is β-equivalent to $X_i$ since the latter reduces to an abstraction. Expanding it just appends w copies of the closed payload $X_{i-1}$ to t. Its exact bit size is

$$
4+w\big(2+|M|+6(i-1)\big).
$$

A numerical seed $C_p$ first gives $X_p$ and then $(p-1,n)$. On a positive state $(i,w)$ with $w\ge2$,

$$
U(i,w)=(X_i^{[w-2]}C_b)\,M.
$$

Indeed $X_i R=X_i$ and $X_i X_i=M M$ by $X_i X_j=X_{i-1} X_{j-1}$ at positive heights. In particular the third update from $C_p$ first computes $X_{p-1}^{[n-2]}C_b$. Call the trajectory starting at a numeral, up to its next numeral, an excursion.

### A bound on a single action

Apply $X_i$, $i>0$, to $(j,w)$ with $w\ge n$. The result has height below $\max(i,j)$. Its weight v satisfies

$$
v\ge w,\qquad
b v\le\begin{cases}
F_{i+1}(b w)& i>j,\\
F_{j+2}(b w)& i\le j.
\end{cases}
$$

In fact $v\ge w+2$ except possibly on a numeral with $i>1$. This adapts the padded-coordinate argument of [Lambweh 276][276] to the F convention.

On a numeral, $i=1$ gives $C_{n^w}$, with $b n^w\le F_2(bw)$, while $i>1$ gives $(i-1,w)$. On a positive block use

$$
X_j^{[w-1]}(X_j X_{i-1}).
$$

The inner product cancels to a state of weight n or b and height at most $|j-(i-1)|$, strictly below $\max(i,j)$. Induct on maximum height, proving $i>j$ first at each maximum. If $i>j$, all remaining calls are at smaller maximum. If the current height k is below j, the cost is at most $F_{j+1}\le F_i$ on the padded weight. If it is at least j, then $j\le i-2$ and $k\le i-2$ throughout that part, so the cost is at most $F_{k+2}\le F_i$. If $i\le j$, all remaining operands are below j, so the first part at j gives cost at most $F_{j+1}$. In each case one preliminary call covers $b^2$ from $bw$ and $w-1$ more calls fit in the successor. For the lower side each pair of remaining calls gains at least two by induction, since the only possible exception leaves a positive height. Thus $v\ge n+2\lfloor(w-1)/2\rfloor\ge w+2$.

### A bounded return time yields one hierarchy level per row

Use standard numerals of index at least n. The definition of standard depends on the fixed n.

| n | Standard index | Return under repeated $X_d$, $d>0$ |
|---|---|---|
| odd | odd | at most two calls |
| multiple of six | multiple of six | at most three calls |
| other even | four modulo twelve | at most four calls |

Here b is standard and each return stays standard. For odd n use [the odd-pair argument][277]. For multiples of six use [the three-call calculation](478-diagonal.md). For other even n use [the return cycles][278]. In each case a row $d>1$ needs at least two calls to return.

**Claim.** If the standard starting index satisfies $z\ge8x$ with $x\ge n$, the next numeral under $X_d$ has index at least $8F_{d+1}(x)$. For row one, $n^z\ge8x2^x$. For $d>1$ the first two calls give

$$
X_d^{[2]} C_z=X_{d-1}^{[z-1]} C_b.
$$

The first call made $(d-1,z)$ and the second supplied $X_{d-1}$ to that block. The right side has at least $\lfloor(z-1)/4\rfloor\ge2x-1$ complete returns of row $d-1$. Starting from $b\ge8n$, the first $x-1$ returns suffice to reach $8x$ by the induction hypothesis and doubling. The next x give $8F_d^{[x]}(x)$. Neither the leftover lower-row calls nor completing the row-d return can reduce the weight. This proves the claim without requiring a uniform exact period.

Now take $d=p-1$. In $n-2$ calls from b there are at least two full returns. The first gives at least $8F_p(n)\ge8p$ since the finite rows at n at least double with each rise from row one. The second gives at least $8A(p)$. Appending M to the result cannot spoil this. On a numeral it exponentiates. On a positive block of weight w it runs w single actions from M and hence produces weight at least $n+2\lfloor w/2\rfloor$. Likewise every later U step before the next return preserves this lower bound, since $w-2$ calls from b gain at least $2\lfloor(w-2)/2\rfloor$.

### Why there is room for the unshared answer

Starting at $p\ge n$, consider any prefix of this excursion of at least three and at most n updates. Its final weight w satisfies

$$
b w\le F_p^{[n]}(p).
$$

Indeed the part $X_{p-1}^{[n-2]} C_b$ costs at most $n-2$ applications of $F_p$ on the padded weight, and $F_p(p)$ covers $b^2$. Set $t=F_p^{[n-1]}(p)$. One further call gives t applications of $K=F_{p-1}$ from t. Appending M now costs at most $1+t/b$ calls of K, either exponentiating or carrying out at most $t/b$ single actions from M at height at most $p-2$. Any remaining height is at most $p-3$. Each later U update before or at the return needs at most two K calls. Indeed if u covers $b^2$ and the padded current weight, the pre-append calculation takes at most u calls of $F_{p-2}$ starting below u, and the same applies at the new bound to the append. The total cost in K calls is at most $1+t/b+2n<t$.

Put $z=F_p^{[n]}(p)$. This covers the weight and height. The size of the state is at most $32z^2$. If the excursion returns to a numeral and J has only one or two steps left, their heights are at most the returned weight and their weights at most n, so the same bound holds. Finally

$$
32z^2<F_p(z)\le F_{p+1}(p+1)=A(p+1).
$$

The room to pay for printing is an entire finite-row call.

### How many excursions?

For even n every return takes three updates from the actual seeds, by [the multiple-of-six arithmetic](478-diagonal.md) and [the other even cycles][278]. Thus $\lfloor n/3\rfloor$ excursions complete. The last numerical index p is either printed as $C_p$ or used in $X_p$ or $(p-1,n)$, both longer than $C_p$ here. For odd n the first two steps reach height $n-1$ and each subsequent U lowers height by two up to the return, by [the odd-pair argument][277]. This takes $(n+3)/2$ steps. The new seed exceeds $8A(n)$, leaving enough steps for the first three of the next excursion but far too few to return. Its final weight is at least $8A(p)$, sufficient even before accounting for all the payloads.

Every completed return has index $p'$ with $p'\ge8A(p)$ and $p'+1\le A(p+1)$. Inducting these bounds and using the size estimate on the final excursion proves both J rows.

## B. Two different return clocks, one common scale

Here $T a b=b\,a\,M$, $H_i=T^{[i]} M$, $G_i=T^{[i]} T$. Each source update maps X to $X T$. From $C_p$ the next states are the waiting power $T^{[p]}$, then $G_p$, then $G_p M$. At even n this last state is numerical. At odd n it is $H_k$ with $k>0$, followed by the numeral $H_k M$. We use the [totality and parity proof](297-fixed.md). With $m=|M|$ the waiting power, $G_p$ and $H_k$ have exact lengths

$$
4+p(m+9),\qquad m+13+p(m+8),\qquad m+k(m+8).
$$

Wrapping a closed operand adds $m+8$. In the waiting power each wrapper also pushes the single occurrence of the waiting variable one binder deeper.

In both parities $H_i C_x=C_{h_i(x)}$ on indices of the input parity, where

$$
h_0(x)=x^n,\qquad h_{i+1}(x)=h_i^{[x]}(n),\qquad \ell(x)=n^{h_x(n)}.
$$

On even inputs $G_i C_x=C_{g_i(x)}$ for $i\ge2$, with $g_2(x)=\ell^{[x/2]}(n)$ and $g_{i+1}(x)=g_i^{[x]}(n)$ by [297](297-fixed.md).

On odd inputs track **two** kinds of weights. Write $G_i C_x=H_{u_i(x)}$ and $G_i H_k=C_{v_i(k)}$ for positive i,k and odd $x\ge n$. Then

$$
\begin{aligned}
u_1(x)&=x, & v_1(k)&=\ell(k),\\
u_{i+1}(x)&=u_i\left((v_i\circ u_i)^{[(x-1)/2]}(n)\right),\\
v_{i+1}(1)&=\ell(u_i(n)),&
v_{i+1}(k+1)&=n^{n^{v_i(k)}} .
\end{aligned}
$$

The middle equation pairs the first $x-1$ swaps in $G_i^{[x]}M$. For the last line use $G_{i+1}H_{k+1}=G_i H_k M M$, including $H_0=M$ at the boundary. In particular $v_i(k)\ge k$ by induction.

### Keeping a margin across resets

We use integer comparison rows at *every* $x\ge n$. The h recurrence extends arithmetically to this domain. As in [297](297-fixed.md), each h row doubles or better, $h_{i+1}(x)\ge h_i^{[2]}(x)$, and $h_{i+2}(x)\ge h_i^{[x]}(x)$. Spend $x-2$ doublings reaching x for the first estimate and use it x times for the second. Hence $h_{2i}\ge F_i$, $h_{2x+1}(n)\ge F_x(F_x(n))\ge A(x)$ and $\ell(x)>2x+1$ by repeated doubling in the level. Thus $\ell^{[2]}(x)>A(x)$.

The same lower rows work for both $g_i$ and $u_i$ on their respective domains. Set
$$
a_2=A,\qquad a_{i+1}(x)=a_i^{[\lfloor(x-1)/2\rfloor]}(n).
$$

At level two there are enough preliminary doublings to reach x before the last two calls to $\ell$. Higher levels follow by induction since $v_i(k)\ge k$ and the final $u_i$ does not decrease its argument. Only the comparison rows need be nondecreasing. To see their strength, put $d=\lfloor(x-1)/2\rfloor$. For $x\ge n\ge17$, $n2^{d-4}\ge x$ and $4d\ge2x-4$. Consequently

$$
a_{i+1}(x)\ge a_i^{[4]}(x),\qquad
a_{i+2}(x)\ge a_i^{[x]}(x).
$$

Indeed $4d-x$ spare doublings suffice to reach x in the second estimate. This proves the required doubling and monotonicity by induction, and $a_{2+2x}\ge F_{\omega+x}$. In particular

$$
a_n(n)\ge 2^{n-2}n>2n+5,\qquad
p\ge2x+5\ \Longrightarrow\ a_p(n)\ge2L(x)+5.
$$

For the implication take $i=2+2x$, so $a_i(n)>x$. The next row allows four calls to $a_i$, enough to reach x, exceed or equal $L(x)$ and double twice.

One round from p therefore gives at least $a_p(n)$ whether we count a completed numerical return or the odd third step $H_{u_p(n)}$. The fourth step can only increase the counted index since $h_k(n)\ge k$. The first two intermediate shapes preserve the size of the last index. This proves the lower B bounds with the stated round counts.

### Pricing the odd swaps

From $h_0(x)\le F_3(x)$ we get $h_i(x)\le F_{i+3}(x)$. Write $N(y)=n^y$. For $k\ge\max(i,n)$,
$$
v_i(k)=N^{[2i-1]}(h_{k-i+1}(n))
\le F_{k+3}^{[2k+1]}(k)
\le F_{k+5}(k)< A^{[2]}(k).
$$

Here $N(y)\le F_3(y)$ for $y\ge n$. Two calls to $F_{k+4}$ more than cover $2k+1$ calls to the preceding row. The exceptional $v_{i+1}(1)$ is never needed for these queries, since $u_i(x)\ge\max(i,n)$ by the lower estimates and $u_1(x)=x$.

Now both $g_i(x)$ and $u_i(x)$ are at most $F_{\omega+i-1}^{[2]}(x)$ for $i\ge2$. At level two even $F_{\omega+1}$ suffices from the bound on $v_1=\ell$. In the induction, each pair of odd swaps costs at most three calls to $F_{\omega+i-1}$, since one call beyond the two for $u_i$ covers $A^{[2]}$. The final unpaired swap adds two, making at most $2x$ calls. The even recursion also uses at most $2x$. Two successor calls suffice.

So a counted round from p costs at most $z=F_{\omega+p-1}^{[3]}(n)$, including a possible final $h_k(n)\le A^{[2]}(k)$. The extra size of any residual shape fits in $32z^2<F_{\omega+p-1}(z)<L(p)$, since $p\ge n\ge17$. Induction from the initial seed n proves the upper B bounds.

## P. A fast odd seed hidden inside a power

Apply [596](596-pairs.md) for totality and the even bounds. On odd n write $q=n^n$, $W=T^{[q]}$ waiting for its argument, $V_i=T^{[i]}W$. Keep the preceding T and H. The second update gives $V_{q-1}^{[n]}W$, with first call $V_{2q-2} M$. The odd swap recurrence for B holds with $V_i$ in place of $G_i$ and just the two new bases

$$
u_1(x)=qx,\qquad v_1(k)=\ell(q+k-1).
$$

Indeed $V_1 C_x=H_{qx}$ and $V_1 H_k=H_{q+k-1} M M$. The boundary at $v_{i+1}(1)$ uses the same $\ell(u_i(n))$ as before. Both new bases dominate the old ones, so the same lower-row proof applies directly. Already the first call gives $H_j$ with $j\ge a_{2q-2}(n)\ge2L(n)+5$. The remaining even count of swaps cannot decrease j. With X this final H, step three constructs a waiting power of $\lambda a b.b\,a\,X$. Each later update only increases its exponent by [596](596-pairs.md). Its normal form contains at least one full X. That proves the odd bound. We next bound the exponent updates.

### Why the later powers cannot buy another full L

In fact on odd n the following is an **eventual** upper bound, with no numerical cutoff claimed.

$$S_P(n)<c(L^{[2]}(n)).$$

First bound j itself. In the new swaps, for $k\ge\max(i,n)$,
$$v_i(k)=N^{[2i-1]}(h_{q+k-i}(n))<A^{[2]}(k).$$
The previous upper proof works with $q+k+5<A(k)$ since $q\le k^k$. In the level-two estimate the extra $u_1(x)=qx$ costs at most one A call, so $u_2(x)$ uses at most $3(x-1)/2+1$ calls, covered by $F_{\omega+1}^{[2]}(x)$. The earlier induction gives $u_i\le F_{\omega+i-1}^{[2]}$ for $i\ge2$. After the first call, each remaining pair maps $k\mapsto u_{q-1}(v_{q-1}(k))$, with k still well above q. Altogether at most $2n$ calls of $F_{\omega+2q-3}$ suffice, giving $j\le F_{\omega+2q-1}(n)$.

What matters is that **after j is fixed, the rest of the computation is primitive recursive relative to A**, uniformly in j. We give an algorithm. In this paragraph X is fixed at $H_j$, and $Y a b=b\,a\,X$. For a positive exponent $t\ge2$ write $U=Y^{[t]}$ waiting and $W_r=Y^{[r]}U$. By [596](596-pairs.md), the next update from U gives the waiting power with exponent $pt$, where

$$C_p=W_{t-1} H_{j-1} M.$$

Let a simple value be a numeral or a waiting power of some $H_l$, $1\le l\le j$. Denote the power of $X=H_j$ of multiplicity s by $B_s$, so $B_1=X$. Applying a simple value to M always gives a numeral. A power of $H_l$ on a numeral iterates $h_l$. A positive $H_l$ on $H_k$ also gives a numeral. Use $H_{l+1}H_{k+1}=H_l H_k M M$, with $M H_k$ a waiting power if $k>0$, then iterate $h_l$ for any further copies. Thus applying a simple value to X gives a simple value.

These arithmetic operations are primitive recursive in A. For clarity, even computing $h_l(x)$ with l variable is allowed. Take $z=A^{[2]}(\max(n,l,x)+4)$, exceeding the answer by the finite-row upper bound. Every intermediate argument and answer is bounded by z because each row is increasing and dominates its argument. A stack evaluator has recursion depth at most $l+1$ and branching at most z, so a primitive recursive bound on the number of nodes suffices.

Fix $0\le k\le j$ and write $D_{r,k}=Y^{[r]}H_k$. First tabulate $D_{r,k} H_l$ for $0\le l\le j$ by increasing r. These are simple values. Row zero uses the preceding arithmetic. For $r>0$ use
$$
D_{r,k}H_l=D_{r-1,k}H_{l-1}M X\quad(l>0),
\qquad D_{r,k}M=D_{r-1,k}^{[n]}X.
$$
For $r=1$ the last iteration is direct. When $k=0$, repeated M multiplies the multiplicity of a waiting power by n. For a positive row d we can always compute $D_{d,k} B_s$ from the preceding row. In
$$B_s D_{d-1,k} X$$
the first pair yields $D_{d-1,k} H_{j-1} M$, a numeral. Each remaining pair takes a numeral $C_y$ to $C_y H_{j-1} M=C_{h_j(y)}$. The final X therefore gives another power $B_{s'}$. This supplies the counted iteration at every subsequent row.

Now tabulate $W_r H_l$ for $r\ge1$ in the same manner. The slight irregularity of the first row is the point of the algorithm.

* For $l>0$, $W_1 H_l=D_{t,l-1} M X$ is simple. In fact it is numerical since $t\ge2$ makes $D_{t,l-1}M$ a power of X. But $W_1 M=D_{nt,j}$, which we keep as a special symbol.
* For $r>1$ and $l>0$, use $W_r H_l=W_{r-1} H_{l-1} M X$. Even the special symbol is covered by the D table.
* For $W_2 M=W_1^{[n]}X$, the first call gives a numeral. From a numeral of index y the next gives $D_{yt,j}$. On this special symbol the next gives $D_{yt+t-1,j} X X$, since $D_{yt,j} U X=U D_{yt-1,j} X X$. The first X gives a power of X and the second a numeral. Hence the odd count n ends at a numeral.
* For $r\ge3$, $W_r M=W_{r-1}^{[n]} X$ uses the power rule above with W replacing D. The initial pair is $W_{r-2} H_{j-1} M$, numerical since $j-1>0$. This computation stays on powers of X.

All table sizes and loop counts here are data. A D table requested by a W calculation can be built afresh by a fixed lower procedure. The initial t is a tower of $2j+2$ copies of n by [596](596-pairs.md). Run the exponent update $n-3$ times and count the waiting power, of length $4+t(|X|+9)$ at its final exponent. This gives the claimed relative primitive recursion.

Any fixed such routine is eventually bounded by $F_{\omega+c}$ on the maximum of its inputs for some fixed finite c. This follows by structural induction starting with A. For composition, a successor row pays for any fixed number of calls on the running maximum. For recursion from a maximum x, at most $x+1$ calls including initialization are paid by two successive applications of a successor row and hence by one more successor. A fixed starting threshold may be incorporated in the running maximum. Therefore, for sufficiently large n,

$$
 S_P(n)\le F_{\omega+c}(j)
 \le F_{\omega+2q}(n)<L(A(n))<L^{[2]}(n).
$$

The middle inequality uses $2q-1\ge c$ and the bound on j. This last phase can make a very large power, but it no longer raises the index of the ordinal hierarchy.

**Consequently P and B exchange the lead at every sufficiently large input.** P wins every even input by the even bounds. B wins every odd input by its unbounded iteration depth there. Even imposing totality and counting every output leaves these two functions incomparable under eventual pointwise dominance.

## Landmarks beyond these three programs

Here are available total witnesses against some familiar benchmarks. Each beats $c(F_\alpha(n))$ eventually **at input n**. The sizes are upper bounds for the minimum lengths. The old numerical censuses cannot rule out shorter witnesses among other shapes.

| Target | Bits | Source and justification |
|---|---:|---|
| $\omega$ | 29 | [H](277-feedback.md) gives a numeral on every positive input and the identity at zero. |
| $\omega^2$ | 41 | [R](167-landmarks.md) clears $F_{\omega^\omega}(n-1)$ and [every fixed polynomial level](172-minimum.md). |
| $\omega^\omega$ | 45 | [Quadratic](173-quadratic.md) uses $n^2$ copies of the operator in R. |
| $\varepsilon_0$ | 61 | [Hydra D](354-launch.md) with the fixed request $B_1$ below. |
| $B_3$ above Bachmann–Howard in the [branch system](352-branches.md) | 61 | The same D with fixed request $B_3$. |
| $\mathcal B=\psi_0(\Omega_\omega)$ in that system | 69 | [Quadratic Q](354-launch.md) supplies the changing request $B_n$. |

~~~text
29 01000110100000010101101101010
41 00010101011000000001010110111011010101010
45 000101010110011000000001010110111011010101010
61 0001010101011000000000010101010110111101111011101101010101010
69 000101010101011001100000000001010101011011110111101110110101010101010
~~~

For the 61-bit assertion, [354](354-launch.md) permits choosing any fixed $i\le n-5$ with argument n. Requesting $B_1$ gives more than $F^B_{B_1}(n)$, where $B_1[n]$ is a tower of $n+1$ copies of $\omega$. Below $\varepsilon_0$ the branch recursion on index-zero trees is exactly [the Cantor recursion](174-third.md), by [360a](360a-shift.md). This beats [the n-copy diagonal](183-copy.md), since a tower of height $n+1$ descends to one of height n by repeatedly following n-branches and predecessors. Indeed $\omega$ descends to 1, and a descent from a to b lifts from $\omega^a$ to $\omega^b$ by following limit steps in the exponent and discarding the surplus copies at each successor exponent by descending the final summands to zero. Each such descent weakly decreases the value at n. The strict comparison comes from the hydra lower bound. Requesting $B_3$ instead uses the index comparison of [354](354-launch.md), with no assertion about numerical hierarchies using different collapsing conventions.

## Replay

Run **python3 -B witnesses655.py** for the BLC and symbolic bounds, then **python3 -B -m unittest test_witnesses655**. The [script](../witnesses655.py) only accepts the three indicated exact sources for its interval rules. [Tests](../test_witnesses655.py) check all eight encodings, small reductions, unshared size formulas, cancellation under an open binder and the phase arithmetic. The new inequalities are handwritten proofs. The earlier Lean results in Lambweh certify the J domain and return machinery, not these new size estimates.

[276]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/276-reversal.md
[277]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/277-champion.md
[278]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
