# 686. Reversing two operands crosses the quadratic ordinal boundary

[The other ordering](684-mixed.md) · [Earlier comparison](685-bands.md) · [Symbolic checks](../reverse686.py) · [Tests](../test_reverse686.py) · [Replay](686-replay.txt)

**40 bits suffice for a total program beating $F_{\omega^2+\omega}$, even on the inputs where the answer is a function.** The source is [40.110713911](../results/size683/open40.csv), one of the two mixed programs in the earlier [numerical queue](../results/round636/remaining.csv).

~~~text
0001011000011000000101011011011110111010
MX = λm.m (λx.x (λa b.b a m x)) m
~~~

Give MX the free Church numeral $N_n=\lambda fz.f^{[n]}z$. Evaluate by full normal-order β reduction under binders without η. Write S for the unshared BLC length of the answer. Use [the standard convention of this notebook](167-landmarks.md#which-fast-growing-hierarchy), with $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and

$$
P_i=F_{\omega\cdot i},\quad P_{i+1}(x)=F_{\omega\cdot i+x}(x),\quad
J(x)=P_x(x)=F_{\omega^2}(x),\quad T(x)=F_{\omega^2+x}(x)=F_{\omega^2+\omega}(x).
$$

**Theorem.** MX normalizes on every input. Its answer is a numeral exactly on multiples of three. With $r=\lfloor n/3\rfloor$, eventually

$$
\boxed{T^{[r-1]}(n)<S(n)<T^{[2r+1]}(n).}
$$

In particular MX eventually beats every fixed iterate of T, and loses to $F_{\omega^2+\omega+1}$. On the numerical progression the same lower estimate holds for the **index**. Compare three programs differing only in the innermost application.

| Body of constructor | Bits | Scale iterated a linear number of times |
|---|---:|---|
| [`b a x m`](684-mixed.md) | 40 | $P_3$ |
| [`b a x x`](685-bands.md) | 39 | $P_4$ |
| `b a m x` | 40 | $T$ |

The interesting change is the position of the moving operand x. With the fixed input last, a numeral y is immediately converted to another numeral, $n^y$. In MX the last argument can be a **waiting power** U. A numeral y applied to U now builds a new instruction of length sy. The instruction can select the height of a new ladder of functions, and the next row can do it again.

## First two updates and the final call

Keep $O=N_n$ fixed and start a round with $V=N_s$, $s\ge n\ge2$. Put

$$
C_X\,a\,b=b\,a\,O\,X,\quad A=C_V,\quad
R_t=\lambda z.A^{[t]}z,\quad U=R_s,\quad B=C_U,
\quad D_j=B^{[j]}O,\quad E_i=A^{[i]}B .
$$

One update is $X\mapsto X C_X$. The first two results are U and $E_s$. The third is

$$
 E_s C_{E_s}= C_{E_s} E_{s-1} O V=O\,E_{s-1}\,O\,E_s\,V .
$$

This avoids the product of adjacent E rows in [the other ordering](684-mixed.md). It suffices to understand E on numerals. Equalities here and below are β conversions. The existence of the stated normal form gives termination by normal order.

The first two results are finite, nested normalizable wrappers with a rigid head of three operands under two and one initial binders respectively. Neither is numerical. With $v=5s+6$, $m=5n+6$, their sizes are $4+s(11+v+m)$ and $15+|U|+m+s(10+v+m)$ as in 684. Reversing the closed operands does not affect the count.

## Four kinds of data

Use N for numerals of index at least n. Besides $R_t$ for $t\ge2$, use
$$
 K_t=A^{[t]}O,\qquad H_t=A^{[t]}V,\qquad W_t=A^{[t]}U.
$$
Write H and W for the positive heights. $H_0=V$, $W_0=U$. A state's weight is its numeral index or its subscript. A numerical map takes N to N. If f is such a map with index action f, then $A f$ is numerical with action
$$
 \Phi f(x)=s^{f^{[x]}(n)}.
$$
Thus K and H are numerical maps starting at $x^n$ and $x^s$. So are the positive W rows, since $W_1N_x=U^{[x]}O\,V=K_{sx}V$, and each higher row applies $\Phi$.

Here are the operations for reading states. We suppress the output indices where the displayed β expression already determines them.

| State Y | $Y\,V$ | $Y\,O\,V$ | $Y\,U$ |
|---|---|---|---|
| $N_y$ | $N_{s^y}$ | N | $R_{sy}$ |
| $R_y$ | $H_y$ | $K_y V$ | $W_y$ |
| $W_y$ | N | N | $W_{s+y-1}O\,V$ |

For the bottom right cell, expose one A in $W_y U=U W_{y-1} O V$. All numerical indices produced by the table are at least n.

## The row invariant

For every $j\ge1$, the following statements hold simultaneously.

1. $D_j$ on N returns R at $j=1$ and W thereafter. On R, W or H it always returns R.
2. $A D_j$ on N returns H. On H it returns N. Consequently $A^{[t]}D_j$ is a numerical map for all $t\ge2$. Call its index action $h_{j,t}$. Also $h_{0,t}$ denotes the K action.

The second assertion follows from the first. On $N_x$, $A D_j$ gives $D_j^{[x]}O\,V$. On $H_t$, $t>0$, it gives
$$
 D_j H_{t-1}\,O\,V\,O\,V ,
$$
which is numerical even at $t=1$. Thus iterating $A D_j$ from O alternates between N and H. A final V reads either. Further rows use $\Phi$.

To prove the first assertion at $j+1$, including the base from $D_0=O$, use the following equations.

* $D_{j+1} R_t=(A^{[t]}D_j)O\,U=R_{s h_{j,t}(n)}$. This is where the restriction $t\ge2$ is needed. All constructed R weights are at least n.
* For $Y=H,W$ and $t\ge1$, $D_{j+1}Y_t=D_j Y_{t-1}\,O\,V\,O\,U$. For $j>0$ the preceding table gives a numeral before the last U, including at the boundary $Y_0=V$ or U. For $j=0$ the prefix $O Y_{t-1}O$ iterates a numerical map from O, except for $W_0=U$, where it gives $K_{sn}$ and the next V reads it.
* $D_{j+1}N_x=D_j^{[x]}O\,U$. For $j=0$ the iteration by O stays numerical, so the final U produces R. For $j\ge1$ a first R stays R and a first W goes to R on the **second** call and stays there. Thus for every $x\ge2$ the final U turns the resulting R into W.


This proves the induction. In particular $E_1 N_x=D_x V$ is numerical since $x\ge2$. All higher $E_i$ are numerical with actions $u_1(x)=\operatorname{index}(D_x V)$ and $u_{i+1}=\Phi u_i$. The exact round result is $N_{b_n(s)}$ with
$$
 z=u_{s-1}^{[n]}(n),\qquad b_n(s)=u_s^{[z]}(s).
$$
All ingredients are finite. Each positive W row has value at least s on any index at least n, by the formula for $W_1$ and the final exponentiation in $\Phi$. Thus $u_1(x)\ge s$ and the same holds for all higher u rows. In particular $b_n(s)\ge s$. At zero MX returns zero, and at one it returns $C_{N_1}$. This proves totality and the numerical progression.

## One more diagonal per D row

For the estimates fix $s\ge n\ge16$. First record a height lemma. Suppose the bottom row f of a ladder updated by $\Phi$ dominates an increasing, at least doubling reference g on $[n,\infty)$. Let $\mathcal I g(x)=g^{[x]}(x)$. Then
$$
 \Phi f\ge g^{[4]},\qquad \Phi^{[2]}f\ge\mathcal I g .
$$
Indeed $x-4$ doublings from n reach x. In the second estimate, $4x-x$ spare doublings suffice. Hence the row $2x+1$ steps above f, evaluated at n, reaches at least $(\mathcal I^{[x]}g)(x)$ for $x\ge n$. In detail, the row at $2x$ dominates $q=\mathcal I^{[x]}g$, with $q(n)\ge2^x n>x$. The next row has enough calls to reach x, then $q(x)$, then double twice. This works from $g=P_i$ for $i\ge1$ and from $g=J$. For $i=0$ start from $F_1$ instead, which gives a stronger bound than starting from successor.

A few elementary weight estimates keep the proof uniform in j.

* On any numerical argument $x\ge n$, K and H at height t return indices at least $\max(2x,2^t n)$. The bases double and the successor uses at least two calls, preserving doubling and gaining at least a factor two at the minimum. The same holds for positive W, starting with $K_{sx}V$.
* Every $D_j$, $j\ge1$, at least doubles the weight on N, R, W, H. Also each $h_{j,2}$ doubles its argument. To verify the simultaneous induction, assume the statements through $j-1$, using K for $j-1=0$. On $R_t$ the multiplier s and the height bound $h_{j-1,t}(n)\ge 2^{t-2}n$ suffice. On $N_x$, x doublings from n suffice, including when $D_0=O$. The final U preserves or increases weight.
* On $Y_t$ for Y equal to H or W, the $t=1$ boundary has weight at least n after the update. For $t>1$ and $j>1$, the previous row gives R of weight at least $2(t-1)$. Applying O and V reads this via K, more than doubling that weight, and the remaining operands preserve the bound. For $j=1$ the first numerical action of $Y_{t-1}$ from O already gives at least $2^{t-1}n$. This proves the two Y cases.
* Now $A D_j$ at least doubles weight on N by the x calls just proved, and on $H_t$ by the same preceding-height argument, using $D_j$ itself. This time the last operand is V. Its x-fold iteration from O followed by V proves doubling for $h_{j,2}$. The final V on H or N never lowers weight. That closes the induction.

Write $B_j(x)$ for the weight of $D_j^{[x]}O$. We claim for $j\ge1$,
$$
 B_j(x)\ge P_j(x),\qquad h_{j,2}(x)\ge P_j(x)\quad(x\ge n).
$$

Assume the h estimate at $j-1$, starting with $h_{0,2}\ge F_1$. **After at most two of the x calls we are in R for good.** Before the last call the weight t is at least $2^{x-1}n\ge2x+3$. The last call therefore uses
$$
 D_j R_t=R_{s h_{j-1,t}(n)} .
$$
The ladder starting at $h_{j-1,2}$ has at least $2x+1$ further steps. The height lemma gives $P_j(x)$. This proves the first inequality.

For the second, look at the x calls of $A D_j$ from O. One of the last two calls starts on a numeral of index $y\ge2^{x-2}n\ge x$, because N and H alternate. This call produces H of weight $B_j(y)\ge P_j(y)$. The remaining operations preserve the weight. This establishes the induction without assuming monotonicity of the actual D actions.

## The E rows take the diagonal of the diagonals

In $E_1N_x=D_x V$ the W weight is exactly $B_{x-1}(n)$ before the final V. Thus
$$
 u_1(x)\ge P_{x-1}(n)\ge 2^{x-1}n .
$$
The second inequality uses $P_{i+1}(n)\ge 2P_i(n)$ from $i\ge1$, with $P_1(n)\ge2n$. In the x calls of $u_1$ from n forming $u_2(x)$, the last call starts at some $y\ge x+2$. Consequently
$$
 u_2(x)\ge P_{y-1}(n)\ge P_{x+1}(n)\ge P_x(P_x(n))\ge P_x(x)=J(x).
$$
Here $P_x(n)\ge x$. This is where a **variable** coefficient of ω becomes $\omega^2$.

Now the u ladder starts at $u_2\ge J$. Its height is the current seed s. Since $z\ge1$, the round result contains at least one $u_s$ call from s. Applying the height lemma at this starting point gives
$$
 s\ge2x+3,\quad x\ge n\quad\Longrightarrow\quad b_n(s)\ge 2T(x)+3 .
$$
The two spare doublings give the margin. Starting the last row at s instead of n only gives more calls in its defining formula, each at least doubling. Also $b_n(n)>2n+3$. So one initial round establishes the margin and every subsequent round pays for a full T call. The same comparison holds for the residual shapes since they contain the seed. This proves the strict lower bound.

## An upper bound with a fixed factor of slack

Here are details to prevent one possible overestimate, charging a new diagonal for every repetition of an instruction. Work with a cap $X\ge s$ covering the explicit numerical arguments and weights. In a fixed expression built from elementary arithmetic, subroutine calls and ordinary loops counted by previously computed integers, a bound $F_{\alpha+c}$ on the subroutines costs at most $F_{\alpha+c+C}$ on the whole expression. C depends only on the expression. Use rows at least $F_4$. Each composition is covered by a successor, since it can perform two calls. For a loop enlarge the current cap to include its computed count, then the successor can pay for the body that many times. This proves the rule inductively.

Constructing a new function by $\Phi$ costs a fixed number of successor rows **per level**. Thus a ladder of height $t\le X$ starting with a fixed bound $F_{\alpha+c}$ is bounded at X by $F_{\alpha+c+C(t+1)}(X)$. For $\alpha=\omega k$, two calls of $P_{k+1}$ suffice uniformly on a tail for fixed c and C. The first call exceeds the finite offset and X, and the second chooses a row at least that high. The same reasoning works from $\alpha=\omega^2$ with T. For a computed height beyond X, first include it in the cap.

1. K and H cost two $P_1$ calls. The base for W uses one variable-height K evaluation with height $sx$, and higher W rows form another ladder. Thus all the fixed readouts are bounded by some fixed $P_c$, enlarging c to pay for the arithmetic.
2. Suppose the four actions of $D_{j-1}$ and $h_{j-1,2}$ cost at most $P_k$ on the cap. The R clause constructs one ladder of variable height t. The N clause iterates the previous action a computed number of times, without changing its row. The W and H clauses make a single previous-row call and fixed readouts. Finally $h_{j,2}$ is an ordinary loop of ordinary loops using the new D actions and those readouts. A **constant** number of increases of k therefore covers this whole step, independent of j. Including $D_0$ and the exceptional base readouts yields $P_{C(j+1)}$ for some fixed C.
3. For $u_1(x)$ the coefficient $C(x+1)$ is below $J(X)$ on a tail. Hence two J calls suffice, since $J(J(X))=P_{J(X)}(J(X))$. The remaining u ladder to s, the loop computing z and the final z calls are bounded together by $F_{\omega^2+C'(s+1)}(s)$ for fixed $C'$. Thus $b_n(s)<T^{[2]}(s)$ uniformly on a tail.

After r rounds one more T call covers the quadratic printing cost. This proves the theorem since $2r+1<n$ eventually.

## What changes in the old race?

The [36-bit census](606-census.md#minimum-lengths) gave **37–41 bits** for a total program beating T by running numerical record. MX reduces this to **37–40**. At cutoff N use the last multiple of three $n\ge N-2$. Its returned index exceeds $T^{[r-1]}(n)$, enough for $T(N)$ and indeed any fixed number of T calls at N. This does not improve the strict column since MX misses two progressions. It also does not establish a minimum for the whole-size race, which permits finitely many failures.

[The recognizer](../reverse686.py) permits any nonempty product of input-tree clocks above the same step and any input-tree seed as in [685](685-bands.md). At $n\ge2$ replace r by one third of the product rounded down, and n in the starting arguments of the two bounds by the seed index v. The lower proof starts with $b_n(v)>2v+3$ by the same doubling estimate. At zero the trees yield I or zero and at one they yield one, so at most one update is needed. The fixed source above uses the original n for both roles.

The proof is handwritten. Run `python3 -B reverse686.py` for the open β identities and a finite check of the column transitions. The tests also compare residual sizes to direct normalization. These checks do not evaluate even one enormous full round or verify the unbounded inductions in Lean.
