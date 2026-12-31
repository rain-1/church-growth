# 616. The diagonal is erased three times, then demanded forever

For five [37-bit challengers](../results/round614/open37.csv) the source is $(\lambda x.x x)H$. The calculation starts by duplicating H and supplying $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_t$ scores t. Take the largest score through cutoff N starting at $-1$.

Write $K a b=a$, $Z=K M$, $Q=M M=C_q$ where $q=n^n$. In the source syntax each $K y$ is a direct abstraction $\lambda z.y$. The table holds for $n\ge5$. Each running record is eventually below $L=F_{\omega\cdot 2}$ in [our convention](167-landmarks.md).

| Rank | Body of $H x y$ | Tail result |
|---:|---|---|
| 18673874 | $y x(y y)(K x)$ | Diverges before weak head |
| 18674267 | $y(y x x)(K y)$ | Diverges before weak head |
| 18676176 | $y(y x)(K y)x$ | Returns $K H$, a miss |
| 18672417 | $x(y x)(y(K y))$ | Odd inputs return Z, even inputs diverge before weak head |
| 18675806 | $y(y x(K y))x$ | Even inputs return M, odd inputs normalize and miss |

Here is a common proof technique. Introduce $X_i=H^{[i]} X_0$ with a section-specific seed. Call an operator strict if obtaining a weak head requires its argument to have one. After a head contraction, any sequence of forward β reductions followed by selecting a demanded subcall strictly decreases a putative finite head cost by the [spine lemma](115-spine.md). Thus returning to a **demanded** call excludes convergence. A return inside an erased operand is harmless.

## A delayed diagonal

For **18673874** put $J=H H$, $X_0=Q$. We have

$$X_{i+1}b=b X_i(b b)(K X_i),\qquad X_{i+1}(K b)=b b(K X_i).$$

All positive levels are strict. The initial calculation gives

$$J M=X_n(K H)=J(K X_{n-1})=X_{n-1} X_{n-1}(K H).$$

Put $D_i=X_i X_i$ and $U_i=X_i X_{i-1}$ for positive i. The two equations are

$$U_i=D_{i-1} D_{i-1}(K X_{i-1}),\qquad D_i=U_i D_i(K X_{i-1}).$$

Clearly a strict $U_i$ would suffice for divergence. But the first three are constant functions.

| i | $U_i$ | $D_i$ |
|---:|---|---|
| 1 | $K Q$ | $K Q$ |
| 2 | $K X_1$ | Q |
| 3 | $K X_2$ | $K X_1$ |
| 4 | $X_1$ | Diverges |

Indeed $D_0=Q Q$ is numerical, and positive iteration fixes constant functions. Therefore $D_1=Q(K Q)=K Q$. Then $D_2=X_1(K X_1)=D_1(K Q)=Q$ and $D_3=X_2(K X_2)=D_2(K X_1)=K X_1$. Finally $U_4=X_1(K X_3)=D_3(K Q)=X_1$. This forces the renewed $D_4$. Each $U_{i+1}$ requires $D_i$, so all later diagonals fail too. The first three appearances of a self-call were real but all were erased.

## A collision of any two positive levels

For **18674267** put $X_0=H$, $U=H(K^2 H)$. We have

$$X_{i+1}b=b(b X_i X_i)(K b),\qquad (H a)(K b)=b(K^2 b),\qquad (H a)(K^2 b)=b.$$

Every $H a$ is strict and $(H a)H=U$ for any a. Now $U U=U(U(K^2 H)(K^2 H))(K U)=U U(K U)$, a head return. For positive i, $X_i U$ requires $U X_{i-1}$. At $i=1$ the expanded call $X_1 U=U(U H H)(K U)$ needs $U U$. At larger i, $U X_{i-1}$ demands $X_{i-1} U$ since $X_{i-1}(K^2 H)(K^2 H)=U$.

Consequently $X_i X_j$ diverges for every positive pair. It demands $X_j X_{i-1}$ when $i>1$, and at one it needs $X_j U$ since $X_j H H=U$. Finally $H H M=X_n^{[n]}Z$. The first two calls give $K^2 M$ and M. The third gives

$$X_n M=(X_{n-1}^{[n]} X_{n-1})^{[n]}Z.$$

Indeed $X_n M=M(M X_{n-1} X_{n-1}) Z$. This demands the divergent diagonal. Three steps suffice here.

## A constant product table

For **18676176** use $X_0=Z$. The answer is $H H M=M(M H)Z H=X_{n^2} H$. We have

$$X_{i+1}b=b(b X_i)(K b)X_i,\qquad X_{i+1}Z=M(K^2M)X_i=Z.$$

For every positive i,j, $X_i X_j=Z$. Indeed $X_j X_{i-1}=Z$ by induction on the sum or the base calculation at Z. This leaves $X_j Z(K X_j)X_{i-1}=Z$. With $U=H(K^2 H)$ we now have

$$X_i(K^2 H)=X_i,\qquad U X_i=X_i X_i(K X_i)(K^2 H)=K^2 H.$$

Thus $X_i H=H X_i(K H) X_{i-1}=U X_i X_{i-1}=K H$.

## An odd orbit can erase a loop

For **18672417** take $X_0=M$. Starting with $H H M=H(M H) Z$ gives $X_n M$, where

$$X_{i+1}b=X_i(b X_i)(b(K b)).$$

All levels from one are strict. $X_1 b=M(b M)(b(K b))$ has that property by positive iteration, and it propagates to all higher levels. Write $P_i=\lambda z.X_i^{[n]}z$. Then $X_{i+1} M=X_i P_i Z$. For any positive numeral N the first operator gives $X_1 N=K N$ and $X_1(K N)=M N N$, again numerical.

**Even case.** $P_1 M$ is numerical. Therefore $X_1 P_1=M(P_1 M)(P_1(K P_1))$ demands $X_1(K P_1)=M P_1 P_1$, which demands $X_1 P_1$ again. This proves divergence of $X_2 M$.

We have $X_1 M=Z$ and $X_1 X_1=M Z(X_1(K X_1))=M$. Thus $X_2 X_1=X_2 X_2=M$ by applying $X_1 M=Z$ in the two products in order. So $X_3 M$ demands $P_2 X_1$, which requires $X_2 M$. Also $X_3 X_2$ demands $X_2 M$. Now each $X_i X_{i-1}$ above three demands $X_{i-1} X_{i-1}$ and hence $X_{i-1} X_{i-2}$. Every $X_{i+1} M$ for $i\ge3$ requires $P_i X_{i-1}$, completing the proof.

**Odd case.** Every $X_i M=Z$ at positive height. Every product of positive levels equals M. To prove both, first observe $P_1 M=K N$ for a positive numeral N. Hence $X_1 P_1=N$ by erasure and $X_2 M=N Z=Z$. At each height d once the single M calls are known, products through d follow by induction on the sum. The first row uses $X_j M=Z$, giving $X_1 X_j=M$. For $i>1$, $X_j X_{i-1}=M$ so $X_i X_j=Z(X_j(K X_j))=M$. Also $X_i Z=X_{i-1} M M=M$ for $i\ge2$. Therefore $P_d X_{d-1}=M$ for $d\ge2$ by the product law followed by an even number of swaps of M and Z. It follows that $X_d P_d=X_{d-1} M(P_d(K P_d))=M$ and $X_{d+1} M=M Z=Z$.

## A long power forgets which parity supplied its argument

For **18675806** set $X_0=Z$. The answer is $M(M H Z) H=X_n^{[n]} H$ and

$$X_{i+1}b=b(b X_i(K b))X_i,\qquad X_{i+1}(K b)=b X_i.$$

Let $P_i^d$ mean a positive composition power of $X_i$ of count d, awaiting an argument. Thus $P_0^d=Z$. Write $P_i=P_i^n$. In the table $d\ge4$ and i,j are positive.

| Second operand | $X_i$ odd i | $X_i$ even i |
|---|---|---|
| Z | $P_{i-1}$ | $P_{i-1}$ |
| M | $P_{i-1}^q$ | M |
| $X_j$, odd j | M | M |
| $X_j$, even j | $P_{j-2}$ | $P_{i-1}$ |
| $P_j^d$, odd j | M | M |
| $P_j^d$, even j | $P_{i-1}$ | $P_{i-1}$ |

In particular for **positive even** j a long power $P_j^d$ gives M on any single level (including Z), long power or M. Indeed on Z, an even level, or an even power its first step gives an odd power, followed by M. On an odd level or odd power it goes straight to M. For **odd** j the corresponding long power always gives $P_{j-1}$ on the same inputs. Its first call gives M or a power of an even level, allowing Z as a power of level zero. Its next calls give $P_{j-1}^q$ then $P_{j-1}$, or $P_{j-1}$ directly. This proves these iteration consequences whenever the needed single calls are available.

### Proof of the table

Build up through maximum level h. At each height first evaluate $X_h$ at Z and M. Then evaluate $X_h$ on all single levels and powers below h. Finally take the right level to be h with any left level through h. In the last two passes handle powers before single levels within each pass. This order keeps the iteration consequences above available as needed.

For $X_i Z=M X_{i-1}=P_{i-1}$ use just the wrapper identity. At one $X_1 M=M M Z=Z$. Otherwise

$$X_i M=M(P_{i-1} Z) X_{i-1}.$$

At odd i the power acting on Z gives M, proving the formula. At even i it gives $P_{i-2}$, so $M P_{i-2}$ applied to the odd level $X_{i-1}$ gives M, also when the power is Z.

For the remaining calls put $a=X_{i-1}$. On an operand Y at height j we need

$$X_i Y=Y(Y a(K Y))a.$$

The product $X_j a$ is already known, either at a lower maximum or by the first pass with top operator and lower argument. So are the repetitions giving $P_j^d a$, since after the first call all intermediate levels are strictly below the current maximum.

**Long power on the right.** Let $Y=P_j^d$. At even j, $Y a=M$. Then $Y(K Y)=M$ since its first call gives $Y X_{j-1}=M$ and further calls preserve M. Thus the product is $M a=P_{i-1}$.

At odd j, $Y a=P_{j-1}$. We claim $P_{j-1}(K Y)=M$. At $j=1$ this is immediate. Otherwise the first step gives $Y X_{j-2}=P_{j-1}$, followed by $P_{j-2}$ and M by the lower rows at the even operator $X_{j-1}$. It follows that $X_i Y=Y M a=P_{j-1}a=M$.

**Single level on the right.** Let $Y=X_j$. For even i, $Y a=M$ since a has odd positive height. Hence $X_i Y=(Y X_{j-1})a$. At even j the first factor is M, yielding $P_{i-1}$. At odd j it is Z or a long power of an even level, yielding M.

Suppose i is odd. At even j we have $Y a=P_{j-1}$ whether a is Z or a positive even level. The first call of $P_{j-1}(K Y)$ gives $Y X_{j-2}=P_{j-1}$. The remaining $n-1\ge4$ calls at odd level $j-1$ give $P_{j-2}$. Now $Y P_{j-2}=P_{j-1}$ and $P_{j-1}a=P_{j-2}$, as required.

At odd j the factor $Y a$ is $P_{j-1}$ if $a=Z$ and otherwise $P_{i-3}$. Both are even-level powers. Acting on $K Y$ each gives M since the first step either uses Z or applies Y to an odd level, and the remaining even-level steps preserve M. Thus $X_i Y=Y M a=P_{j-1}^q a=M$.

Every call in this induction on a lower right level has its left level at most h. When using top operator $X_h$ on a **lower** right level in the first pass, the additional calls in the argument involve only levels below h. This completes the table.

### Reading out the result

For $i\ge2$,

$$X_i H=H X_i X_{i-1}=X_{i+1} X_{i-1}.$$

At even i the table gives M, fixed by $X_i$. At odd i we get $P_i$, then M, $P_{i-1}^q$, $P_{i-1}$, and the last value is fixed. For $i=n\ge5$ this proves the claimed split. Each positive level is normalizable, as its application to a fresh variable has variable head and normalizing children. The same holds for positive powers of those levels by repeated substitution on a neutral argument. Their one leading binder rules out a Church numeral.

## Checks and boundaries

Run **python3 -B fixed616.py**. The [checker](../fixed616.py) rebuilds the five sources, compares them with the saved BLC and unranker, tests finite reductions, and checks all product rows for 18675806 on levels one through twelve with six choices of n, using a lazy evaluator for the displayed application law. Its repeated powers stop only at an actual fixed point or the specified repetition count. The infinite inductions remain handwritten.

The recognizer allows either a duplicator on H or a direct self-pair. The numerical input can be replaced by any nonempty application tree of the input. On a tail the resulting index s is at least n and primitive recursive by $C_a C_b=C_{b^a}$. The upper bound on a successful score on this tail is simply s. The two sources with eventual weak-head divergence at every input can additionally take any trailing operands. The bound is eventual since a finite prefix contributes at most a constant to the running record. No verdict is inferred from exhausted resources.
