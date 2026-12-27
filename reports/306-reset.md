# 306. Four extra bits, five ways to spend them

The [33-bit reset](278-reset.md) scores every sixth input. How much does it help to spend four more bits on a larger seed? At cutoffs divisible by six, more than applying the result to one further argument. Two inputs later the answer reverses, **forever**. Spending those same bits on the **clock** beats both choices and crosses a new ordinal threshold.

Let $M=C_n=\lambda f x.f^{[n]}x$, $T_X a b=b\,a\,X$, $S X=X T_X$, $K x y=x$. Use full normal-order β-normalization without η, scoring only literal Church numerals by their index. $R(N)$ is the largest score at an input through N, starting at $-1$. The last column gives the eventual successful residues of the **input** modulo six. Ranks start at zero within a size.

| Name | Bits | Rank or source | Body under $\lambda m$ | Hits |
|---|---:|---|---|---|
| D | 33 | [source](278-reset.md) | $m\,S\,m$ | 0 |
| Delay | 36 | 8556106 | $m\,S\,(K m)$ | 4 |
| Outer | 37 | 12039625 | $m\,(m\,S\,m)$ | 0 |
| Seed | 37 | 15487316 | $m\,S\,(m\,m)$ | 0 |
| Square | 37 | 17285822 | $m\,(m\,S)\,m$ | 0 |
| Clock | 37 | 17419800 | $(m\,m)\,S\,m$ | 0 |
| Probe | 37 | 17785364 | $m\,S\,m\,m$ | 0, 2 |

Here $K m$ in Delay is written directly as $\lambda a.m$. Every one fails to normalize on all sufficiently large odd inputs. Outer has a first lambda there, while the other six fail even at weak head. On even inputs in the tail all normalize.

**Theorem.** For all sufficiently large cutoffs N the order of the seven running records, largest first, is

| $N\bmod6$ | Order |
|---|---|
| 0, 1 | Clock > Square > Seed > Probe > Outer > D > Delay |
| 2, 3 | Clock > Square > Probe > Seed > Outer > D > Delay |
| 4, 5 | Clock > Square > Delay > Probe > Seed > Outer > D |

In [our hierarchy](167-landmarks.md), put $T=F_{\omega^2+\omega}$, $G=F_{\omega^2+\omega+1}$, so $G(x)=T^{[x]}(x)$. Then

$$
T^{[\lfloor N/6\rfloor]}(N)<R_D(N)<G(N)\qquad (N\ge6).
$$

Clock and Square both eventually beat G and lose to $G^{[2]}$. The other five eventually lose to G. We make **no** claim that these are the fastest programs of their sizes.

## One reset, exactly

From a seed $M=C_s$ let $X_i=S^{[i]} M$. By [note 139](139-odd.md), $X_3$ diverges at weak head when s is odd and at least three. When s is even and at least six it is a new even numeral $C_{b(s)}$. Later steps demand the old state. The first and second intermediate states are normalizable misses. A fixed outer clock can run this three-step block many times with a changing seed.

We need the size of **one** block as a function of its own seed. Here are all the scalar recurrences. The β identities are derived in [note 278](278-reset.md). Set $A=T_M$, $U=A^{[s]}$, $B=T_U$, $E_t=A^{[t]}B$, $D_j=B^{[j]}M$, $R_x=A^{[x]}$. Here $R_x$ in the calculation denotes a power, distinct from a running score. Write $K_s g(x)=g^{[x]}(s)$. For even weights $x\ge6$, $D_j$ at $j\ge1$ changes $C_x$ to $R_{r_j(x)}$ and $R_x$ to $C_{d_j(x)}$. The index of $(A^{[t]}D_j)C_x$ is $h_{j,t}(x)$ for $j=0$ or $t\ge1$. Thus

$$
\begin{aligned}
h_{0,0}(x)&=x^s,& h_{j,t+1}&=K_s h_{j,t},\\
r_1(x)&=s\cdot s^x,& d_{j+1}(x)&=h_{j,x+s-1}(s) \quad(j\ge0),\\
r_{j+1}(x)&=(r_j\circ d_j)^{[x/2]}(s),&
h_{j,1}(x)&=(d_j\circ r_j)^{[x/2]}(s)\quad(j\ge1).
\end{aligned}
$$

The last line starts in opposite classes, so the two compositions are reversed. Two $E_1$ calls on $C_x$ produce index v, and $E_t C_x$ has index $e_t(x)$ for $t\ge2$ according to

$$
v(x)=s^{h_{x-1,2s-1}(s)},\qquad e_2(x)=v^{[x/2]}(s),\qquad e_{t+1}=K_s e_t.
$$

To finish the block, compute

$$
\begin{aligned}
y&=e_s(s), & a&=v^{[s/2-1]}(y), & r&=r_a(s),\\
z&=(x\mapsto s^x)^{[2s-6]}(h_{0,r}(s)),&
b(s)&=e_{s-1}^{[s-1]}(z).
\end{aligned}
$$

Indeed $X_3=E_{s-1}^{[s]}X_2$ and $E_{s-1} X_2=E_1^{[s]} U$ followed by $2s-3$ operands M. The first $E_1$ on U yields $E_s M$. Of the remaining $s-1$ calls all but one come in pairs. The last leaves $D_a$. Its first three operands give $R_r$, then $A^{[r]}M$, then $C_{h_{0,r}(s)}$. Every further operand M raises s to the previous index. This accounts for every call before the last $s-1$ outer iterations.

## The new upper bound

Set $Jg(x)=g^{[x]}(x)$, $P_j=F_{\omega\cdot j}$, $Q=F_{\omega^2}$. Then $P_{j+1}(x)=(J^{[x]}P_j)(x)$, $Q(x)=P_x(x)$, $T(x)=(J^{[x]}Q)(x)$. Use increasing functions and weights $x\ge s$. If $g\le f$ then $K_s g\le Jf$ on this range. For $k\ge1$,

$$
(J^{[2x]}P_k)(x)\le P_{k+1}^{[2]}(x)\le P_{k+2}(x).
$$

The second call starts above $2x$, so its diagonal alone has enough levels. All the finite and diagonal rows used as upper bounds increase with their level and argument by the iteration definitions.

Induct on j. Each half-swap $r_j,d_j$ is at most $P_{2j+1}$ for $j\ge1$, and $h_{j,t}\le J^{[t]}P_{2j+1}$ throughout its defined range. Indeed $x^s$ and $s^{x+1}$ are below $P_1(x)$ for $x\ge s\ge6$ (already $F_3$ suffices). The h ladder starts from the power at zero, or at positive j uses x half-swaps for $h_{j,1}$. Its successor uses $K_s$. With $k=2j+1$, $d_{j+1}(x)$ uses at most $2x$ levels, bounded by $P_{k+2}(x)$ as above. The other half uses only x swaps at the preceding level, or the explicit $r_1$. This proves the joint induction.

In v use $j=x-1$ and at most $2x$ levels, then a single exponentiation. Thus
$$
v(x)\le P_{2x+2}(x)\le Q^{[2]}(x),\qquad
e_t(x)\le(J^{[t-1]}Q)(x).
$$
For the first bound $P_{2x+1}$ pays for the ladder, and a second call pays for exponentiation. For the second, $x/2$ double calls cost at most $JQ$ before the $K_s$ steps.

Put $H=J^{[s-2]}Q$. We have $y\le JH(s)$. From y to a costs at most $s-2$ calls of Q. Then $r\le P_{2a+1}(a)\le Q^{[2]}(a)$ by monotonicity of the **majorant**, and $h_{0,r}(s)\le P_2(r)\le Q(r)$. Each remaining exponentiation costs one call. Thus $z\le Q^{[3s+3]}(y)\le (J^{[2]}Q)(y)\le H(y)$, since $JQ(y)>3s+3$. The final $s-1$ steps each cost H. Consequently
$$b(s)\le JH(y)\le (JH)^{[2]}(s)<T(s).$$
The last inequality spends s iterations of $JH$ in T, more than the two required.

Conversely [note 278](278-reset.md) gives $b(s)\ge8s$ and $b(s)\ge (J^{[k]}Q)(s)$ for $2k\le s-3$. Therefore **two** resets pay for a full diagonal even across five missed inputs,
$$b^{[2]}(s)>T(s+5),$$
by taking $k=s+5$ at the second reset. At $n=6\lfloor N/6\rfloor\ge6$ there are $n/6$ pairs. The first pays for the gap and the rest dominate T one at a time. For the upper bound each hit uses at most $N/3$ calls of T starting at most at N. This proves the squeeze on D.

## The seed comparison needs more than an ordinal bound

All the scalar maps above increase strictly in their even argument $x\ge6$ and are nondecreasing with the even seed $s\ge6$. For this paragraph allow $x<s$ as in the two-class calculation of [note 139](139-odd.md). Here are details to justify the variable indices.

* Start with $h_{0,0}$, $r_1$. Both at least double. If f increases and doubles, $K_s f(x)\ge f^{[2]}(x)$ since $x-2$ doublings reach x. Thus the h ladder grows strictly in its second subscript and at least doubles at each rise. This gives strict increase in x and at least doubling of x for $d_{j+1}(x)$ from the ladder at j. In particular $h_{j,x+s-1}(s)\ge 2^{x+s-2}s$. The other two recursions iterate a composition of two doublings $x/2$ times. They also increase and double, and all these operations preserve monotonicity in s.
* For monotonicity in j, $d_1(y)\ge h_{0,0}^{[y]}(s)\ge h_{0,0}^{[2]}(y)$, by the rise of the ladder. Thus $d_1\circ r_1>h_{0,0}^{[2]}$, so $h_{1,1}>h_{0,1}$. Also $r_2(x)>r_1(x)$ since the first $x/2-1$ iterations reach x. The inequality for h propagates up the ladder and gives $d_2>d_1$. The two composition recursions propagate both strict inequalities at each higher j.
* Consequently $h_{x-1,2s-1}(s)\ge x$ even when $x>s$, by at least unit growth with j. Hence $v(x)\ge s^x$. This gives the same increase and doubling for $e_2(x)$, since $x/2-1$ doublings from six reach x. Every larger e also satisfies $e_t(x)\ge s^x$. The argument in x for v uses the strict increase with j just proved.

Now compare b at even $t\ge s+2$. Each intermediate in its formula is nondecreasing with the seed, including the count of extra exponentiations. In the last line the larger seed gets at least two extra iterations. Therefore
$$
b(t)>t^{b(s)}.
$$
This makes it possible to distinguish two answers with the same ordinal estimate. In particular, if $v>u$ are even and at least six, one more reset gives $b(v)>2b(u)+6$.

## An automatic order on an infinite family

Allow any application trees $Q_i$ and V with all leaves m. Use at least one $Q_i$ and form
$$
\lambda m.\big(Q_1(Q_2(\cdots(Q_d S)\cdots))\big)\, V .
$$
Each tree denotes a numeral for $n\ge2$ by $C_u C_v=C_{v^u}$. Let $h(n)=\prod_i q_i(n)$ be the product of the count indices and $s(n)$ the seed index. The body is $S^{[h]} C_s$. For example $m(m S)$ has count $n^2$, whereas $(m m)S$ has count $n^n$. All these indices preserve parity and divisibility by three. Therefore the only hits on the tail are multiples of six and their exact scores are
$
b^{[h(n)/3]}(s(n)).
$$

Order these programs **lexicographically by count, then by seed**. The expressions for each field are monomials in n with nonnegative hereditary polynomial exponents. Multiplication adds exponents, and raising a monomial to a tree index multiplies the exponent by that index. Compare sums by the sign of the largest differing monomial, recursively on exponent depth as in [note 42](42-tree-clocks.md). Distinct monomials eventually differ by a factor at least n, by integrality of their ordered exponents. Thus a larger clock eventually gives at least one whole extra reset. That reset suffices to beat any fixed rival seed by the lower bound on b and primitive recursiveness of the seed. At equal count use strict monotonicity of b. Equality gives identical scores on the entire common tail. All hits increase and are unbounded, so finite prefixes do not affect the eventual comparison.

The minimum clock is n. Every other clock is at least $n^2$. At the last multiple of six $n\le N$ the latter gives $h(n)/6>N$ reset pairs eventually. Each pair pays for T including the initial gap. Thus the record beats $G(N)$. Conversely $G(N)$ eventually exceeds **both** the primitive recursive count and seed at N. One further G therefore exceeds all the hits through N by $b<T$. For the linear clock even $T(N)$ already pays for the starting seed, and there are at most $N/3$ calls of b, so G is a strict upper bound.

## Three extensions outside that family

Write $n=6j$ for the last multiple of six and $u=b^{[2j]}(n)$. All comparisons here are on a sufficiently late tail.

**Outer.** On a hit this gives $u^n$. At the other even inputs the inner value is a power of A or an $E_s$ from the current seed. Iterating the former just multiplies its exponent. Iterating the latter on a variable appends argument pairs behind that variable. Neither form is numerical. On odd inputs the outer numeral leaves a lambda whose body demands a divergent head. At a hit $u^n<n^u$ since $u>n\ge6$ and $\log x/x$ decreases there.

**Probe.** [Note 278](278-reset.md) supplies the profile. At n the index is $n^u$. At $n+2$ it is $e_s(n+2)$ for seed $s=b^{[2j]}(n+2)$, because two spare steps give $E_s$. This second answer is at most $e_s(s)=y\le b(s)$ by the exact formula. All previous second answers through $n-4$ are consequently below u. Thus from n to $n+1$ the current record is $n^u$.

Compare with any non-leaf seed $V(n)$ at linear clock. At n its result $b^{[2j]}(V(n))$ beats $n^u$ by the seed inequality on the last reset. But put $t=b^{[2j-1]}(V(n))$. We have $s>2t+6$ since $b(n+2)$ eventually exceeds $2V(n)+6$ and the separation persists. At the next hit
$$
e_s(n+2)\ge e_{s-1}(s)\ge (J^{[t]}Q)(s)>T(t)>b(t).
$$
The second inequality is [the fixed-seed estimate](278-reset.md) with $2t\le s-3$. Hence Probe takes the lead over Seed from residue two through five.

**Delay.** The first update discards the wrapper, leaving $C_n$ for $n-1$ updates. On even inputs this finishes exactly at residue four. Until $n+3$ its previous record is $b^{[2j-1]}(n-2)<u$. At $n+4$ it is $b^{[2j+1]}(n+4)$. This beats even the upper bound $b(s)$ for Probe, and any linear-clock tree seed because $b(n+4)>V(n)$ eventually.

These three records are all below G eventually. They take at most $N/3+1$ resets from any input up to N, counting one extra for the bound on Probe. For $n^u$ use $b(u)\ge u^u$ from the last e iteration. The superlinear clocks therefore beat all three. This proves the table, and the same comparison procedure covers the infinite family together with the three extensions.

## Replay

Run `python3 reset37.py` for the seven BLC sources and their comparison matrix. Each entry gives the six eventual signs of the row relative to the column, beginning at cutoff residue zero. Supply two or more BLC strings for custom comparisons. A question mark means no theorem matched. Run `python3 -m unittest test_reset37` to check source ranks, the open β identities, arithmetic budgets and comparator, including unrecognized near misses. The growth inequalities are handwritten proofs. The checker never materializes b.
