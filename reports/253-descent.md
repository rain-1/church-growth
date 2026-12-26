# How a tower can supply its own descent

[Eight 42-bit programs](../results/strict42-round4.csv) get positive verdicts from [this pass](../descent_round42.py). Every output on $M=C_n=\lambda f x.f^{[n]}x$ is a literal Church numeral under full β-normalization without η. The program checks zero and one separately. Fix $n\ge2$ and let a numerical letter be any application tree over M. Such a letter has index at least n. Use $I x=x$, $Z=K I$, $K x y=x$, $R a b=b a$, and brackets for composition powers.

## A staircase within a staircase

Use the pure rank from [note 236](236-supply.md), with numerals at height zero and $Q_r(v)b=b^{[r]}v$ one level above v. Positive composition powers retain height. Application satisfies

$$d(A B)\le\max(d(A)-1,d(B)).$$

Take a constructor $H a b=a(Q_r b)b W(b)$ where W is any list of copies of b and numerical letters. The map $H^{[k]}A$ sends every argument of height j to height at most j whenever A itself has that property. Indeed unwinding calls A on a tower of height $j+k$, then supplies groups of maximum heights $j+k-1,\ldots,j$. Each group has a first operand, so the bound drops by one. This covers row 279 with $A=I$ and $r=2$.

Row 178 starts with another **power of a constructor**, $A=J^{[m]}$. This is a different situation. Let $B_s=Q_r^{[s]}b$. The first two operands give $J^{[m]} B_k B_{k-1}$. Unwind J on the second operand. The first call is now $B_k$ on a tower of height $j+k-1+m$. Its output satisfies that same bound. The m following groups finish at $j+k-1$. Any remaining operands of the first outer group have that height bound too. The outer descent then finishes at j. The two constructors and clocks need not agree. At a numerical input j is zero and all leaves are pure. Row 178 uses $H=J$, $m=k=n$, $r=1$.

Two smaller entry rules use the same estimate.

* Row 229 builds n levels with $H a b=C_p b a$ from M and supplies $b=\lambda x.x M$. This appends M exactly p times to the previous level, whose height is $n-1$. Since $p\ge n$ this suffices. The last M is safe.
* Row 299 starts at $\lambda x.x R$ and appends the same numeral $C_p$ at least p times, with at least two extra numerical operands. The first append produces $R^{[p]}$, the second supplies its seed. At least p further letters spend the p levels. The checker verifies the budget by direct occurrence among the clock factors or by $p=n$.

## Three positions at a zero seed

For row 85 let $T_0=K Z$, $T_{i+1}=R T_i$. The program supplies an operator appending $C_p$ exactly h times to $T_h$, with $p=h=n$. The first swap leaves $T_{h-1}$ followed by h copies of $C_p$. The checker allows numerical letters for p and a product of numerical clocks for h, with the two h clocks equal.

For $i\ge2$ two appends to $T_i$ give $T_{i-1}^{[p]}C_p$. The first of those p actions gives $T_{i-2}^{[p]}$. The second gives $T_{i-2}^{[p]}T_{i-2}$. For any $j\ge1$, repeated $T_j$ starting at $T_j$ cycles through Z, I and $T_{j-1}$, since equal towers cancel to $T_0 T_0=Z$. For $j=0$ the result is always Z.

Consequently, when $i\ge3$, the second action gives Z, I or $T_{i-3}$ for $p\equiv1,2,0\bmod3$ respectively. In the last case one more action gives Z since $T_{i-3}T_{i-2}=T_0 T_1=Z$. Thereafter the cycle is $Z,I,T_{i-2}$. Counting to p gives the following table for **two numerical appends**.

| $p\bmod3$ | $i\ge3$ | $i=2$ |
|---|---|---|
| 1 | $T_{i-2}$ | $T_0$ |
| 2 | I | Z |
| 0 | Z | I |

At $i=2$ the first action gives $T_0$, the second Z, the third I. The bottom of the table matters because only one more letter remains.

For residue one the pairs remove two levels each, leaving $T_0 C_p=Z$ or $T_1 C_p C_p=Z$. For residues zero or two and $i\ge3$, at least two further letters remain. They send either Z or I to numerical output. At $i=2$ a failure is possible only for $p\equiv2$. The actual row has $h=3$ in this case, hence $p=3$. For the general rule, if $h=3$ then the input is three and every numerical letter has index divisible by three. Indeed at input two every numerical clock is even and larger inputs already exceed three. At $i=1$ the final two letters always return Z.

## Other final operands

**Row 224.** Start at $K^{[m]}$ and apply $a\mapsto a P a$ at least m times, for numerical P. The first step leaves $K^{[m-1]}P$. At positive depth at least two the next step removes two wrappers. At depth one it fixes $K P$, and a numerical bottom stays numerical. One final numerical operand suffices.

**Row 282.** With $L a b=b a(\lambda c.b c)$ start at I and iterate $a\mapsto a(L a)$. The proof of [note 238](238-columns.md) still works because every actual b in the induction exposes a lambda head. With $U_i=L^{[i]}I$, the two smaller pairs in $U_i U_j=U_j U_{i-1} U_j=U_{i-1} U_j$ give $U_j$. Each $U_i$ fixes every numerical letter by induction from $U_i C_p=U_{i-1}^{[p]} C_p$. Thus each update builds one further level.

**Row 306.** Put $X_j=R^{[j]}M$. After the first numerical operand the term is $X_{n-1}^{[n]}K M M$. The first two copies on K give $X_{n-2}$. For $n=2$ this is M. Otherwise use [the moving-height checker](203-reversal.md) on $X_{n-1}^{[n-2]} X_{n-2}$ followed by M twice. All 335 generated induction rows verify.

At $n\equiv8\bmod12$ use [the strong-count lemma](204-reset.md) separately. The third copy gives $X_{n-2} X_{n-2}=M M$. The remaining $n-3$ copies alternate between a strong numeral and a strong power of $X_{n-2}$, since $n-2$ is a multiple of three and the strong diagonal is numerical there. Thus the odd count leaves that power. The checker verifies the two final appends and all auxiliary rows. The heights used are below $n^n$ as required.

Run `python3 -m unittest test_round4_42` and `python3 census42_round4.py --transfer`. These are handwritten sufficient conditions with computational checks. Other clock relationships can require different terminal cases.
