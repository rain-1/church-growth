# Which odd states can climb?

Row 38 at 42 bits asks about $P(M)=(X_n M)((M X_n)M)$ with $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$ and $X_{h+1}b=(b X_h)((X_h b)X_h)$. Brackets denote composition powers. Use full β-normalization without η, with literal Church numerals as the target. [The normalization proof](239-feedback.md) handles every input, and zero and one pass the strict test directly. Here $n\ge2$.

[The neighbour condition](241-neighbours.md) would settle strictness. This note gives a different automatic checker for that condition at finite heights, plus a restriction on all upward moves in the associated dynamics. Its first observation is that two height parities need only **one** dynamical system. All the remaining cases reduce to Boolean tests and calls on that system.

## Two types of information

Write $B_i=X_{2i}$ and $A_i=X_{2i+1}$. A block at index i means a composition power of that letter, with the convention that $B_0$ represents the numerical class. Let flags $p,q$ range over 1 and L. The first means one copy and L means any count at least n with n's parity. A numeral has index at least n with n's parity. All heights are at most a bound $H\le n$. Every application gives a long result. The following laws use the simultaneous induction of [note 241](241-neighbours.md). The [reduced evaluator](../band42.py) advances the induction itself.

Only two tables are memoized.

* $E_q(i,j)$ is true if $B_i(B_j^{[q]})$ is numerical.
* $F_{pq}(i,j)$ is the index of the odd result $B_i^{[p]}(A_j^{[q]})$. Its actual height is $2F_{pq}(i,j)+1$.

The notation for long powers requires the same answer for all represented counts. The orbit checker declines unless it can justify this. Put $R_q(i,j)$ true when **both** $B_i(B_j^{[q]})$ and $B_j^{[q]}B_i$ are numerical. Write $R=R_1$, the symmetric relation on indices. Thus

$$R(i,j)=E_1(i,j)\land E_1(j,i),\qquad R_L(i,j)=E_L(i,j)\quad(j>0).$$

The latter equality uses the even-powers lemma. With $j=0$ the reverse call is numerical only at $i=0$. Directly $E_q(0,j)$ means $j=0$, $E_q(i,0)$ is true, and $F_{pq}(0,j)=j$.

## Reconstructing the other calls

An odd operator $A_i$ on $B_j^{[q]}$ gives index i in the even class if $R_q(i,j)$, and zero otherwise. To prove this expand

$$A_i V=(V B_i)((B_i V)B_i).$$

A positive even result at either inner call is long and kills the even operand it receives. When both inner calls are numerical the height of $B_i$ survives. Further copies of $A_i$ preserve the resulting index by the numerical column and predecessor law.

For two odd blocks let $D_{pq}(i,j)$ be the even index of $A_i^{[p]}(A_j^{[q]})$. Put $t=F_{1q}(i,j)$. Then

$$D_{1q}(i,j)=
\begin{cases}
t & \neg R(j,i)\ \land\ R(t,i),\\
0 & \text{otherwise}.
\end{cases}$$

Indeed $V=A_j^{[q]}$ in the same expansion. For $j>0$, $V B_i$ has positive even height exactly when $R(j,i)$, in which case the answer is numerical. Otherwise the surviving index is that of $(B_i V)B_i$, given by the previous rule at t. At $j=0$ the only additional true $R(0,i)$ occurs when $i=0$ and $t=0$, so the formula still holds. If the single result is positive, a second copy yields index i exactly when $R_L(i,t)$ and zero otherwise. Every later copy preserves that answer. This gives $D_{Lq}$.

To reconstruct the even-on-even case at $i,j>0$, put

$$
r=F_{q1}(j,i-1),\qquad
s=\begin{cases}
F_{L1}(i-1,i-1)&R_q(i-1,j),\\
i-1&\text{otherwise}.
\end{cases}
$$

In $B_i V=(V A_{i-1})((A_{i-1}V)A_{i-1})$ for $V=B_j^{[q]}$, the first factor has odd index r. If $A_{i-1}V$ is numerical the second factor has odd index $i-1$. Otherwise a long power of $B_{i-1}$ acts on $A_{i-1}$. Thus $E_q(i,j)$ tests whether $D_{LL}(r,s)=0$. Any nonzero answer has index r. A long positive even operator always gives zero on this column.

## The only orbit

For $i>0$ the remaining case uses three lookups,

$$
u=D_{q1}(j,i-1),\quad v=D_{1q}(i-1,j),\quad
F_{1q}(i,j)=F_{LL}\big(u,F_{L1}(v,i-1)\big).
$$

This follows by taking $V=A_j^{[q]}$ in the expansion for $B_i$. If $R(i-1,j)$ then both u and v vanish. The answer $i-1$ is fixed under further copies of $B_i$. Otherwise to find $F_{Lq}$ start at $F_{1q}$ and iterate $j\mapsto F_{1L}(i,j)$. Require a fixed point or a two-cycle reached by step $\max(2i,2j+1)$, where j in the bound is the original operand index. Skip to the specified count parity as in [note 242](242-table.md).

These equations follow the sorted-height induction for the four actual subcalls. At a new height h, the numerical column follows first from the lower diagonal and column as in note 241. This licenses the even-powers rule at h when h is even. For an odd operator at h its predecessor and numerical column already follow from the smaller heights. The program then requires both diagonals $X_h X_h$ and $X_h(X_h^{[L]})$ numerical before advancing. No formula for the neighbouring height is used to calculate any entry. That formula is tested separately.

## An ascent forces a bigger ascent one row earlier

Let $f_i(j)=F_{1L}(i,j)$ for $0\le j<i$. This is a map on the lower odd states. If

$$j\le f_i(j)=k<i-1,$$

then $t=f_{i-1}(j)$ satisfies

$$t>k,\qquad R(t,i-1),\qquad k=F_{L1}(t,i-1).$$

Indeed u in the orbit formula is now either zero or j. If positive, the final long power of $B_j$ gives an odd index strictly below j, impossible. With u zero, v cannot vanish too because that would give $i-1$. Hence $v=t>0$ and $R(t,i-1)$ by the single D formula. The long power of $B_t$ gives an odd index strictly below t, proving the claim.

Thus a nondecreasing step missing the fixed predecessor lifts to a strictly larger answer in the preceding row. This process stops at a predecessor since the row decreases while the answer increases. In particular the greatest state of any nontrivial cycle is at most $i-3$. It has an incoming upward edge and cannot itself be the fixed predecessor, so apply the inequality with $t\le i-2$.

## Finite results

Run `python3 band42.py --limit 1024` and `python3 -m unittest test_band42`. In both parity classes the graph calculation verifies the diagonals, neighbour test and [two symmetric tests](243-algebra.md) through height 1,024. Of the 131,328 lower odd states across $1\le i\le512$, the nondecreasing exception in the ascent lemma occurs 15,631 times for even counts and 15,578 times for odd counts. In **both** runs the only nontrivial cycles are $0\leftrightarrow1$ at $i=6,12$, meaning actual heights $1\leftrightarrow3$ for operators $X_{12},X_{24}$. The test compares all 75,272 parity and flag entries through height 96 with the independent [set evaluator](../feedback42.py).

The finite checks establish no eventual periodicity in i. A direct attempt to check a band of residue-six predictions while forgetting all values outside the band lost the required adjacent entries. This is a failure of that proof search. The graph equations and ascent restriction isolate additional structure without proving that the desired starting point avoids cycles at every height. These are handwritten arguments with executable checks.
