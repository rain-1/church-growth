# A column closed under all its own arguments

The [new application rules](../columns42.py) decide 42-bit rows 59, 69, 70, 95, 111, 205, 207 and 298. In each case the result on **every** $M=C_n=\lambda f x.f^{[n]}x$ is a literal Church numeral, under full β-normalization without η. Write $I x=x$, $K x y=x$. Composition powers have bracketed exponents. The source checks include zero and one separately. Henceforth $n\ge2$. N and P range over numerals of index at least two.

## First let the final operand be fixed

Put $S_P a b=b a P$. Define a class $\mathcal Y$ starting with all N and allowing any number of steps $Y\mapsto S_P Y$ with arbitrary P. The depth of a chosen construction is its number of steps.

**Lemma.** Every Y in this class sends numerals to numerals. Every Y of positive depth sends the **whole class** to numerals.

For the first part induct on depth. At a positive depth, $(S_P Y) C_k=Y^{[k]}P$ is numerical by the induction hypothesis. For the second part the numerical operand is now done. Otherwise

$$(S_P Y)(S_Q Z)=(S_Q Z)Y P.$$

The new pair $(S_Q Z,Y)$ has smaller sum of depths and positive left depth. The last operand P preserves numericality.

Start a second class of stacks at $S_Q^{[m]}$ itself for $m\ge1$. Build X up from this seed by the same steps $X\mapsto S_P X$. Three facts hold.

* X maps $\mathcal Y$ into $\mathcal Y$. At depth zero this just adds m layers. For the update, $(S_P X)C_k=X^{[k]}P$ stays inside by induction. And $(S_P X)(S_Q Z)=X Z Q P$ is **numerical** because $X Z$ belongs to the first class.
* Therefore if X has positive depth and Y has positive depth then $X Y$ is numerical. Row 59 is exactly this situation, with $S=S_M$, $X=S^{[n]}(S^{[n]})$ and $Y=S^{[n]}M$.
* For X of positive depth, $X B$ is in $\mathcal Y$ even when $B=S_Q^{[m]}$ is another seed of the second kind. Write $X=S_P U$. Then $X B=B U P$, with $B U$ another second-class stack. It maps P into $\mathcal Y$.

Consequently $X W N$ is numerical for any W in $\mathcal Y$ or any such B. This handles both $S^{[n]} S S M$ and $S^{[n]} S M M$, including multiple sources of each. The proof never needs the number of layers in the intermediate answer. This is useful precisely when applying a numeral to the seed builds a tower of a new and unknown height.

## Now let the operand repeat

Change one variable. Write $L a b=b a b$. Row 95 iterates $a\mapsto a(L a)$ from I, then applies the result to $\lambda z.M z$, which β-converts to M since M is an abstraction.

With $U_i=L^{[i]} I$ we have $U_i U_j=U_j$ for every i and j, and $U_i N=N$. For the pair, height zero on the left is immediate. Otherwise $U_i U_j=U_j U_{i-1} U_j=U_{i-1} U_j=U_j$ using two pairs with smaller sum. The numerical column follows since $U_i C_k=U_{i-1}^{[k]} C_k$. Hence the update sends $U_i$ to $U_{i+1}$ and M is fixed at the end.

Row 111 uses $a\mapsto a a (L a)$, starts at $K M$ and ends with I. It needs a different theorem. Form a family with $K M$ at height zero. Above any X of height i place $(L X)^{[p]}$ at height $i+1$ for every positive p. Every family member fixes M and sends I to M by induction, since $(L X)M=X^{[n]}M$ and $(L X)I=X I$.

For A and B in this family the exact comparison law is

$$
A B=\begin{cases}
M & d(A)\le d(B),\\
B^{[q]}\text{ for some }q>0 & d(A)>d(B).
\end{cases}
$$

Induct on the sum of heights. The constant base on the left is immediate. Otherwise $A=(L X)^{[p]}$. If $d(A)>d(B)$ then $B X=M$ by the smaller pair. A single copy of $L X$ therefore gives $M B=B^{[n]}$. It works on every positive power of B at the same height by the same smaller-pair hypothesis. Powers of a constant remain that constant. If $d(A)\le d(B)$, then $B X$ is a power of X by the smaller pair. Applying this power to B gives M, first by the smaller pair $X B$ and then by fixation of M. Further copies of $L X$ also fix M.

In particular $A A=M$. The update in row 111 therefore returns $M(L A)=(L A)^{[n]}$, another family member. The final I returns M. No growth computation or estimate of the intermediate powers was needed.

## Check

Run `python3 -m unittest test_census42_next.Applications.test_columns`. The [ledger](../results/strict42-next.csv) also contains four matches at 43 bits and one at 44. Recognition uses homogeneous application trees of M as independent numerical constants and clocks. The two repeated-operand rules are deliberately restricted to the proved seeds and updates. These are handwritten inductions, and failure to fit either class is inconclusive.
