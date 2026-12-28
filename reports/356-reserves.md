# 356. Three local numbers suffice for the two-copy hydra

The main obstacle in [340](340-paths.md) was the buried branch. After a copy, an expensive branch can affect its new neighbors many moves later. The handwritten proof prices paths to **all** sources, then allows a root-label increase on earlier children in a copy.

There is a shorter invariant. **Every raw node keeps three natural numbers. Check a small set of inequalities on each edge.** At a copy we can reset two numbers at the root of the copy, leave all of its children alone, and certify both new links by arithmetic. The same well-founded game works for two copies and for three.

[Lean theorem](../Church/Two.lean) · [Local inequalities](../Church/Field.lean) · [Arithmetic proof](../Church/Prices.lean) · [How it gives the 87-bit bound](355-lean.md)

## The machine and the claim

Fix $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$ and $X_{i+1}=H_2 X_i$, where $H_2=\lambda g a b y.y\,g\,g\,a\,b\,y$. Use full β-reduction without η. Write a raw application $A\,B$ by adding A as the last child of the root of B. The active leaf is the head of the application spine.

* A zero at depth at least two performs $M\,A\,B\to A^{[n]}B$. A zero directly under the root is saved and removed.
* A positive head performs $X_{i+1}\,A\,B\,W\to W\,X_i\,X_i\,A\,B\,W$. As a tree, the head becomes a pair of unary links at i above a copy of the residual W.

**Theorem.** For any natural n, the active raw relation on finite trees is well founded. Every saturated tree has a completed run. Here saturation says that the first three levels have label zero. For positive n, restoring k saved applications yields a literal numeral of index $n^{n^k}$. In particular every raw V applied to three seeds terminates. The result applies to all heights and all finite widths. For a nonsaturated tree, a finite sequence may instead end at a stuck position. At zero the positive-seed readout is unavailable.

## The local invariant

Choose h bounding all labels and set $e=h+1$. Give each node labelled i a reserve $s=(s_0,s_1,s_2)$ with

$$
10i\le s_0\le s_2\le s_1\le s_0+3 .
$$

At every edge with parent p and child s impose

$$
s_1\le p_0+3,\qquad
p_1\le s_0+4,\qquad
p_2\le s_1+1,\qquad
p_0\le s_2+1.
$$

These inequalities remember the three phases of the upward costs $4,1,1$ of 340. They need no witnesses specifying the source of the maximum. All nodes can start at $(10h,10h,10h)$.

As in 340 replace a raw node by an outer guard G with one inner node R carrying the raw children. Require

$$
G\ge R\ge e s_0,\qquad G\ge I(p,i),
\qquad I(p,i)=\begin{cases}0&i=0,\\ \max(0,e p_0+i-h)&i>0.\end{cases}
$$

The second requirement applies to a child of p. It uses the parent's **required** inner price $e p_0$. An actual inner label may exceed that minimum without obliging any child to pay more. This change is the reason no sibling needs a raise. Initially both labels can be $10eh$.

## The new links

Write w, b, a for the reserves of W, B, A respectively, ordered from the third ancestor down to the parent of the head. The head has label $i+1$. After the move the path below a has new reserves x, y, then a copy of w. Take the following coordinatewise maxima, with subtraction truncated at zero.

$$
\begin{aligned}
x &= \max\big((w_0-6)\mathbf1,\ (a_1-4,a_2-1,a_0-1)\big),\\
y &= \max\big((w_0-3)\mathbf1,\ (a_2-5,a_0-2,a_1-5)\big),\\
w' &= (w_0,w_0,w_0).
\end{aligned}
$$

The $w_0$ terms come from the copy. The other vector in each line is the contribution from a after one or two steps around the cycle. Both x and y satisfy the node inequalities for i. The three edges $a\to x\to y\to w'$ satisfy the edge inequalities. [Prices.lean](../Church/Prices.lean) checks these linear inequalities with `omega`. For example $a_0\ge10(i+1)-3$ already gives $a_2-5\ge10i$, so no additional floor is needed.

**The reset.** Every child of w still fits under $w'$. The first edge inequality uses only $w_0$, the next two become easier and the fourth is unchanged. The inherited charge is unchanged too. This proves preservation arbitrarily far into the copied subtree by changing only its root. See [Fits.flatten](../Church/Fitting.lean).

## Why the game can pay

Let $j=e x_0$, $q=\max(j,e(w_0-3))$ and $z=\max(j,R_W)$. Use inner and outer prices

| New node | Inner | Outer |
|---|---:|---:|
| x | $j$ | $\max(j,I(a,i))$ |
| y | $q$ | $q$ |
| copy of W | $z$ | $z$ |

First $x_0<a_0,b_0$. For the term $a_1-4$ this follows from $a_1\le a_0+3$ and $a_1\le b_0+3$. For the other term follow the upward inequalities to get $w_0\le b_2+1\le a_1+2\le a_0+5$ and $w_0\le b_0+4$. Both old ancestors have positive reserves because they see the positive head. Multiplication by e leaves a full margin of $h+1$. Thus j is strictly below both inner prices and the old head guard H. Also $I(a,i)<H$ by the decrement.

Next $a_2-5\le a_1-4$, so $q\ge e y_0$. We have $j\le q\le z$. The charges on the second link and the copy fit because each charge is at most the parent's required price. If $q>j$, both W and the parent of W already have inner and outer prices at least q by the edge inequality $w_0\le p_0+3$. At the top a dummy pair supplies that margin. A final zero sentinel ensures that a lower ancestor exists.

## The descent

Use the single-tree [game](../Church/Game.lean) of [315](315-hydras.md). It permits pruning, lowering, contracting an only child into a lower or equal parent, zero repetition, and copying the path context from the nearest strictly lower ancestor of a positive leaf. In a context copy the root becomes one below the leaf, and any finite number of copies can be nested around a zero. The game used here permits no increases on the earlier sibling roots.

[GameWF](../Church/GameWF.lean) proves termination. For the induction, at a leaf with **no** lower ancestor allow a special replacement by an accessible tree with strictly smaller root. This permission is defined by recursion on a root bound. To attach an active last child to a residual tree, induct on accessibility of the child, then on the weight of the residual tree. A new copy whose nearest lower ancestor is the residual root is the interesting case. Inside the child we can make a special replacement by zero. The induction hypothesis lets us attach this to the residual tree with the lower replacement label, yielding a legal replacement for the *original* special position. Iterating gives every finite nesting. The auxiliary rule checks the entire ancestor path. Lifting a special move freely into a larger tree would invalidate that check.

For a zero raw move, delete the inner head and lower its guard to zero. Repeat the inner parent twice. Trim the active copy to zero. This last zero repeats the complete parent pair n times. A saved outer application needs just a deletion.

For a positive move, delete the inner head. If the required guard $I(a,i)$ exceeds j, first use the H leaf to produce two nodes, then lower to the guard and an active $j+1$. Otherwise lower H directly to $j+1$. The next context move produces the copy and the remaining links. The four game nodes at A and B have prices strictly above j. Consequently the copied context reaches W. When $q>j$ the game nodes at W and its parent also exceed j. Keeping this suffix supplies the higher prices. Prune sides, contract surplus path nodes and lower the retained prices to the table. [PairMove](../Church/PairMove.lean) checks both guard cases, including all possible distances to the lower ancestor.

[Context](../Church/Context.lean) lifts the construction through every waiting argument. Each raw step produces at least one game step. [Two.ends](../Church/Two.lean) inducts on the accessible game tree, passing along the new assignment of reserves and prices. The assignment can change as play proceeds. No canonical choice or global recalculation is needed.

## Check and limits

~~~sh
lake build Church.Two
lake env lean Audit.lean
~~~

This argument treats arity three, two links and one common seed. The full generalization to arbitrary arity, varying repetitions and different numeral seeds in 340 is outside this proof. The new argument supplies termination. The growth estimate uses the separate [ordinal simulation](355-lean.md).
