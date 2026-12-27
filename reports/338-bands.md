# 338. All thresholds at once

The [seven proof](336-seven.md) had two families of payments for a buried six. Here is a version that works **at every threshold, in every phase**. It buys a precise bound on a call if we know which arguments can arrive. [Note 339](339-eight.md) then uses the five edges inserted by a copy to prove termination through eight.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, $X_0=C_n$, $X_{a+1}=H X_a$. The core of $D\,C_n$ is $X_n\,C_n\,C_n\,C_n$. In the [ordered tree](319-phase.md) an application appends its operator to the operand as last child. A raw label a means $X_a$. The rightmost leaf acts. The root is at depth zero. Assume the first three layers are numerical zeros.

* Delete a zero leaf and repeat its residual parent as adjacent siblings a positive finite number of times, n in D. At depth one save the outer application and delete just the zero.
* A positive head a reads W, its third ancestor with last child removed. Replace a by two successive labels $l=a-1$ over W. Write the new positions $L_1,L_2,W$. This is $X_a\,b\,c\,y=y\,X_l\,X_l\,b\,c\,y$.

**Lemma.** For any finite raw bound h the following reserve requirements persist through every move, provided the indicated test for reading a gap holds before the move. They allow arbitrary finite depths, widths and repetition counts. All prices and payments are computed from h. There is no search for a rank table.

## One interval per raw label

Set $e=h+1$ and $L=10e^2$. A zero costs zero. For a positive occurrence with word $v,u,w,a$, let m be the largest letter. The respective keys of the four positions are $1,2,3,0$. Let j be the highest key among occurrences of m. The price is

$$
P(v,u,w,a)=Lm+(j+1)e^2+ae.
$$

This uses the tie rule of [note 337](337-priorities.md) without phase offsets. We now protect all positive labels. Every price for maximum m lies between $Lm+3e$ and $L(m+1)-e$. Consecutive distinct prices differ by at least e.

At the three new positions prices fall strictly. In $v,u,w,l$ the winning pair $(m,j)$ cannot increase, and the last letter falls. In $u,w,l,l$ and $w,l,l,v$ each surviving old letter falls to a lower key. The only other changes are at the children and grandchildren of W, where surviving entries keep their keys. Any increase must be won by one of the new l entries, so the resulting price is below the trigger price by at least e. In particular **an increased price lies below $La$ by at least e**, since its maximum letter is $a-1$.

## Uniform reserves

Use two game nodes everywhere, an outer G and its single inner R. The children hang from R. Both root paints are zero. Require

1. $G\ge R$, G covers prices through raw distance two, and R covers prices at distances one and two.
2. At a positive label a, G covers $t-h+a$, where t is the raw parent's inner paint.
3. At every sibling list take its maximum label m. If $m>0$, impose the following requirements for every member z and its descendants in the next two generations.

| Recipient | Required paint |
|---|---:|
| z, both paints | $Lm+2e+1+z$ |
| Every child v, both paints | $Lm+e+1+v$ |
| Every grandchild u, **outer only** | $Lm+1+u$ |

4. For every path $u,w,x,y$ with $x\ge2$ require $R_u\ge Ly$. The same condition at the global root is vacuous since its grandchildren are zero.

The rows in rule 3 are recursive. Start with one unit plus the recipient label. Each row above adds e, one more than the maximum possible label. Payments from overlapping families combine by taking the maximum. Requiring only the outer paint on the last row will allow a large copy root to retain a cheaper interior.

Initial paint always exists for a saturated tree. For example use $(h+1)L$ everywhere except at the global root. The [implementation](../hydra_bands.py) usually uses the smaller, top-down minima with $G=R$.

## The gap test

A gap at x means $G_x>R_x$. Its paid ceiling is

$$
K=\min\left(h,\left\lfloor\frac{R_x+1}{L}\right\rfloor\right).
$$

Suppose a positive head a reads a W that has a gap x as an earlier child. We require $a\le K$ for each such gap that needs protection. This is sufficient since an increased grandchild price is at most $La-e\le R_x+1-e$. The grandchild is positive and its inherited outer minimum is at least $R_x-h+1$. Thus the increase fits in R and in the grandchild's outer paint. It does not enter the grandchild's own inner minimum.

## Actual game moves

Use the terminating game in [note 330](330-guard.md#a-terminating-game-with-room-to-rebuild) and the [context construction](335-reserves.md#the-simulation). No additional permissions are needed. We specify the details that change.

At zero prune its inner node and lower the outer to zero if necessary. At depth one prune. Otherwise repeat the residual inner parent twice, strip the spare copy and turn it into zero, then repeat the outer parent. All old requirements persist or weaken.

At a positive head prune its inner leaf. Spend the minimum B of the outer head paint and the four paints at its parent and grandparent. It covers the trigger price. If the new inherited charge at $L_1$ is at least B, prepare two nodes at the old outer head paint minus one, then lower the second to B. The old head can pay this because the positive charge drops by one. Otherwise lower the head directly to B. **No slide is used.**

Take the context move at B, which reaches at least the old inner W because every intervening paint is at least B. In every earlier child subtree of W whose old G was below B, raise all deficient paints to $B-1$ in the copy. Do nothing in other earlier subtrees. Keep the suffix down to inner W, using the contractions and extra nested contexts of [note 335](335-reserves.md#the-simulation). In particular all constructed positions have at least $B-1$, and the supplied inner W has at least its old paint.

* Give $L_1$ inner paint $B-1$ and its outer the larger of that and its inherited charge. Only the two-node preparation makes a gap.
* Give $L_2$ equal paints at the maximum of $B-1$, its ordinary required prices and its rule 4 payments. Its inherited charge cannot exceed $B-1$.
* Keep the supplied inner W and give its outer the same paint. A copy starting exactly at a gap therefore resets that gap.

For $L_2$ a child price in W of at least B was already that expensive before the copy. Both paints of the old raw parent of W and both paints at W saw it. The suffix retains those positions. If there was no old parent, W was the global root and those children are zero. Likewise an extra rule 4 payment at $L_2$ above $B-1$ was already present at the old parent of W. Both W paints saw the expensive grandchild. If W was the global root its grandchildren were zero. Thus both contributions are available and the new inherited charge passed on to W fits.

At W itself old child and grandchild prices were covered, and any increases are below B. The supplied outer position can match the retained inner since the old outer was at least the old inner. Outside the replacement the only new prices visible through two edges are strictly below the old trigger price. Raising eligible earlier subtrees to a common floor preserves inheritance. In an ineligible earlier child $G\ge B$ covers the new prices. If $R=G$ the child's positive children can also pay by inheritance. Otherwise apply the gap test. Only a price at the changed occurrence itself needs this last check.

## Why the recursive rows survive

Fix one sibling family with maximum m. Trimming and decreasing can only reduce the maximum. Repetition adds another member with the same label and paint. When z itself fires, its two ancestors see the price of an occurrence of m, so they have at least $Lm+3e$. This covers even the top row. When v fires, its parent z has the top row and its grandparent sees m. When u fires, its parent and grandparent have the two higher rows. In each case the spent minimum covers the head's row. The decreased head needs one less. Every newly created lower row fits in $B-1$ since $1+h=e$. No unchanged descendant needs to spend.

For a new sibling list starting with one child, consider the new child as the first row.

* If the child is $L_2$, its positive label l is below a. Both paints of $L_2$ and W have at least $B-1$. Each child of W has outer paint at least $B-1$ by the promotion rule. These are exactly the three rows. This explains the **outer only** in the last one.
* If the child is W, the old family maximum at W was at least W's own label. The old inner W and its surviving children and grandchildren retain their payments. The same holds for any trimmed family inside the copy.

This also covers simultaneous obligations from several ancestors. An earlier subtree that is promoted receives more paint everywhere it needs it.

## Why the three-edge payments survive

Consider the first appearance of $u,w,x,y$ with $x\ge2$ and $y>0$.

* On a decrease of u, x is the copied third ancestor. The new y was an earlier sibling of the old grandparent of u. Apply the three recursive rows to that sibling list. All five paints used in B have at least $Ly+1$, so $L_1$ retains the payment even at a split.
* On a decrease of w, y was the old third ancestor of w. The old price of w was above $Ly$ and was seen by u. On a decrease of x, the old x was larger than the new y and was also seen by u. Decreasing y cannot introduce a higher demand.
* If w is the copied W, the new u is $L_2$. This is exactly the extra suffix payment checked above. If u itself is W its old inner paint survives. Higher copies preserve all these positions, and zeros only remove or repeat existing labels.

The first case is where an earlier sibling three levels higher finances a future charge three edges lower. The last case explains why storing a bare upper bound on the current price would lose information.

## Scope and reproduction

The lemma is uniform in h. It still requires justification of the gap test. [Note 339](339-eight.md) supplies that justification for all labels through seven and a specified class with eights, including input eight.

~~~sh
python3 hydra_bands.py
python3 -m unittest test_hydra_bands.Uniform.test_numeric_obligations
~~~

[Compiler](../hydra_bands.py) · [Tests](../test_hydra_bands.py) · [Game replay](../hydra_reserve.py)

The arithmetic checks use all 5,832 positive words for $h=8$ and group old windows by the part retained. The unbounded preservation proof above is handwritten.
