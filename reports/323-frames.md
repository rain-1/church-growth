# 323. A short stack proves what arbitrarily long windows miss

Here are two results about the same tree calculus.

* With every numerical seed equal to Church one, a weight on the last $d+1$ residual trees proves termination for **all** heights and all positive arities d and copy counts c. It also gives an exact step counter.
* For every $k\ge3$, there is **one terminating tree** for $d=3,c=2$ on which the [window priorities](322-forcing.md) with k raw ancestors are inconsistent, even when tested only on steps that actually happen. Labels 0, 1 and 2 suffice.

The difference is what we remember. A residual tree records the earlier siblings of a current argument. It can contain a great deal of information even when it occupies a single stack position.

## Terms and evaluation

Use full β-normalization without η and the operator of [note 315](315-hydras.md),

$$
H_{d,c}\,g\,a_{d-1}\cdots a_1\,y
=y\,\underbrace{g\,\ldots\,g}_{c}\,a_{d-1}\cdots a_1\,y.
$$

Put $X_0=C_1=\lambda f x.f x$ and $X_{b+1}=H_{d,c}X_b$. Label b stands for $X_b$. An application appends its operator as last child of the operand's root. The input is any finite tree with only zero labels at depths $0,\ldots,d-1$. Each raw move processes the rightmost leaf. At a positive b the replacement is a chain of c nodes labelled $b-1$ over the d-th ancestor with its last child removed. At a zero leaf of depth at least two we would repeat the residual parent once. Thus we simply delete that leaf. At depth one save the outer application and delete the leaf. The calculation stops at a single root.

We count these combinator moves, including saving an outer application. The number of individual β contractions is a different cost. A finished calculation always gives the literal numeral $C_1$, since restoring the outer powers preserves one.

## The frame argument

To clear a subtree T, remember the last d ancestors, each **without** its child on the path to T. Call these residual trees $A_0,\ldots,A_{d-1}$, oldest first. On short paths pad to the left by zero leaves. A positive head has d real ancestors by saturation, so it can never copy a dummy. Clearing T deletes T and returns to the unchanged residual ancestors. Temporarily include a final deletion of the global root in this convention.

Give a tree the additive weight

$$
q(T)=\sum_{v\in T}(c+1)^{\mathrm{label}(v)}.
$$

Use the sum of the weights of the d residual trees and T as the induction parameter. In each recursive call take only the last d ancestors. We prove that the call finishes, clears exactly its target, and leaves its caller's earlier branches intact.

**A child is present.** Write $T=T'[U]$ for appending the last child U. First clear U with $T'$ appended to the ancestors. The decomposition preserves weight, and dropping $A_0$ saves at least one. Then clear $T'$ in the original context. This call has lost all of U. The first call leaves the required context because zero removal at index one never creates an extra copy.

**A zero leaf.** Charge one move and return.

**A positive leaf b.** Charge one move. Write $L=X_{b-1}$ as a single node. The new path consists of c copies of L followed by $A_0$. Clear the copied $A_0$ first with those c new frames appended. The original $A_0$ falls outside the last d ancestors because $c\ge1$. Thus we pay for $A_0$ only once in the new call. The c low nodes cost

$$
c(c+1)^{b-1} < (c+1)^b .
$$

Next clear the low nodes from deepest to shallowest. Each such call sees a subset of the original ancestors and at most c low nodes including its target. The same strict inequality suffices. All these calls return, and we have cleared exactly the replacement.

This proves the claim. Subtract the final fictitious root deletion. [The counter](../hydra_unit.py) memoizes the frame tuples and checks the strict decrease at every recursive call. In particular we need no comparison between c and d. The decrease applies to individual calls. There can be several of them after one expansion.

For $d=3,c=2$, here are exact counts for a height h atom over three zero arguments, all at index one.

| h | Raw moves |
|---:|---:|
| 4 | 78 |
| 5 | 969 |
| 6 | 28,389 |
| 8 | 87,932,547 |
| 10 | 1,163,011,945,104 |

In the 61-bit program on input five the atom height **and the numerical index** are five. A zero there leaves five copies of the residual parent. The first child call in this proof could return with new waiting siblings and the second call would have a different context. The value 969 concerns only the index-one control.

## Defeating an arbitrary fixed history on a finite run

Fix $d=3,c=2$ and memory $k\ge3$. A priority depends on the depth modulo five and the last $k+1$ raw labels ending at the occurrence. As in [note 322](322-forcing.md), require strict decrease to the two new chain nodes and the exposed copy root whenever positive. Require weak decrease on positive copied grandchildren and deeper descendants. We place **no** condition on immediate children in this impossibility proof.

Let $P=00110$ and $j=\lceil(k+1)/5\rceil$. Use juxtaposition for paths read from root to leaf, and powers for repetition. Put

$$
S=P^j\,01,\qquad T=P^j\,0001.
$$

Only the last $k+1$ digits of each word enter a priority. The final four digits of S are 1001. Expanding its final 1 exposes a 1 two levels deeper, giving exactly the suffix T. Hence a strict comparison goes from S at phase r to T at phase $r+2$.

We now force the reverse **weak** comparison within each phase, by inserting enough copies of P to hide the whole old history.

Build $B_j$ with root zero, first child path 01 and then j child paths 002 in order. At the end of the first path, mark the 1. Whenever a 002 branch is last, its 2 has the block root as third ancestor. One real expansion gives the path 0011 followed by a copy of $B_{j-1}$. On the way to the **copied** marked 1 this inserts 00110 just after the old block root. The mark is a grandchild, so its priority can only decrease weakly. Its phase stays fixed.

Continue along the newest copy. After j consecutive steps all that remains in that copy is the 01 branch. The path to its mark has acquired $P^j$ immediately before 01. The mark is now the active head and gives the strict comparison above.

For each $a=4,5,6,7,8$, put a chain $0^a P^j 0$ before $B_j$. Merge just the five initial zero roots into one root with five children. The path to each original mark is now $0^a T$, and the five original marks occupy all five phases. This is a saturated tree, so the frame argument proves it terminates. The earlier branches are unchanged when it is their turn. In particular the $j+1$ indicated moves per branch all occur on this one run.

Writing $R_r(V)$ for the priority of the suffix of V at phase r, we get for every r

$$
R_r(T)\ \ge\ R_r(S)\ >\ R_{r+2}(T).
$$

Adding two visits all five residues before returning. This is impossible. The tree can have its own priority table chosen after inspecting its entire trace and the contradiction still holds.

## The cost of the block

There is a small exact recurrence behind the construction. Let $L_j(p)$ be the cost to delete $B_j$ beneath an otherwise childless parent of label $p\in\{0,1\}$, stopping when that parent becomes a leaf. Give the parent enough numerical ancestors for saturation.

For $B_0$ the 1 in 01 exposes p after two zeros. At $p=0$ we then delete five zeros. At $p=1$ the exposed 1 expands once more, exposing zero, and seven zeros are deleted. Thus the costs are 6 and 9.

For $j>0$, expanding the last 2 costs one and calls $B_{j-1}$ under a 1. On return the last branch is 0011. Its final 1 expands to three zeros, costing four moves including their removal. The remaining 001 expands once, calling $B_{j-1}$ again under a zero. Four zeros then disappear, leaving the original block with one fewer branch. Therefore

$$
L_j(p)=10+L_{j-1}(1)+L_{j-1}(0)+L_{j-1}(p)
      =\frac{25\cdot3^j-13+6p}{2}.
$$

## What the separation says

No fixed number of raw ancestors suffices for this particular style of ranking over all saturated trees. The family changes with k. For the actual 61-bit source we have [a separate obstruction through seven ancestors](322-forcing.md), conditional on termination. We have no proof that every finite memory fails on that source.

The next useful quantity to control is the list of residual parents returned by a child. At index one it is precisely the single unchanged parent. At higher indices, even identical copies can enter different contexts as their right neighbors finish.

~~~sh
python3 hydra_unit.py
python3 -m unittest test_hydra_forcing
~~~

The [tests](../test_hydra_forcing.py) compare the counter with direct runs for 120 small trees, check the block costs through four, and replay the prescribed prefixes against full runs for k equal to 3, 6 and 12. Larger finite examples check the extracted cycles without enumerating the full traces. The general proofs are handwritten.
