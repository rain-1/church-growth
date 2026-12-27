# 320. Let a copied sibling change rank

For $H g a b y=y\,g\,g\,a\,b\,y$ put $X_0=C_m$ for **any** positive m and $X_{j+1}=H X_j$. Evaluate by full β-normalization without η. I will prove that $X_4$ applied to **any three positive Church numerals** returns a positive literal numeral. The same proof allows extra applications of numerals on the left before each argument. This is the fourth positive input of the [61-bit program and its five relatives](321-domains.md). The labels can drive computations too large to print.

Here is the obstruction to [residue priorities](319-phase.md) in a real calculation. On input four, after six tree moves the four rightmost frames from ancestor to head carry labels $3,2,1,1$. Expanding the last 1 inserts two zeros and exposes the 3. The old three-layer maximum would have to rise from 1 to 3.

We use two new ingredients. Give the same letter different priorities in different surroundings. Then allow a controlled increase of a priority **inside a copy**.

## An ordered version of the hydra lemma

Keep the finite trees and forests of [note 315](315-hydras.md). Labels here are ordinary natural numbers. Order matters. Allow pruning any subtree, lowering any label, and contracting a unary edge on the active path with child label at least the parent's, retaining the parent label. The active path runs to the rightmost leaf of the last tree.

* A zero disappears. If it has a parent, repeat the residual parent any finite positive number of times.
* A positive leaf of label B with a strictly lower ancestor chooses the nearest such ancestor v. Copy the context from v down to the leaf, with a hole at the leaf. Re-root the context at $B-1$. **In the copy**, any root of an earlier sibling subtree beside this path may be raised to any value strictly below B. All descendants of that sibling keep their labels. Replace the old leaf by any positive finite number of these contexts nested around a zero leaf.

The freedom to change a sibling root will be used at just one point on this path. It makes the termination argument sensitive to the order of the forest.

**Special move used in the proof.** When no lower ancestor exists, allow replacing the active positive leaf B by any terminating tree rooted strictly below B. At the same time allow the same raises on earlier sibling roots along the path, including roots of earlier forest components. This definition is by induction on a bound for the largest component root label. Indeed B is at most the root of its own component, and the maximum root label of a forest never increases. Definitions agree on their shared domains. Termination means absence of an infinite play, including special moves.

**Copies lemma.** Any finite sequence of identical copies of a terminating single tree T terminates. More generally the copies may initially have their roots lowered.

To see this, track the descendants of the last original component. Ignoring effects on the earlier components, every move within this last group is legal in isolation. Its root labels stay at most the original root a of T. There can therefore be only finitely many moves within that group. While it survives, the earlier copies can receive raises only at their roots, to values at most a. They can also undergo pruning and lowering. A contraction is restricted to the active path, so none of the waiting components can contract. There can be only finitely many structural moves on those waiting components, since only finitely many raises reach them. Each surviving earlier component can be obtained from T by doing the internal prunings and lowerings and setting the root to its final value by a single lowering. It is still terminating. Now repeat on the preceding group.

**Root lemma.** Attaching a root a under any terminating forest F preserves termination. Prove this simultaneously for all a by induction over successors of F, with subsidiary induction on a for lowering the root.

Pruning the new root finishes. Contracting it into a single child gives F with its root possibly lowered. If F is empty, the only active positive move is special and yields a terminating tree. When a zero root of F is removed, apply induction to the shorter forest and use the copies lemma for the new root over that forest. Moves wholly inside F which remain legal there use the induction hypothesis directly. This includes a special move with no lower ancestor even after attachment.

The remaining leaf B has no lower ancestor in F and now sees $a<B$. The chosen changed context C is precisely a root $B-1$ over F with a hole and possible earlier sibling raises. Make a special move in F to a zero leaf, including the desired raises. This is a successor, so putting $B-1$ under it proves $C(0)$ terminating. Now $C(0)$ is a legal special replacement at the **original** leaf of F. Use the same raises on that move to get $C(C(0))$ by the same reasoning. Continue any finite number of times. Finally insert the resulting tree in F without raising any original siblings and attach a by induction. This gives exactly the desired ordinary move.

To start the height induction for an arbitrary forest, we need a slightly more general version of the copies observation. If each component is terminating for **all choices of its root label**, the forest terminates. Use the same last-group argument, setting each earlier root to its last value, which is now allowed without a common bound. Thus induction on tree height, alternating this observation and the root lemma, proves termination for all forests.

## Finite windows

Use the raw tree convention of note 319. A positive occurrence at depth j now receives a priority from

$$
(r,w,x,y,b),\qquad r=j\bmod 5 ,
$$

where $w,x,y$ are the third ancestor, grandparent and parent in that order. Pad near the root by zeros. A raw zero always has priority zero. Paint with the three-layer maximum of priorities.

A positive head $u=(r,w,x,y,b)$ gives $l=b-1$. Its replacement has exactly the following first three windows, with phases reduced modulo five.

$$
(r,w,x,y,l),\quad(r+1,x,y,l,l),\quad(r+2,y,l,l,w).
$$

Require u to outrank each positive entry. The copied w can have earlier children. For any one of them with raw label f, its own window and its child's window with raw label g change as follows.

| Node | Old | New | Requirement |
|---|---|---|---|
| Child | $(r+3,i,j,w,f)$ | $(r+3,l,l,w,f)$ | New priority at most old **or** strictly below u |
| Grandchild | $(r+4,j,w,f,g)$ | $(r+4,l,w,f,g)$ | New priority at most old |

Here i and j are arbitrary matching old ancestors. No deeper window changes. Close these rules over the finite set of possible windows, admitting every compatible child and grandchild even if no execution uses that combination. Removing a zero and copying its residual parent creates no new window.

Compute the least positive ranks for the strict and weak edges by repeatedly raising the left side to the required bound. A cycle containing a strict edge prevents any solution. Check the disjunctions separately on the resulting assignment. Failure of that last test alone would leave other assignments unexplored.

**Why these inequalities suffice.** Write B for the old head priority. The top of the replacement paints below B. Earlier ancestors cannot require any increase. In W only child roots may need an increase of paint, and then their new paint is below B. This is exactly the new rule applied at w in the context copy. Grandchildren and deeper nodes need at most lowerings. The copied w itself and the chain over it satisfy the pruning and contraction bounds in note 319. Indeed any contribution increased inside W is below B. Where the old construction relied on a covering ancestor with paint at least B, this still fits, and where that ancestor had paint below B, the new value is at most $B-1$. All contractions made by the compiler lie on the active path. One raw step therefore still gives a nonempty finite descent.

## What the checker found

Start with $(3,0,0,0,4)$, all-zero windows at every phase, and $(4,0,0,4,0)$ for optional numeral children of the initial atom. The [certificate](../results/hydra-window4.csv) has 139 windows, 67 positive, with maximum priority 15. There are 96 strict comparisons, 108 weak comparisons and 510 child tests. In 44 of the child tests the new priority actually rises. Forcing all 510 to be weak decreases yields an inconsistent graph. This establishes the need for the new freedom **in this abstraction**.

At height five the same construction contains the following obstruction. The arrows point from a required upper bound to its lower bound.

~~~text
(4,0001) >= (4,2001) > (1,0002) > (2,0011)
         >= (2,1011) > (4,1001) >= (4,0001)
~~~

The cycle is in the constraints, with no assertion that these windows occur consecutively in a reduction. Permitting an arbitrary change at a grandchild would break the copies lemma. An earlier copy could acquire a changed child even when its root was already high enough. A promising sharper test would keep track of which earlier branches can coexist with the active path.

~~~sh
python3 hydra_frontier.py
python3 -c 'from hydra_frontier import *; print(hp.check_csv("results/hydra-window4.csv", starts(4)))'
python3 -m unittest test_hydra_phase
~~~

The [window checker](../hydra_phase.py) checks closure and priorities without repeating synthesis. The [tests](../test_hydra_phase.py) include a genuine raise in a constructed saturated state, adversarial invalid moves, ordinary boundary reductions and the height-five obstruction. These finite checks accompany the mathematical termination proof. They do not execute the full output or formalize the proof in Lean.
