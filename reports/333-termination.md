# 333. Input six terminates

**Theorem.** Under full β-normalization without η, the following 61-bit program applied to the Church numeral six has a positive literal Church numeral as its normal form.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

There are two ideas behind the proof. A child that will be expensive later need only be protected against calls that can actually arrive beside it. In the few cases where a large call could arrive, **an older sibling already paid for the younger one's reserve**. A sequence of decreasing labels can keep most of that payment.

This closes all 32 repetition supports at height six. It leaves input seven and the all-height question open. The proof uses a finite checked table and a handwritten induction. It does not evaluate the whole run.

## Scope of the theorem

Write $C_n=\lambda f x.f^{[n]}x$. For arbitrary positive $n_0,\ldots,n_4$ define

$$
X_{p,0}=C_{n_p},\qquad
X_{p,h+1}=\lambda a b y.\ y\,X_{p+1,h}\,X_{p,h}\,a\,b\,y
$$

with phases modulo five. The theorem covers $X_{0,6}\,C_{n_4}\,C_{n_3}\,C_{n_2}$. All five indices equal to six give the core of $D\,C_6$. The tree proof allows **any positive finite repetition count at each move**. The first result of [note 334](334-six.md) extends the starts to include extra numerical arguments.

A tree denotes an application by appending the operator as last child of the operand. The root has depth zero, depth d has phase $(d-3)\bmod 5$, and the active path goes to the rightmost leaf. The initial raw path is $0006$. A raw label is a height. The first three layers are zero and the phase-p bound is $6-p$.

* At an active zero delete it and repeat its residual parent as siblings. For the indicated terms use the index of that zero. At depth one save the outer numeral application and delete just the zero.
* A positive head a reads W, the third ancestor stripped of its last child. Replace a by $a-1,a-1$ over a copy of W. Thus the copy moves down five edges. We call the new positions $L_1,L_2,W$.

The latter operation implements the displayed definition of X. These rules preserve the raw bounds. When the run finishes the root is numerical, and restoring saved applications of positive numerals gives a positive literal numeral by $C_k C_m=C_{m^k}$. See [note 319](319-phase.md) for the readout.

## What remains after the local simulation

Use [the two-level game and compiler of note 332](332-credit.md). Each raw price is eight times a rank $P(p,w,x,y,a)$ given the phase, three ancestors and the raw label. A zero has price zero. Ordinary nodes have a single paint. Phase 4 and phase 0 each have two game nodes, outer G above inner R. Every outer covers the maximum price M through two raw levels below it, counting itself. The inner covers the same maximum omitting itself. The phase-0 outer at positive a covers at least its parent's inner paint minus $6-a$.

A **gap** is $G>R$ at phase 4. It has raw label 1. A new gap can arise only by activating a phase-4 label 2. In particular a copied W at phase 4 has its outer node reset with no gap. In an earlier subtree copied beside the path, paints can only stay put or rise. The simultaneous raises to a common floor can close gaps but cannot create them. We use no dormant branches.

Here and below **earlier** means to the left. **Later** means to the right. We will repeatedly use this order of phases and letters on a path.

| Phase | 4 | 0 | 1 | 2 | 3 | 4 | 0 | 1 |
|---|---|---|---|---|---|---|---|---|
| Raw label | q | z | v | u | w | x | y | a |

When a phase-1 head a reads the trimmed w, a gap at an earlier x can be in the copy. A child of that gap with raw label 1 may acquire price $8P(0,a-1,w,1,1)$. The entire remaining test is that this price fits under both the gap's inner R and the child's outer paint. It suffices to show

$$
8P(0,a-1,w,1,1)\le R-5 .
$$

Indeed the child's inheritance already gives that much. No other grandchild or deeper increase presents a remaining obligation.

## The new comparisons

At the **birth** of a gap, record the labels $v,u,w$ just before x fires at 2. Define a ceiling K on later phase-1 activations beside that gap by

$$
K(v,u,w)=
\begin{cases}
5 & v=5,\\
w+1 & v=0,\ u=w,\\
4 & \text{otherwise}.
\end{cases}
$$

The [new table](../results/hydra-six.csv) satisfies the local tests and these **494 additional comparisons** over every possible birth window,

$$
P(0,i,w,1,1)<P(4,v,u,w,2)\qquad(0\le i<K(v,u,w)).
$$

The compiler spends B at least the old head price, and a new gap has $R=B-1$. Thus all charges for $a\le K$ fit even under $R-5$, with two units to spare. While a gap survives its inner paint cannot decrease. It is enough to prove the ceiling on a.

Why is the small ceiling needed? For example $P(4,0,0,0,2)=2$, while $P(0,1,0,1,1)=15$. Protecting even an activation at 2 from that particular birth would cost far more than the intrinsic budget. We must either prevent that gap from forming or show the activation cannot arrive beside it.

## Three elementary facts about histories

We spell out the slightly stronger facts used for the numerical extensions. All hold initially on $0006$.

1. Siblings are in nonincreasing order of raw label. We only require this at parents outside phase 4 and at phase-4 parents labelled 2. A zero repeats a residual without changing its root. A positive activation lowers the last label by one and puts unary nodes above a copied earlier family. The copied family keeps its order.
2. Every surviving 6 has only zero-labelled proper descendants. A phase-4 label 2 never has a child 6. A 6 cannot be newly produced by decrement, and zero-only interiors stay zero until the 6 itself fires. A new phase-4 label 2 with a phase-0 child from outside its old interior could only come from activating a phase-3 label 3. That would copy z, which cannot be 6 above a positive head. Copying an existing 2 keeps only its old earlier children. For D the single 6 disappears on the very first move.
3. If $v=0$ has a positive phase-2 child, then $z\le1$. Inspect how the adjacent pair $z,v$ can be introduced or changed. Firing z to create a zero v also leaves $z=0$. Firing v to make it zero creates just a zero child, which can never become positive. When v itself is the copied W, its new parent z is one less than a phase-4 head, hence at most 1. A copy starting higher preserves the pair. Repeating a residual never increases the maximum child label.

All versions of these statements concern occurrences with the indicated ancestors present. The only possible missing entries are in the initial numerical prefix, where positive heads cannot occur.

## Paying across a family of siblings

For $0\le f\le4$ put $C(f)=8P(2,1,1,0,f)$, the future price of a phase-2 child f when a phase-4 label 2 reads a zero v. The table gives

| f | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| $C(f)$ | 0 | 24 | 48 | 80 | 128 |

The following two invariants explain how this cost can be met even if f is an earlier sibling of a much smaller u. They concern actual paints. Computing fresh minimum paints at each step would lose them.

### First invariant. What a zero parent retains

Suppose $q=2$ and z has an earlier sibling of label at least 3. Let $v=0$ have children with largest label $F>0$. Then $z=0$, both paints at z and the paint at v are at least

$$
C(F)+1+F,
$$

and each phase-2 child u has paint at least $C(F)+1+u$.

**Birth.** This situation is created by a phase-0 activation of a 1 under q. It yields $z=v=0$, with a single copied root $u=F$. To see why this accounts for all births, a newly formed q with label 2 above a copied z has no earlier children. Repeating z cannot give it a first earlier sibling of label at least 3 unless z itself is at least 3, excluded by fact 3. Copying v as W would have a new q of label at most 1. Firing v down to zero cannot give it any positive child. Copies at or above q retain the earlier-sibling requirement or drop it, and do not lower the three relevant positions below q.

The trigger at birth has raw window $(F,j,2,1)$ at phase 0, with j any phase-3 label. The table verifies all 16 inequalities

$$
8P(0,F,j,2,1)-1\ge C(F)+1+F .
$$

Both new chain positions keep at least the spent amount minus one, including both nodes representing z. Inner W at the copied u retains at least that much as well. This proves the initial payment.

**Descent.** When a positive u fires, the amount spent is the minimum through the head and the two recent raw ancestors, including both paints of z. It is at least $C(F)+1+u$. The newly decreased u keeps at least $C(F)+1+(u-1)$. No other child has to spend anything. Zero repetitions preserve the bound. Losing the largest sibling can only decrease F, and $C$ is increasing. Internal processing cannot touch the paints of unspent ancestors. This proves the first invariant.

### Second invariant. What survives a change of ancestry

Suppose $v=0$ has largest child label F. Consider any child u with $u<F$ and $u\le2$. If this child contains the following **consecutive** path, its paint is strictly greater than $C(F)$.

~~~text
u → w=u → x=2 → y at least u+3
~~~

Here the child w and the grandchild x can be anywhere among the ordered siblings. The conclusion persists even when the grandparents that financed it are later replaced.

**Proof.** Inspect the first appearance of the condition.

* A phase-2 activation at $u+1$ can leave the equal pair $u,w=u$ over a copy of q. The required path implies $q=2$ with an earlier child of label at least $u+3\ge3$ beside the active z. The first invariant applies before the activation. The new u retains at least the prior $C(F)+1+u$. If the old maximum drops, the requirement only weakens.
* If w itself fires to create the path, the new x equals the new w, so both must be 2. The copied y would be the old z. Fact 3 bounds z by 1 since $v=0$ has a positive child $u=2$. This cannot supply $y\ge5$.
* If w is the copied W of a phase-1 activation, the newly created v has only one child u. Then $F=u$. The same single-child observation applies when u is W of a phase-0 activation. A copy starting at v or higher retains the relevant subtree whenever the condition holds, with no lowering at u. The maximum in a trimmed v cannot increase.
* Neither x nor y can create the condition by decreasing. A new x from its own activation is at most 1. A decrease of y preserves the implication from the old, larger y. A zero only removes or repeats at existing labels.

This exhausts the ways the condition can first hold. The proof does not need the old q to remain present.

## Why the cheap birth cannot have an expensive older argument

Consider a proposed gap with $v=0$ and $u=w\le2$, so $K=w+1$. The active x has label 2. We claim every earlier child of w has all its phase-0 children at most $w+2$ at this birth.

If the claim fails, the earlier x must itself have label 2 by sibling order. Its expensive child has $w+3\le y\le5$ by fact 2. The parent w sees y at distance two. The six corresponding comparisons in the table give

$$
8P(0,w,w,2,y)>C(4).
$$

Thus w has more than $C(4)$ in paint. The active phase-4 label 2 inherits at least that much.

Let F be the greatest child label at v, including the active u. If $F=w$, the highest new child price in the copy of v is at most $C(w)$. The three table comparisons $C(w)<8P(4,0,w,w,2)$ put this strictly below the amount spent. If $F>w$, the second invariant puts the paint of u strictly above $C(F)$. The other two positions, w and the active x, already exceed $C(4)$. Their minimum with the paint of u is again strictly above $C(F)$.

In both cases **every copied child fits**. The compiler either needs no split, or moves the small reserve down under the phase-0 guard as in [note 332](332-credit.md#spending-actual-credit). Neither case makes a phase-4 gap. This contradiction proves the claim. We never examined the subtrees of the expensive children.

## Why the ceiling survives all later copies

Take a gap and give it the K of its birth. In the displayed phase notation it is at x. Follow any surviving copy of that gap. Its w is unchanged. A copy starting at the gap itself resets the guard and ends this history.

Maintain the following statements together.

1. The current v is at most K.
2. At the gap and every x to its right under w, the x and its immediate children y are at most 1. Their children a are at most K.
3. In the current w and in every later w under u, **all** y are at most $K+1$, even under an x earlier than the gap. If w is positive, the external z is at most $K+1$ as well.

At birth the new path is $1,1,v$ beneath w and $v\le K$. There are no later x or later w. For $K<4$ the preceding argument bounds all older y. If w is positive then $u=w>0$ with $v=0$, so fact 3 bounds z. For $K=4$ the older x must be 2, so its children are at most 5. A 6 cannot be the external z above this positive head. For $K=5$ the full phase-0 bound suffices.

Check the possible changes.

* Repeating a residual preserves these bounds. In particular a later copy of w may eventually consume its copy of the gap and return to an **older** x. This is the reason statement 3 covers that older family. Sibling order makes every later w no larger than the tracked w.
* A later w that fires must be positive, so the tracked w is positive too. Such a firing brings in $y=z$, already bounded by statement 3. A phase-4 activation anywhere in these families makes $y\le1$. At or to the right of the gap it makes $y=0$ and brings in $a=v\le K$. A phase-0 activation there makes $a=0$. At an existing a its own activation decreases the label. These cases preserve the bounds inside the indicated families.
* When a phase-1 head copies w with the gap, it acts strictly to its right. Statement 2 gives $a\le K$. In the copy both v and u are $a-1$, and the new external z is the old y, at most 1. The copied w has no later siblings there.
* When a phase-0 head copies u with the gap inside, it comes from a later w. Statement 3 gives its label at most $K+1$. The new v and z are one less than that label. A phase-4 head copying v gives it a new parent z of label at most 1. A copy starting at z or higher cannot change these labels. Copies in which the gap remains in the original branch do not change its ancestors.

The original ancestors cannot fire while carrying this gap. These cases therefore preserve the three statements. At every use of the remaining test the phase-1 trigger is bounded by K, so the 494 inequalities pay for it.

## Conclusion and checks

The initial path with its minimum paint satisfies all the invariants. Each raw step preserves them and compiles to a nonempty finite descent in the [well-founded ordered game](330-guard.md#a-terminating-game-with-room-to-rebuild). An infinite raw run would give an infinite game run. This proves termination and the stated numerical result.

~~~sh
python3 hydra_six.py
python3 -m unittest test_hydra_six test_hydra_guard test_hydra_reserve
~~~

[Prover and invariant checker](../hydra_six.py) · [Game compiler](../hydra_guard.py) · [CSV](../results/hydra-six.csv) · [Tests](../test_hydra_six.py) · [Consequences](334-six.md)

The rank search adds the future charges to the greatest-layer solver of [note 327](327-reserve.md#finding-the-table). A separate verifier checks the local comparisons, all 494 future charges, the monotonicity of C, the 16 initial payments, three small-sibling bounds and six large-label bounds. The state checker can reconstruct K from the current inner paint by taking the largest of $w+1,4,5$ that it can afford. Larger ceilings only relax the conditions. No history log is needed. The unbounded induction, including the reachability arguments, is a handwritten proof. There is no Lean formalization here.
