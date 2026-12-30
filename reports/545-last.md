# 545. A taller leaf must come last

[Depth bounds](540-context.md) · [Lean proof](../Church/LastLeaf.lean) · [Why the fifth position matters](544-restart.md) · [Replay](539-replay.txt)

Can we collect the taller leaves of [540](540-context.md#what-would-break-it) under one parent, then apply the Church numeral equation backwards? **Before the first use of the reverse numeral equation, even two such siblings are impossible.** We can go further and allow the equation repeatedly, provided we restrict one other kind of fold.

Take $H=\lambda g a b y.y\,g\,g\,a\,b\,y$, $M=C_n$, $X_0=M$, $X_{j+1}=H X_j$. Start with $X_h M M M$ at $h\ge5$, $n\ge2$. The 61-bit program $P=\lambda m.m\,H\,m\,m\,m\,m$ has $h=n$ on input $M$. Our convention is ordinary full β-normalization without η. Here we study an overapproximation of projection edits on the tree, including operations that need not preserve an answer. The conclusions constrain this approach to lower bounds.

**Follow-up.** [546](546-folds.md) reaches the exceptional siblings using unrestricted mixing of both inverse equations. The restricted results here still apply.

## The two equations

The application $f\,a$ appends $f$ as the last child of $a$. A leaf of label $j$ denotes $X_j$. The two equations are

$$
X_{j+1}\,A\,B\,Y =_\beta Y\,X_j\,X_j\,A\,B\,Y,
\qquad M\,A\,B =_\beta A^{[n]}B .
$$

Begin with the edits of 540 in all application contexts. Allow pruning, lowering, both directions of the first equation and the forward direction of the second. Even the more general replacement $X_j A B\to A^{[k]} B$ with arbitrary $j,k$ is allowed in the structural proof. We call the backward direction of the second equation **grouping**. It replaces $n$ equal consecutive children by one copy with an extra zero attached.

For depth $d<3$ put $c_d=0$. Otherwise put $c_d=h-((d-3)\bmod 5)$. An exceptional child has label strictly above the internal cap $c_d$ at its own depth. By [540](540-context.md) it must be a leaf. The interesting depth is $7\bmod 5$ starting at seven, where the leaf can have label $h-3$ but an internal node may have at most $h-4$.

## Before grouping

**Theorem 1** ([`last`](../Church/LastLeaf.lean)). In every reachable tree, an exceptional child is the last child of its parent.

**Proof.** Call a list low if all its child roots respect their internal caps. At every application $f\,a$ require the list of earlier children of $a$ to be low. Apply this recursively to both subexpressions. This is `Clean true`.

A contextual edit cannot increase the root of its entire redex. It also takes a low list of immediate children to a low list. In particular a positive fold changes a child three edges down, leaving the immediate child root fixed. These two observations propagate the condition under arbitrary surrounding applications.

Repeating a residual parent preserves the rule because that parent was internal before the operation. Hence its root meets its internal cap, even if it becomes a leaf. A positive expansion adds two unary links and moves a copy down five edges. No cap decreases under that shift. The backwards operation can create a high leaf only as the last child in the list it edits. Its earlier siblings were low already, since the two-link subtree occupied that same position. Lowering and pruning preserve the condition. The initial unary path satisfies it.

In particular, the abstract counterexample to local preservation in 540 with $n$ copies of the high leaf at depth seven is unreachable by those edits. The **first grouping** always respects the internal cap.

## After grouping

Grouping can attach a zero after a child, so we use a weaker condition. At $f\,a$, require the earlier children to be low only when the root of $f$ is positive. Equivalently, **every child after an exceptional one must have root zero**. This is `Clean false`. It still excludes two exceptional siblings, even with other siblings between them.

**Theorem 2** ([`bounded`](../Church/LastLeaf.lean)). Start with any derivation from Theorem 1. Now allow arbitrary grouping of two or more equal children, as well as all previous rules, with the following restriction. The backwards positive equation is unrestricted at $j\ge1$. At $j=0$ it is allowed whenever the earlier children of $A$ satisfy the internal cap at every possible redex depth, for instance when $A$ is a leaf. The internal and leaf bounds of 540 and the weaker condition persist throughout.

**Proof.** If the repeated root is positive, the last copy has an equal earlier sibling, so the weaker condition bounds their common root. A zero root already meets its cap. Thus the grouped copy can become internal safely. The new child on it is zero, so it imposes no low-list requirement. This proves `single` and `inverse`. Forward repetition still repeats a root within its cap. The other rules preserve the weaker condition by the first proof, except that a backward positive fold now needs a reason why the earlier siblings of $A$ are low. For $j>0$ the two-link subtree already has a positive root there. For $j=0$ the guard supplies that reason. The `Law.op` and `Law.arg` lemmas check both application contexts.

## The remaining escape is very specific

The [`exception` theorem](../Church/LastLeaf.lean) gives an exact **local** test. With the redex rooted at depth $d$, folding $Y\,M\,M\,A\,B\,Y$ to $X_1 A B Y$ preserves the weaker condition if and only if the children already in $A$ have roots at most $c_{d+3}$. They are the earlier siblings of the newly created 1. The global guard in Theorem 2 is sufficient. The local test can be applied at the actual depth.

Thus a first failure of the weaker condition in the fully mixed system would need an existing exceptional child, a later subtree $0[0[Y]]$ at the same parent and an identical $Y$ at the third operand. This explains why adding a single bare zero by grouping is insufficient. We have no construction of this configuration and no impossibility proof for all mixed sequences. Neither theorem bounds arbitrary β-conversion or decides the growth of $P$ at equal input.

~~~sh
lake build Church.LastLeaf
lake env leanchecker Church.LastLeaf
bash replay-lean.sh
~~~
