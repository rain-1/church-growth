# 332. Move the smaller reserve down one edge

The last construction [could get stuck](331-six.md#two-examples-that-separate-the-questions) when an expensive branch sat below a cheap reactivation. We had a way of throwing away the interior and building it again. It worked only when the outer guard could afford **everything** below it.

There is a different way to pay. Keep the entire deep subtree. Put the small paint one edge lower in the proof. Then only a single row of prices decides whether there is room. A reserve carried by a decreasing **sibling** will pay for that row in [the proof of input six](333-termination.md).

## Claim and setting

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$. For $D\,C_6$ the initial application is $X_6\,C_6\,C_6\,C_6$ with $X_0=C_6$ and $X_{i+1}=H X_i$. The operator is the last child of its operand, so the raw tree starts at $0006$. The active path ends at the rightmost leaf. Root depth is zero, phase is $(d-3)\bmod 5$ at depth d, and raw labels in phase p are between 0 and $6-p$. Require zeros at depths zero through two.

At a zero leaf repeat the residual parent a positive finite number of times, six in the indicated calculation. At depth one save the outer numeral application and delete just the leaf. At a positive head a, let W be the third ancestor with its last child removed. Replace a by two successive labels $l=a-1$ above a copy of W. Denote the three raw positions by $L_1,L_2,W$. All of the copy moves down five edges. These rules and the numerical readout are justified in [note 319](319-phase.md).

**Simulation lemma.** With the prices and paint conditions below, every step can be compiled to a nonempty finite descent in the ordered game, subject to a single test at a phase-1 head. This applies to arbitrary compatible paint in the raw bounds. No size bound on the retained subtree occurs in the test. [Note 333](333-termination.md) proves the test always passes from the intended starts. Arbitrary paints without the extra invariants need not pass.

## The finite test

Keep [the comparisons of note 330](330-guard.md#the-finite-certificate). For clarity, $P(p,w,x,y,a)$ is a rank on phase and three raw ancestors followed by the raw occurrence. Missing ancestors and the rank of a zero are zero. The price is $8P$. Write b for the old head price.

1. For a positive activation the new raw prices at $L_1,L_2,W$ are strictly below b.
2. Inside the trimmed W only its children and grandchildren can change price. Any increase must end strictly below b. An increasing grandchild must have (phase, raw label) equal to $(4,1),(4,2)$ or $(0,1)$.
3. For a phase-0 activation of $a\ge2$ every new immediate child price in W is strictly below b. We retain this extra check from the old search.

The table for this note has [2,154 rows](../results/hydra-six.csv) and highest rank 59. The actual choice among tables matters in note 333. These first comparisons suffice for the simulation. The factor eight gives a margin of at least eight units on every strict comparison of prices.

## The ordered game

Use [the terminating game of note 330](330-guard.md#a-terminating-game-with-room-to-rebuild). Its labels are called paints. One can prune anywhere. On the active path one can lower a paint, or contract a unary edge with child at least parent, retaining the parent paint. An active zero leaf repeats its residual parent any finite positive number of times.

For a positive active leaf of paint B take the nearest strictly lower ancestor. Copy the context from there down to the leaf, leaving a hole at the leaf, and give the context root paint $B-1$. In a copied earlier sibling subtree beside the path to the hole, one may raise individual paints to values below B **if its old root paint was below B**. Nest any positive number of these contexts around a terminal zero in place of the old leaf. No original sibling is raised. We use exactly these rules, including the original-root restriction.

We will use two elementary consequences.

* At an active leaf H with a lower ancestor one can prepare any finite nonempty chain of paint $H-1$. Nest that many contexts at H, prune their sides, contract all intermediate nodes into each new root and prune the terminal zero. Every contracted child had paint at least H.
* Let the B leaf have an ancestor A at or above which the nearest lower ancestor lies. Retain the earlier children of A in a copy. We can put any required number c of edges between the B position and the retained copy of A. If the nearest lower ancestor is s edges above A, use $1+\max(0,c-s)$ nests. Contract each extra outer context to one edge as above. In the last copy contract the first $\max(0,s-c)$ intervening nodes. Trim side branches above A and the last child at A. The retained suffix is unchanged except for permitted raises, and fillers have paint $B-1$. When $s=0$, the copy of A itself has paint $B-1$, at least the old paint of A.

## Two consecutive doubled positions

Let M be the maximum **price** over a node and its raw descendants at distances one and two. Let U omit the node itself. Use empty maximum zero. A node at phase 4 or 0 is represented by an outer game node G with one inner node R carrying the children. The other phases use one node with outer and inner paint equal. Root paint is zero.

In every case the outer paint covers M and the inner paint covers U. Let t be the inner paint of the raw parent. In addition require the following.

| Position | Extra outer minimum | Extra inner condition |
|---|---:|---|
| Phase 4, raw 2 | t | $R\ge G$ |
| Phase 4, raw 1 | $\max(0,t-2)$ | If $G>R$, then $G\ge t-1$ and $G>M$ |
| Phase 4, raw 0 | 0 | $R\ge G$ |
| Phase 0, positive a | $\max(0,t-6+a)$ | None |
| All other positions | 0 | None |

A **gap** below means $G>R$ at phase 4. At phase 0 the outer node is free to exceed the inner one since no phase-1 grandchild ever needs a price increase. Initial paint is obtained top down from the minima with $R=G$. Retain both nodes even at zero. There are no dormant nodes.

## Spending actual credit

At a zero head prune its inner leaf if doubled, then lower to zero if necessary. Prune at depth one. Otherwise use the zero move directly for an ordinary parent. For a doubled parent repeat the residual inner node twice, strip the second copy and lower it to zero. This zero repeats the outer guard with its retained inner node. No minimum increases.

At a positive head let H be its outer paint and prune its inner leaf if doubled. Choose the amount B to spend.

* At phases 2 and 4 take the minimum of H and **all** paints on the two preceding raw positions, including both nodes of a doubled position.
* Elsewhere take $B=b$.

We have $B\ge b$ by the minima. The two recent raw ancestors have paint at least B throughout. At a phase-4 activation those two ancestors are single nodes. At phase 2 the grandparent is doubled. Omitting either paint there could make a move illegal.

We normally lower H to B and use the context construction with A the old inner W. But if the new inherited minimum at $L_1$ is at least B, this would leave too little for the top. Only the following preparations are necessary.

**Phase 0.** Here $a\ge2$. The new inherited charge is one smaller than the old positive charge. Prepare two nodes at $H-1$, use the first as the new outer node and lower the second to B. The second will become the new inner node of paint $B-1$.

**Phase 4.** Here $a=2$ and $H\ge t\ge B+2$. The new labels are 1 and 1, both doubled. Test the prices of the **immediate children of the copied W in their new windows**.

* If any price is at least B, prepare two nodes as above. Set $G_4=t-1$ and $R_4=B-1$. This is a new gap. It is legal because $M(L_1)$ sees exactly the three new positions, all cheaper than b.
* If every such price is below B, prepare **four** nodes at $H-1$. Lower the fourth to B for the context move. Set $G_4=R_4=t-1$. Give the phase-0 outer node its required minimum and set $R_0=B-1$. There is no phase-4 gap. The inner node at phase 0 needs precisely W and its children, which all fit. The outer node there also sees its own price below b and needs at most $t-1$ for inheritance.

The second case is the new move. It leaves even the largest grandchildren of W in the copied context. No upper bound on their prices or on deeper prices is needed.

### Checking the retained suffix

Use the second elementary construction from the current B leaf down to inner W, counting game edges after any preparation. The prepared prefix lies above the B leaf and its paints are at least B. Hence the nearest lower ancestor is at or above inner W as required. Bring every node in an eligible earlier sibling under W to at least $B-1$ in the copies. All eligibility tests use the original paints.

Set the new chain positions to the least compatible paints with equal outer and inner paint at doubled positions, except for the preparations above. **At phases 0 and 2 also keep at least $B-1$ at every node of both new chain positions.** This includes an inner node prepared at exactly $B-1$. Keep the supplied inner paint at W. If W is doubled, reset its outer paint to the larger of M and its inherited minimum.

Here is the affordability check.

* For $L_1$ the only cost beyond $B-1$ could be inheritance, already covered. The new $L_2$ needs at most $B-1$ or an old price of a child of W, except for the explicitly prepared high phase-0 outer node. Indeed the inner parent charge passed down by an ordinary preparation is at most $B-1$.
* If an old child price was at least B, every game node from inner W up through the raw parent of W had paint at least B. They saw that child at distance at most two. The copied suffix therefore supplies the full position for $L_2$ whenever it needs those high prices. Its phase agrees with that old parent. If there is no such parent, W was the global root and its children have price zero. The preparation that puts the small inner node at $L_2$ explicitly checks the new child prices instead.
* Inner W covers all old child and grandchild prices and at least $B-1$. Its outer node, if present, has the same available lower bound. A doubled W inherits at most the maximum of $B-1$ and the old child prices. In particular no gap is created by resetting W. Outside the replacement the only new prices visible to an ancestor are below b, which it already covered.

### Checking earlier branches

For an eligible sibling, raising its whole subtree to at least $B-1$ preserves the inheritance conditions. Every inherited function is monotone and at most its argument. A gap that survives these raises has outer paint at least B, so the strict inequality against M persists. Where a parent stays higher than $B-1$, its old children already covered the inherited charge.

For a sibling whose outer paint is at least B, no raise is available. If a phase-4 grandchild of W becomes more expensive, its ordinary parent has paint at least B. The grandchild's outer paint is at least $B-2$ while the increased price is at most $B-8$. Its own inner paint is unaffected by its own price. A phase-0 grandchild that gains price must have raw label 1. Its parent is phase 4. If $R_4\ge G_4\ge B$, both that inner paint and the child's outer paint, at least $R_4-5$, already suffice.

The last possibility is an earlier phase-4 gap, hence a raw 1, under a phase-3 W with label w. The trigger is phase 1 with label a. For each phase-0 child of label 1 the only remaining test is

$$
8P(0,a-1,w,1,1)\ \le\ \min(R_4,G_0).
$$

All deeper prices are unchanged. Only the child's own price enters this test. If it holds, the whole simulation restores the paint invariant. This proves the lemma.

## Seeing the handoff

The [replay](../hydra_six.py) starts with path $00002f021$ for $f=1,2,3$, an earlier zero under f and earlier children 5 and 1 under the 2 at depth seven. Run six steps with multiplicities $1,2,1,1,2,1$. Before steps five and six prune the children at active depths 13 and 12 respectively, in both the raw tree and the game. This is a controlled test of the invariant. The two prunings save a long wait and no claim of reachability from D is needed.

| f | Paint retained by the younger sibling | Price of the older f after copying |
|---:|---:|---:|
| 1 | 150 | 24 |
| 2 | 174 | 48 |
| 3 | 174 | 80 |

In each case the final activation moves the small reserve down one edge. The next note explains why enough paint is always available when this move is essential.

~~~sh
python3 hydra_six.py
python3 -m unittest test_hydra_six.Inheritance.test_handoff test_hydra_guard
~~~

[Simulation](../hydra_guard.py) · [Unrestricted proof](333-termination.md) · [Tests](../test_hydra_six.py)
