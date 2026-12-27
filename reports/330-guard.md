# 330. Two reserves for a reactivated parent

A single reserve solved [input five](327-reserve.md). At six a protected 2 can fire and leave a 1 that still needs protection. One paint may be too high to reach the arguments that the 2 must copy, yet too low to protect the future 1. We can put **two game nodes at the same raw position** and spend their paints separately.

The second idea is that a single leaf of paint H can stand for **any finite ordered tree** whose required paints are below H. This lets a proof forget a whole branch in a copy, then reconstruct it on demand.

**Result.** For the height-six bounds below there is a terminating guarded calculation. It either finishes with a numeral or reaches a specific collision between the two reserves in finitely many steps. [Note 331](331-six.md) rules out that collision for five infinite families and proves a necessary behaviour of the actual input six. Termination of the actual input six remains open.

## The program and its game

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$ for a positive Church numeral. With five positive indices, define

$$
X_{p,0}=C_{n_p},\qquad
X_{p,h+1}=\lambda a b y.\ y\,X_{p+1,h}\,X_{p,h}\,a\,b\,y.
$$

Subscripts wrap modulo five. The initial application is $X_{0,6}\,C_{n_4}\,C_{n_3}\,C_{n_2}$. All five indices equal to six give the core of $D\,C_6$.

The operator is the last child of the operand. The root has depth zero, depth d has phase $(d-3)\bmod 5$, and the active path goes to the rightmost leaf. The initial raw path is $0006$. More generally allow any finite tree with zeros in the first three layers and raw labels at phase p between 0 and $6-p$. A label is the height of the corresponding X.

* At a zero leaf, delete the leaf and repeat its residual parent as adjacent siblings any positive finite number of times. Use the zero's index for an actual term. At depth one save the outer numeral application and delete just the leaf.
* At a positive leaf a, let w be its third ancestor's label and W the tree there with its last child removed. Replace a by two successive labels $l=a-1$ above a copy of W. Write the new path as $L_1,L_2,W$.

The positive move is the defining β expansion of X. The copy moves down five edges. It keeps its phases, and both new labels fit the bounds. Indices chosen independently at different steps give a stronger tree problem. With the specified fixed indices, finishing at the numerical root gives a positive literal numeral after restoring the outer applications using $C_k C_m= C_{m^k}$ for positive indices. See [note 319](319-phase.md) for the readout.

## A terminating game with room to rebuild

The auxiliary game uses natural-number paints. We recall the rules because the difference between an active path and a waiting branch matters.

1. Prune a subtree anywhere. On the active path only, strictly lower a paint, or contract a unary edge if the child's paint is at least the parent's. The parent keeps its paint and takes the child's children.
2. Remove an active zero leaf and repeat its residual parent any finite positive number of times. A zero component consisting of one leaf disappears.
3. At an active leaf B with a strictly lower ancestor, take the nearest such ancestor v. Copy the context from v down to a hole at B and give the copy root paint $B-1$. Along the path to the hole take any earlier sibling subtree whose **original root** has paint below B. In the copy we may raise any of its nodes to any paint below B. Use the resulting context C to replace the original leaf by $C^{[k]}(0)$ for any positive finite k.

**Termination lemma.** This extension of [the ordered game of note 327](327-reserve.md#why-the-game-terminates) terminates. The change in rule 3 permits raises arbitrarily far below the eligible sibling root. Here is why the proof there still works.

Admit the same auxiliary special move when no ancestor is lower. Replace B by a terminating tree rooted strictly below B and permit these same raises on earlier siblings along the path, including earlier components. This definition uses induction on the bound for component root paints, since special replacements have strictly smaller root bound. A group of identical copies of a terminating component of root paint a terminates. While the last copy's group survives, special moves in it have $B\le a$. Each earlier surviving copy still has root a. It cannot lower that root while waiting, so the eligibility test protects **its entire interior**. Only finitely many prunings outside the last group can intervene. Repeat from right to left.

For a terminating forest F, attaching a root of any paint preserves termination. Induct along successors of F, secondarily on the new root paint. A zero repetition uses the identical-copies claim. Contraction at the root gives the child forest with a possible lowering. Pruning, lowering, the empty forest and moves already available in F follow directly. In the remaining case the attached root is the nearest lower ancestor of B. Make a special move in F with the prescribed raises and replacement zero. Attach $B-1$ by induction to obtain termination of $C(0)$. That gives another legal special replacement at the original leaf in F. Repeat to obtain termination of every $C^{[k]}(0)$, then use it in F without raises and attach the original root. This argument allows the same raises at every depth in the copied siblings. Finally induct on height, first for single trees using the root argument, then across a forest from right to left. Special raises in waiting components change no shapes, so the height induction applies to each when reached.

### Regeneration lemma

An active leaf of paint $H>0$ with a lower ancestor can generate any prescribed nonempty finite ordered shape uniformly painted $H-1$.

First make a chain of k nodes of paint $H-1$ ending in a zero. Nest k contexts at H. Within each, prune side branches and contract the path into the new root up to the next context or terminal zero. Every intermediate paint was at least H. Pruning the zero already gives a chain of any desired length.

For a branching shape use one chain node per level and **keep** the zero. At each depth let the width be the largest requested number of children of an individual node at that depth. Working upwards, the zero repeats its residual parent enough times to supply this width one level up. Whenever another higher level remains, make one spare copy on the right, prune its children and lower it to zero if necessary. It now repeats the next parent, with all the retained copies inside. At the top omit the spare. Prune the resulting regular tree to the desired shape. All lowerings and contractions were on the active path. The number of moves can be large but is finite.

## The finite certificate

Let $P(p,w,x,y,a)$ depend on the phase and the last three raw ancestors followed by the raw label. Missing entries on the left are zero. Zeros have priority zero. For positive heads require each new priority in

$$
(p,w,x,y,l),\quad (p+1,x,y,l,l),\quad (p+2,y,l,l,w)
$$

to be strictly below the trigger $P(p,w,x,y,a)$. The remaining changes of window inside the copy are exactly these.

| Position | Old | New | Permitted increase |
|---|---|---|---|
| Child of W | $i,j,w,f$ | $l,l,w,f$ | Only to strictly below the trigger |
| Grandchild of W | $j,w,f,g$ | $l,w,f,g$ | Only to strictly below the trigger, and only at the three pairs below |

The exceptional pairs (phase, label) are $(4,1),(4,2),(0,1)$. Add one stronger inequality. When $p=0$ and $a\ge2$, **every new child priority** must be strictly below the trigger, even a nonincreasing one. This buys a spare position in the construction below.

The [table](../results/hydra-guard6.csv) has 2,154 positive windows and maximum rank 58. Synthesis uses the greatest feasible top layer algorithm of [note 327](327-reserve.md#finding-the-table), with the three exceptions and the extra strict rows. A separate enumeration checks the following pairs across the entire phase bounds.

| Test | Comparisons |
|---|---:|
| Positive chain nodes and copy roots | 4,787 |
| Copied children | 189,000 |
| Copied grandchildren | 196,200 |

There are 3,156 increases at $(4,1)$, 2,940 at $(4,2)$ and 2,079 at $(0,1)$. We now have a table using precisely the two exceptional **labels** required by [note 329](329-lift.md). A table by itself gives no termination theorem.

## How to spend two reserves

Use prices $8P$ so that every strict decrease in rank releases at least eight units. For a raw occurrence let M be the maximum price of itself, its children and its grandchildren. Let U be the same maximum omitting itself, with empty maximum zero. These quantities use raw prices only.

A usual occurrence has one game node of paint at least M. A phase-4 occurrence has two game nodes, an outer guard G with just one child R, which holds the children. Require $G\ge M$ and $R\ge U$. Call the inner paint of a usual occurrence its single paint. Let t always mean the **inner** paint of the raw parent. Use zero paint at the global root.

| Phase and raw label | Additional minimum for the outer paint |
|---|---|
| 0, positive a | $F(t,a)=\max(0,8\lfloor t/8\rfloor-8+a)$ |
| 4, label 2 | $t$ |
| 4, label 1 | $\max(0,t-2)$ |
| All other positions | 0 |

Require $R\ge G$ except at a phase-4 label 1. There we may have $G>R$ only if $G\ge t-1$ and $G>M$. We call this a split guard. Initially use the least allowed outer paints from the top down with $R=G$. Retain surplus through later moves.

There is also a **dormant** form for phase-4 label 1. Keep only the leaf G if $G\ge t-1$ and every price throughout its raw subtree is strictly below G. When the path enters this occurrence, use regeneration to build its whole two-node representation uniformly at $G-1$. It covers every intrinsic price, all internal reserves cost at most the parent, and the top still has its required $t-2$. This explains the two different offsets. Reconstruct before simulating the next raw move, including when the raw node is itself the head.

For [one restricted family](331-six.md) we use a quiet version. There are no inherited minima at phase 4 and always $R\ge G$. Use it only when a phase-0 positive move never copies a positive phase-4 grandchild of W. This removes exactly the comparisons that needed the phase-4 inheritance.

## Simulation of a raw move

**Zero.** If the head is doubled, prune its inner leaf. Lower to zero if necessary. At depth one prune. With an ordinary parent use the zero move directly. With a doubled parent use it to create two copies of the residual inner node, strip the second and lower it to zero. Now the next zero move repeats the outer guard with its retained inner copy as many times as required. All retained requirements persist or decrease.

**Positive.** Write $B=8P(p,w,x,y,a)$, H for the current outer head paint and t for its parent's inner paint. Both recent raw ancestors cover B with all their game nodes. Prune the inner leaf of a doubled head. Check the inherited minimum of $L_1$, using the unchanged t.

If that minimum is below B, lower the head to B as needed. Otherwise we must prepare a prefix. There are just two cases.

* Phase 0 with $a\ge2$. The new minimum from F is at least B. It is at most $H-1$ since positive F drops by one. Generate two nodes at $H-1$, keeping the first for $L_1$ and lowering the second to B.
* Phase 4 with $a=2$. Then $H\ge t$ and $t-2\ge B$. Generate two nodes as above. Reserve $t-1$ for G at $L_1$ and use the B node for the remaining construction. It will become $R=B-1$. The prices of $L_1,L_2,W$ are all strictly below B, as required for the gap.

There is a useful shortcut in the second case. If the peak price in the entire new branch is below H, regenerate that branch immediately at $H-1$ and finish the step. When W has no earlier children this is just a chain of four game nodes. The general shortcut can be disabled for comparison.

**Getting the context right.** Start at the current B leaf. The path up through the two recent raw ancestors and any prepared prefix has paints at least B. The global root has paint zero. The nearest lower ancestor v is therefore at or above the old **inner** node of W. Write s for the number of game edges from v to that node and c for the number needed from the current B position to the desired new inner W. The prepared prefix is already in place when computing c.

Use $1+\max(0,c-s)$ nested contexts. In every copy except the innermost, prune sides and contract intermediates to give one edge to the next context. In the last copy, contract the first $\max(0,s-c)$ intervening nodes. Retain the suffix down to inner W, removing sides above W and its last child at W. This leaves exactly c edges. The contracted intermediates were at least B. All positions provided by this construction have at least $B-1$, and the retained inner W has at least its old paint. When $s=0$ it is the new context root.

**Paying for the chain.** Let f and g denote children and grandchildren of the trimmed W. Use the minimum compatible paints on the new positions, except for the specified split, and keep the constructor's paint at inner W.

1. The minimum M at $L_1$ is below B. Its inherited cost has already been covered.
2. The only possible costs at $L_2$ beyond $B-1$ come from old prices of f. In the old tree the position just above W has the same phase as $L_2$. Both of its game nodes, if doubled, covered those prices. The intervening outer W, if doubled, covered them too. Thus if any such price is at least B, v lies strictly above those nodes and the required suffix is retained. The suffix aligns because the phases agree and doubling depends only on phase. The one case where $L_2$ itself is rebuilt at $B-1$ by preparing an ordinary $L_1$ is the phase-0 split. The extra strict child inequalities cover exactly this case. Inherited costs are at most the inner paint of $L_1$, which is below B, including in the phase-4 split.
3. At W the old inner paint covered the old f and g prices. Their increases are below B. If W is doubled, the outer node also needs its own price below B and possibly the second node's paint. A second node above a doubled W has phase 3, with no inheritance, so its paint is bounded by the maximum of $B-1$ and the old f prices. Both W nodes cover that bound. The same bound covers the phase-0 inheritance when W is ordinary and $L_2$ is doubled. This also shows that a rebuilt guard over W needs no new gap.
4. The only changed raw prices visible above the replacement are below B. The old head was visible there. Consequently even an existing strict inequality $G>M$ there is preserved.

### Earlier siblings and the exact stopping condition

Lift the following changes into the copied contexts before the contractions. Inside an earlier child of W whose outer paint is below B, raise **every** game node there to at least $B-1$. This is permitted by the original-root test. Internal reserves still hold since each inherited function is monotone and at most its argument. If a split survives, its G was already at least B, so the strict inequality still holds. A dormant leaf stays valid as well. If it was low, its old peak was strictly below its old paint and the new prices are at most $B-8$. A changed external parent at W has kept its old inner paint or risen only to $B-1$.

Now consider an earlier child whose outer paint is at least B. There is no permission to raise anything there.

* Its own price and any increased child price fit under its outer paint. Deeper raw windows are unchanged.
* A phase-4 grandchild that gains price has an ordinary phase-3 parent of paint at least B. Its outer paint is at least $B-2$, covering the new price of at most $B-8$. The inner paint does not need to cover the node's own price. A split or dormant guard keeps the needed strict inequality. The quiet hypothesis excludes this case.
* A phase-0 grandchild that gains price has raw label 1. Its phase-4 parent has guard $G\ge B$. If $R\ge G$, the child's paint is at least $F(R,1)\ge B-7$. Both R and the child can cover the change. A dormant parent is also safe since any increased price is below G.
* The remaining possibility is a phase-1 trigger, a phase-3 W, and an earlier phase-4 raw 1 with $G\ge B$ and $G>R$. If its raw 1 child has paint A, check the **new price of that child** against $\min(R,A)$. Other contributions to the two minima were already covered. If it costs too much, prune the copied inner node and leave a dormant guard, provided the peak in the copied raw subtree is strictly below G.

Otherwise stop with **Blocked**. This last test is the only obstruction. At such a collision the newly expensive child is still cheaper than G. Every price up to distance two from the guard is strictly below G by the split invariant and the limits on increases. Therefore some price **at least three raw edges down** must be at least G. A shallow expense and a deep expense have to coexist in the same waiting subtree.

Every successful step uses a nonempty finite sequence in the terminating game. In particular there is no infinite raw run that keeps passing these checks. This proves the guarded claim. A collision stops the proof search only. It supplies no evidence of divergence.

## Reproduction and limits

~~~sh
python3 hydra_guard.py
python3 -m unittest test_hydra_guard test_hydra_reserve test_hydra_lift
~~~

[Prover](../hydra_guard.py) · [Game and solver](../hydra_reserve.py) · [Regression tests](../test_hydra_guard.py) · [Applications and counterexample](331-six.md)

The proof of well-foundedness and the simulation are mathematical arguments. The Python checker exhausts the finite comparisons, reconstructs the table and replays individual descents. Keep the paint returned by each step. Resetting it to a fresh minimum between steps loses the proof of a single descending sequence. No Lean verification or exhaustive execution of the input is claimed.
