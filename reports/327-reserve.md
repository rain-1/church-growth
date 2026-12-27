# 327. Input five terminates

The 61-bit program has a full β-normal form at input five. It is a positive literal Church numeral. So are the results of all five [65-bit relatives](321-domains.md) at five.

The trick is to distinguish **a priority required by the current arguments** from **a priority held in reserve**. A copy can change the former while leaving the latter alone. In particular we can finally handle the impure returns that [must occur](325-boundary.md) after the [2,189-digit sibling count](326-wave.md).

## Term and scope

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, $X_0=C_m$ for any positive m, and $X_{i+1}=H X_i$. Raw label i stands for $X_i$. Each occurrence may carry its own positive seed, inherited on descent. A node with children $u_1,\ldots,u_k$ denotes $u_k(\cdots(u_1 X_i))$. The head is the rightmost leaf.

**Theorem.** Take any finite tree with zeros in its first three layers, counting the root. Give depth d phase $p=(d-3)\bmod 5$. Assume the raw labels satisfy

| Phase | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Maximum | 5 | 4 | 3 | 2 | 1 |

Then its tree calculation terminates and gives a positive literal Church numeral. In the termination argument each repetition count may even be chosen anew as any finite positive integer.

For $D\,C_n$ with $n>0$ the core is $X_n\,C_n\,C_n\,C_n$ with seed $C_n$. Its path has labels $000n$. In particular the theorem applies at five. The arbitrary seed and the freedom to add entire numerical branches are useful for the other programs.

Here is the tree calculation from [note 319](319-phase.md). At a zero leaf at depth at least two delete the leaf and repeat its residual parent as adjacent siblings according to the numerical index. At depth one save the outer numeral application and delete the leaf. At a positive head b, call its third ancestor w and let W be the subtree there with the last child removed. Put $l=b-1$. Replace b by a chain of two l nodes above a copy of W. This implements

$$
X_b\,a\,c\,y = y\,X_l\,X_l\,a\,c\,y.
$$

Every node of W in the copy moves down exactly five levels. The two inserted labels fit the table, including the wrap from phase 4 since then $l=0$. No other positions change phase. These rules preserve the first three layers of zeros. The calculation ends at a single numerical root. Restoring each saved application uses $C_k C_m=C_{m^k}$ for positive indices. This explains the numerical conclusion once we have termination.

## The new rule for a family of returned parents

In a different game use finite ordered forests with natural number labels called paints. The active path ends at the rightmost leaf of the last tree. The following moves are allowed.

1. Prune a subtree anywhere. **Only on the active path**, strictly lower a paint, or contract a unary edge with child paint at least the parent's, retaining the parent paint and the child's children.
2. Remove an active zero leaf and repeat its residual parent any finite positive number of times. A zero component consisting of one leaf disappears.
3. At an active leaf B with a strictly lower ancestor v, use the nearest such v. Copy the context from v down to the leaf with a hole at the leaf. Change its root to $B-1$. In this copy we allow the following changes to earlier sibling subtrees beside the path to the hole.
   * Their roots can be raised to any paint below B.
   * **If the sibling's old root is below B**, each of its immediate children can also be raised to any paint below B.

   Call the resulting context C. Replace the original leaf by $C^{[k]}(0)$ for any positive finite k. No original sibling is raised.

The second permission in rule 3 is new. The restriction on lowering in rule 1 is essential to the proof. A waiting copy cannot lower its root to become eligible for the second permission.

### Why the game terminates

For the proof admit an additional **special move** at B when there is no strictly lower ancestor. Replace the leaf by any terminating tree rooted below B. On the same move allow the two kinds of raises from rule 3 on earlier siblings all along the active path, including earlier components of the forest.

This auxiliary definition is by induction on a bound m for component root paints. In a special move $B\le m$. Termination of a proposed replacement has therefore already been defined at a smaller bound. The maximum component root paint cannot increase. This includes raises on earlier components because their new root paints are below B. Thus the definitions agree on their shared domains.

**Copies lemma.** Any finite sequence of identical copies of one terminating tree T terminates.

Let a be its root paint. Track the group descended from the last copy, including all repetitions of its root. While that group survives, moves in it project to legal moves in isolation. Its component roots stay at most a. Any special move there has $B\le a$. Each earlier surviving copy still has root a. It cannot be lowered while waiting. The root itself is too high to be raised, and **its children are protected by the strict test $a<B$**. Only pruning can change those copies. There are finitely many such prunings, and the last group can make only finitely many moves by hypothesis. Every surviving earlier component is a pruning of T and hence terminates in isolation. Repeat the argument from right to left, using the same root bound a for each surviving original component.

**Root lemma.** Attaching a root of any paint a under a terminating forest F preserves termination.

Induct along the well-founded successor relation from F, simultaneously for all a, with secondary induction on a for lowering the new root. Pruning that root finishes. Contracting it into a single child gives F with its root possibly lowered on the active path. With F empty a special move gives a terminating tree. Removing a zero component of F gives copies of the new root above a successor of F, handled by induction and the copies lemma. Any other move whose restriction remains legal in F uses the induction hypothesis directly.

The remaining case is a positive leaf B with no lower ancestor in F that sees the new $a<B$. The desired context C is a root $B-1$ over F with a hole at B and the permitted raises. Make a special move at B in F replacing it by a zero leaf and making precisely those raises. This is a successor, so putting $B-1$ under the result proves $C(0)$ terminating. Now $C(0)$ is a legal special replacement at the **original** leaf of F. Use the same raises and attach $B-1$ again. This proves termination of $C(C(0))$, and so on for every finite k. Finally insert $C^{[k]}(0)$ by a special move in F with no raises and attach a by induction. This is the ordinary move required.

To finish, induct on tree height. Given termination for forests of smaller height, the root lemma gives it for every single tree at this height and every assignment of paints. For an arbitrary forest at this height, finish the last component's group first. It terminates in isolation. During its finitely many moves earlier components can be pruned or receive finitely many raises on their roots and children. They are still trees of at most the same height, so the single-tree result applies to each of them with its new paints. Continue from right to left. This proves termination for the whole game.

## What the computer must prove

A priority is a function $P(p,w,x,y,b)$ of the phase and the raw labels on the path from the third ancestor to the occurrence, in that order. Pad missing ancestors on the left with zeros. Give every zero occurrence priority zero. Use all possible combinations in the phase bounds, irrespective of reachability.

Put $B=P(p,w,x,y,b)$ for a positive b and $l=b-1$. The first three windows of the replacement are

$$
(p,w,x,y,l),\quad (p+1,x,y,l,l),\quad (p+2,y,l,l,w).
$$

Each must have priority strictly below B. Phases wrap modulo five.

The only other changed windows in the copied W are these, with i and j arbitrary old ancestors.

| Position | Old raw word | New raw word | Condition on new priority |
|---|---|---|---|
| Child of W | $i,j,w,f$ | $l,l,w,f$ | At most old or below B |
| Grandchild | $j,w,f,g$ | $l,w,f,g$ | At most old, except as below |

**One exception.** When g is a 1 at phase 4, its new priority may also be strictly below B. Call this raw occurrence marked. Deeper windows do not change.

The [table](../results/hydra-reserve5.csv) has 744 positive windows and maximum priority 33. The [checker](../hydra_reserve.py) iterates over all positive windows and every compatible pair of trigger and affected window. Zeros need no rows.

| Test | Comparisons | Strict increases permitted and used |
|---|---:|---:|
| New positive chain and copy roots | 1,412 | 0 |
| Copied children | 28,800 | 1,650 |
| Copied grandchildren | 30,600 | 582 |

### Finding the table

Write each constraint as $v\le\max(u,B-1)$, with a missing alternative omitted. Build the order from the top. Among unassigned windows, start by proposing all of them for the next highest layer. A row is already covered if one of its upper bounds comes from an earlier, higher layer. Otherwise its strict alternative cannot justify putting v in the current layer. Delete v if its weak alternative is absent or leaves the proposed layer. Propagate deletions to a fixed point. Give all survivors the same rank and continue on the remainder.

This computes the greatest feasible top layer. Any valid highest remaining class must survive each deletion. Moving all survivors to the top preserves the remaining inequalities because using them as upper bounds only helps. Thus stalling excludes a table in this system. Verification of the saved CSV uses separate loops and does not rely on the search.

## Why these inequalities suffice

For each node let M be the maximum of the **priorities** of itself and all descendants at distances one and two. Maintain a paint A with the following properties.

* The root paint is zero and every paint is at least M.
* Every marked node has paint **at least its parent's paint**.

The second condition is the reserve. It does not feed into the three-layer maximum. Initially take M everywhere and then supply the reserves. A marked node has phase 4 and its parent has phase 3, so reserves never cascade. A painted tree can retain excess paint through subsequent steps.

**Zero move.** Lower the active leaf to zero if necessary. It is unmarked. Use the game's zero rule or prune at depth one. Repeated parents have identical paints. No minimum rises, and all required reserves survive.

**Positive move.** Lower the active leaf to its exact priority B if necessary. If this temporarily spends a mark, b is 1 and the new root at this position will be raw zero. The two immediate ancestors have paint at least B, and the global root is lower. The nearest lower ancestor v therefore lies at distance $3+s$ for some $s\ge0$. Use rule 3 as follows.

* In the copied context, raise every deficient earlier child of w to $B-1$.
* For each such earlier subtree, bring each marked immediate child also up to at least $B-1$ if necessary. This child is a grandchild of w. If its parent's old paint is at least B the reserve already suffices. Otherwise the new permission applies.

These changes use the original paints in the eligibility test. The changes occur only in copies.

**Obtaining the right shape.** Use $1+\max(0,2-s)$ nested contexts. In every copy except the innermost prune side branches along the path and contract all the intermediate nodes into the new root. Each contracted child has paint at least B. Keep the next context. In the innermost copy prune side branches only above w, contract the first $\max(0,s-2)$ intervening nodes into the new root, and retain w with its last child pruned. If $s=0$, w is the new context root itself. This leaves exactly two chain nodes above W. All contractions lie on the active path.

**Checking ordinary paint.** The top chain node can be set to its new minimum below B. The second chain node must also see the immediate children of W. Any new child priority is bounded by the old one or below B. When $s\le1$, v already saw the old children at distance at most two, and its paint was below B. When $s\ge2$, the retained node directly above w saw those children and had paint at least B. Thus the second chain node can also be set to its minimum.

The retained root of W has the old paint if $s>0$ and $B-1$ otherwise, hence at least both the old paint and $B-1$. This covers its changed window and the two layers below it. Each earlier child of w keeps at least its old paint and $B-1$. Each grandchild whose minimum can grow is marked and covered by the rule above. Every deeper window stays fixed. Outside the replacement the only new priorities visible to ancestors are below B, already covered by the old head. Waiting branches need no lowerings.

**Checking reserves.** Only three positions in and around the two new chain nodes need care.

1. A marked first chain node is impossible. A positive phase 4 head was 1 and has just become zero.
2. If the second chain node is marked, keep it at the larger of its own minimum and the first node's minimum. The latter is below B and the construction provides at least $B-1$ here.
3. If the root of W is marked, its paint covers the new second node's minimum. Indeed the only contributions beyond the first three new windows come from W's children. Their old priorities were visible at w, and any increases are below B.

Inside W a marked child can cover any rise of w to $B-1$ by the child raise. A marked grandchild can cover a rise of its parent by the conditional permission. Deeper marks are unchanged because the raised grandchildren themselves are never parents of marks. No other reserve is affected. Only the two new chain nodes may need final lowering, and both are on the active path.

Every raw step has now been simulated by a nonempty finite sequence in a terminating game. This proves the theorem.

## Two small examples of the difference

Take w at depth five below five zeros, with raw label zero. Give it an earlier child T rooted at zero with one child 1. Its last child is the path $002$. The final 2 fires with priority 9. Inside the copy the marked 1 changes window from $0001$ to $1001$ at phase 4. Its priority goes from 1 to 5.

* With just those nodes, T has paint 1. The copied T and its child can both be raised to 8.
* Give T a second child with path $05$. Now T has paint 27. The permission is disabled. But the marked 1 already holds 27 in reserve. The very same change of window costs no increase of paint.

These are two legal saturated test trees. The [old six comparisons](322-forcing.md) cannot all hold on any priority table. The exception changes precisely the kind of comparison needed to escape that obstruction.

## Checks and limits

~~~sh
python3 hydra_reserve.py
python3 hydra_frontier.py
python3 -m unittest test_hydra_reserve test_hydra_phase test_hydra_forcing
~~~

The [tests](../test_hydra_reserve.py) carry the same paints across steps, replay the moves, check the two examples and reject illegal raises. A deterministic audit checks 5,250 steps including prefixes from the six core shapes at repetition count five, the pending heads from note 322 and 2,500 generated saturated trees. An additional index-one control completes in 969 steps. The general proof is handwritten, with a machine-checked finite priority table. No formalization in Lean or execution of the entire input-five run is claimed.

At height six the phase 4 bound is 2. A marked 1 could be born in the first chain position. Its parent might carry paint far higher than the trigger. The argument for spending a mark at its last activation would then need a new case. The same search with just the old exception stalls at six. This leaves input six open.
