# 346. What survives when a three fires?

A 2 produces two 1s. A 3 produces two 2s. One of those 2s is in exactly the right place to turn **a computed value into a new argument position**. The mechanism then repeats at every height.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Set $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{j+1}=H X_j$, $n\ge4$. For an application tree V on the atoms $X_j$, count the saved outer M applications on $V M M M$ by $\nu(V)$. This is finite by [340](340-paths.md).

**Theorem.** For every $\alpha<\Lambda$ of [345](345-klammer.md), the code C below satisfies

$$
 \nu(C(\alpha)\,V)\ \ge\ F_\alpha(x)\qquad(2\le x\le\nu(V)).
$$

All levels through i use raw labels at most $i+2$, regardless of the nesting of the ordinal positions. In particular 1s and 2s suffice for every fixed ordinal below the large Veblen ordinal. **A 3 gives its diagonal.** [347](347-levels.md) extracts all the necessary levels from D.

## The moves we may use

A tree $a[t_1,\ldots,t_s]$ means $t_s(\cdots(t_1 X_a))$. Use the [contextual projection theorem](342-projection.md). In proving a lower bound we may prune child subtrees and lower labels anywhere, retaining all other edges and sibling order. Follow last children to the active leaf.

* A zero at depth at least two repeats its remaining parent n times.
* A positive h with three arguments expands to two nodes labelled $h-1$ over a copy of the third ancestor without its last child.
* A positive leaf with three arguments can instead be spent as a fan. Lowering to 1 and applying the one-mark projection allows up to $n^{\nu(Y)}$ repetitions of the residual parent, where Y is that third residual ancestor.

In particular $\nu(Y)$ is at least the number of earlier children there. For request x use $f(x)=2x+4$ copies per fan. The budget suffices when $\nu(Y)\ge x$. Only the fans use a derived inequality. The other repetitions and expansions are β steps after the indicated prunings.

## Two fields in each header

Start from [the finite-slot code](343-slots.md). Use a root 1 and a final spare leaf 1 on each list, group and principal summand. A group just lists its contents and may be deleted when empty. A principal item has its nonzero positive slots first, in descending order, followed by the items of the final argument. Use a header R for a slot with position p and entry a at level i. Put $h=i+2$. Write S for a bare 1 and U for the item $1[S]$ representing one.

~~~text
Q = h[items of p, S]
R = 1[Q, items of a, S]
~~~

The root of Q is the **only** part of the list for p that has to remember h. When p is one there is also a compact form Q consisting of the bare h. The label is retained until the point where it is fired. The two forms are interchangeable in the proof of the bound, with separate rules below.

A principal spelling can collapse to one of its arguments or positions. If it equals its final argument, delete the headers and group the remaining items. If it equals an entry, keep the corresponding header, remove Q and group the contents. If it equals a position, retain just that header and Q, lower Q's root to 1 and use the resulting parentheses. In this case Q cannot have been compact since 1 is not fixed by a position diagonal. Every one of these operations preserves edges. An empty higher prefix with final argument zero denotes 1 at every base.

## Common steps

A spent node lacks its spare. A returning internal result is a ready node with an extra disposable S at the end of its child list. Spending this extra as zero makes n ready copies, enough to retain an updated child, make a spare and make a disposable one level up. The original root of the edited node survives. In particular an edit of Q preserves h even when its value becomes zero.

Begin with the outer list spent. The following steps use the same code as [343](343-slots.md#operating-on-a-list).

* To remove the last one, use the child of U as zero. Its copies give the restored spare and disposable. Inside parentheses remove the one in the last group first, then spend the returned disposable as zero and rebuild. Delete vacuous groups. For an **outer** successor use a fan at the last repetition and append x zeros after the restored spare. With predecessor code B this gives $(M^{[x]} B)V=_\beta B^{[n^x]}V$.
* To descend into a limit group or limit final argument, fan on its spare and edit the last spent copy. Return by spending the extra as zero, pruning the old copies and restoring spares. Normalize any absorbed expression.
* To replace a last $\omega^{b+1}$, fan on the item's spare, remove the final one in the last copy, and fan on its disposable. Keep x ready copies for $\omega^b x$, a spare and a disposable.

These steps leave any earlier items and unedited headers alone. They require no interpretation of the higher raw label. The new case is an item with at least one header and final argument b zero or successor.

## Compute the entry and the position separately

Call the current spent list node P, its last principal item A and A's last header R. For an active request x, set

$$
 c=a\langle x\rangle,\qquad q=p\langle x+1\rangle .
$$

We must implement x rounds if a and p are both successors, one otherwise. Fan on A's spare. In each round operate on the last untouched spent A.

1. Delete the final argument to expose R. Fan on R's spare. Recursively step the entry of the last spent R at x, retaining its original Q. Fan on the returned disposable to obtain ready headers with position p and entry c. Reserve one if c is positive.
2. Take the last ready header and discard everything after Q. With a full Q, fan on its spare with request $x+1$. Step that last spent position at $x+1$. Spend its returned extra as zero. Retain one ready position of value q if positive. From a different copy keep just the high root h. With compact Q the predecessor is zero and the bare h is already available.
3. Trim the last R to a trigger $1[Q',h]$ if $q>0$ or $1[h]$ otherwise. Here Q' still has root h. Fire the final h. The resulting path has five edges.

~~~text
P — A — trigger — (h−1) — (h−1) — P'
~~~

Earlier headers of A and the chosen ready header for c remain available. P' is a copy of P excluding the last A. Each new round therefore receives the **original p and a** from another untouched copy. The calculations of q and c do not interfere. At most x rounds consume the $2x+4$ copies.

**Budgets.** A fan descending into an item sees V at the outer level, or at least x earlier siblings of the current list at an inner level. Both fans on R see P with at least $f(x)-x$ earlier copies of A. The position fan sees A with at least $f(x)-1\ge x+1$ earlier copies of R. The subsequent recursive call has $f(x+1)-1$ earlier copies of Q. Thus even a long chain of nested position requests increasing by one is funded. The remaining return steps are ordinary zero repetitions. This verifies the budget at the point where each derived move is used.

## The return journey

Make the seed of [345](345-klammer.md#actual-sequences) in the deepest P'. Discard its old prefix. There are still at least four untouched copies. For zero use a spare and disposable. For one use an additional copy trimmed to U, possible because the spent A has a header. For $b=b'+1$ take the predecessor of the final argument in the last A and use ordinary repetition to obtain the previous item, U, spare and disposable. This includes the case where the previous item collapses to a position.

Let t be the returning value. Climb the five edges in reverse order. At each edge spend the disposable as zero and rebuild the next node with a fresh spare and disposable. Intermediate copied P nodes group results, with the original prefix restored only at the original P. Each round must implement $d_q(G_c)(t)$, with the higher entries of A included in G.

**Positive q.** Group t through both decremented nodes. The trigger retains Q' and becomes the header at q, with entry t. Omit it for zero t. Retain the higher headers and the stepped entry c if nonzero. The final argument is zero. This is precisely $E_q^t(G_c)(0)$.

**Zero q, with an earlier or stepped header remaining.** The trigger and both links group t as the new final argument. The same applies with no remaining headers at level zero, giving $\omega^t$.

**Zero q, no remaining header, level $i>0$.** Here we need $f_i(t)=T_{i-1}(t)$. The seed is positive since $p=a=1$ and remains positive. Restore the link next to P' as a group for t. At the second link **keep its label $h-1$**. It is now a position with value t at level $i-1$. Repeating it gives four usable copies. Keep one full position, a second trimmed to U, a third as spare and a fourth as disposable. Thus the trigger becomes a header whose position is t and whose entry is one. Restore A with that header and final argument zero. Its value is exactly $T_{i-1}(t)$, including any subsequent absorption.

This last case explains the importance of the decrement. With $h=3$ we obtain the 2 needed for a position at level zero. With $h=4$ we obtain a 3, which can later fire and create a 2. At every level the returned **tree**, however large, is the position. We do not have to reconstruct the tree from its numerical value.

For example, write $L_1$ with a compact 3. At request three, the successive returns from seed 1 are

$$
 T_0(1)=\varepsilon_0,\qquad
 T_0(\varepsilon_0),\qquad
 T_0(T_0(\varepsilon_0)).
$$

Even the second position is transfinite. Editing it in the next ordinal step requires a recursive computation of its own.

## Why this proves a numerical lower bound

The edit terminates by structural recursion on proper parts of the given finite syntax. Each round uses fresh copies of the original parts and only finitely many return steps. After removing the outer disposable at a limit, we have exactly a code for the specified branch, possibly with extra parentheses. At a successor we have at least x iterations of the predecessor code. At zero every operator increases $\nu$ by at least one by [342](342-projection.md#correction-to-the-count-in-note-316).

Now induct on the ordinal label, simultaneously over all allowed parentheses, full or compact positions and trees V. Use the same x at limits. At a successor use each lower bound attained as the request for the next call. The actual count always affords it. Unused calls only increase the observation. This proves the theorem without assuming pointwise monotonicity in ordinal indices.

## Replay

~~~sh
python3 -m unittest test_hydra_klammer.Compile
python3 hydra_klammer.py
~~~

[New compiler](../hydra_klammer.py) · [Shared finite code](../hydra_veblen.py) · [Checked moves](../hydra_projection.py) · [Tests](../test_hydra_klammer.py)

The seeded run starts from 250 sums, reusing the actual returned trees for up to three steps. It checks 725 transitions, including 2,191 full position edits and 555 returns that turn a value into a lower-level position. The raw checker validates ordered pruning, budgets and genuine moves. The arithmetic and annotation layers share the normalization routine. These tests are a finite audit. The universal claim rests on the handwritten proof.
