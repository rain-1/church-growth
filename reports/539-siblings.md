# 539. Three high frames in one copy

[Lean ordinal proof](../Church/Clusters.lean) · [Compiler](../hydra_siblings.py) · [Independent replay](../check_buchholz.py) · [Buchholz branches](352-branches.md) · [Original staircases](353-stairs.md) · [The first generator](533-branch.md) · [The same-input question](537-gap.md)

A bare high leaf can wait at the side of a lower calculation. If that calculation disappears in a repeat, the leaf is still there. When three consecutive high constructors have to act together, a single raw move copies the entire required context. Shorter runs use the waiting leaves to make the same move.

## Result for the 61-bit program

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply the Church numeral $M=C_n=\lambda f x.f^{[n]}x$ separately. Use full β-normalization without η and write $p(n)$ for the literal output index at positive inputs. Let $s$ count the saves in the [terminating run](356-reserves.md). Thus $p(n)=n^{n^s}$. Write $L(n)$ for the shortest ordinary β-reduction to this full normal form, counting one contracted redex per step.

For $n\ge5$ put

$$
i=n-4,\qquad m=n^n,\qquad b=n^m,\qquad N=n^{b-1}.
$$

With the [branch convention of 352](352-branches.md), put

$$
B_i=D_0 D_i0,\qquad C^*_i=D_0D_iD_iD_iD_i0.
$$

**Theorem.** For every $2\le x\le m$,

$$
\boxed{(F_{C^*_i})^{[N]}(x)\le n^s<L(n).}
$$

The row in [533](533-branch.md) had one $D_i$ inside the outer $D_0$. Here there are **four**. In fact one call at the new row starting at $n$ exceeds even the previous successor estimate with two further powers of $n$. We prove this below. The row still lies strictly below $B_{i+1}$. In particular this does not settle $p(n)$ against $E(n)=F_{B_n}(n)$.

[543](543-fourth.md) extends the grammar with bare fourth terminals. [544](544-restart.md) shows how the same parent can restart a whole four-frame calculation.

## Basic moves

Write $X_0=M$, $X_{j+1}=H X_j$ with $H$ the operator inside $P$. The tree $j[t_1,\ldots,t_r]$ means $t_r(\cdots(t_1 X_j))$. Call the bare leaf 1 a spare and denote it by $S$. Write $\nu(V)$ for the number of saves on $V M M M$. We use the [contextual projection rules](342-projection.md), which can only lower this count.

* Delete subtrees and lower labels, keeping all remaining edges and sibling order.
* On the last-child path fire a positive leaf $j+1$ at depth at least three. Replace it by $j[j[Y]]$, where $Y$ is the third ancestor with the active child removed. All three original arguments remain.
* At the same leaf we can instead use a fan. Delete the leaf and repeat its residual parent up to $n^{\nu(Y)}$ times as consecutive siblings. The [fan proof](../Church/Fan.lean) works in any application context.

All these rules hold at any base $n\ge2$. Every tree has save count at least $n^n$ and at least its number of children. In particular four copies are always affordable.

## A code closed under branch steps

Fix $i\ge1$ and put $a=i+1$. Consider the countable legal notations with indices at most $i$ and **at most three consecutive $D_i$ constructors on each downward path**. Call a maximal such run a cluster. Branching preserves this restriction. Repetition only shortens arguments and duplicates siblings. In a collapsing branch, every new join inserts $D_u$ with $u<i$. The copied context started below a parent of index at most $u$, so its top runs start at the same positions as before.

Every code node has one last spare in the ready state. The spent state removes this spare. A list is a node labelled 1 whose other children encode its summands in order. A principal has its argument summands at the end of the following path.

* At $v<i$, use the staircase of [353](353-stairs.md) with ceiling $i-1$. Its labels run from $v+1$ to $i$ in groups of five. The first group can have any length at least five. **When $v=i-1$ this minimum is two.** For the unit $D_0 0$ we also allow the compact $1[S]$.
* A top principal $D_i$ uses **one** node of label $a$. Before the argument children it has one permanent child, called the tag. The tag is chosen by its position in the cluster and has no additional spares.

| Position in cluster | Tag | Ready node, with $W$ the argument forest |
|---|---|---|
| First | $a[a]$ | $a[a[a],W,S]$ |
| Second | $a$ | $a[a,W,S]$ |
| Third | $S$ | $a[S,W,S]$ |

Follow the rightmost path. The tag of a nonterminal top principal is always an **earlier sibling**. The first two tags can extend a terminal to a path of three high labels. The last tag ensures that even the innermost terminal can be shortened to $1[S]$.

### Realization

Let $U$ be any ready list for such a notation $d$. For every tree $V$ and $2\le x\le\nu(V)$ we claim

$$
\nu(U V)\ge F_d(x).
$$

We describe the branch edits in detail. Start by deleting the list spare. Descend to the desired node, using its spare to fan it into $x+4$ spent copies at each level, working on the last copy. The first fan is paid by $V$. Each later one is paid by the earlier siblings of the parent. Since $2^{\max(4,x)}\ge x+4$, the budgets suffice.

To return, give the current node a spare and a second disposable $S$. Fan on the disposable to obtain three copies. Keep one ready and prune two to bare $S$ leaves, thereby restoring the corresponding pair at the parent. Delete temporary waiting copies, preserving the original forest. Repeat up to the list, which needs only one spare. Every structural label is positive. We never need to descend into a tag during an ordinary return.

**Successor and repeat.** The compact unit and ordinary successor rule work as in [353](353-stairs.md#down-and-back). At an outer successor obtain $n^x$ calls of the predecessor on $V$ by using one fan to supply a spare and $x$ zeros. Under a principal remove the final unit by shortening to $1[S]$ and fanning to two bare ones. This supplies the spare and disposable on the shortened parent. Use $x+2$ copies in place of three when returning through the root of that principal, retaining $x$ shortened copies and two spares. Its original paying siblings are still available. When the parent itself is $D_i$, the permanent tag precedes the removed unit and survives in **each** repeated copy, even when the argument becomes empty.

**Lower collapse.** If the terminal is $D_{u+1}0$ with $u+1<i$, apply [the marked-path copy of 353](353-stairs.md#a-positive-terminal). The nearest eligible parent has index at most $u\le i-2$. Its staircase still has a full five-node suffix above raw label $u+1$, and the terminal provides at least its first two nodes. Those are all the minima required by that copy. Every intervening top frame has label $a>u+1$, so it can also supply the bare mark required by the transfer. Each tag is included in the waiting forest of its frame. That forest survives both in the original frame and in its copy. The new initial run of $D_u$ has length four times the number of intervening frames, hence at least twenty. Adding this lower constructor preserves cluster positions in the copied context.


**Top collapse.** Suppose the terminal is $D_i0$. Let $r\in\{1,2,3\}$ be the number of consecutive top principals ending there. The last physical node of the enclosing lower staircase has label $i$. Call it $Y$. Write $W_0$ for its original earlier children and $W_j$ for the waiting summands inside the $j$th top principal. The branching context is exactly

$$
C[z]=W_0,\ D_i(W_1,\ldots D_i(W_{r-1},z)\ldots)
$$

with $r-1$ top wrappers, so $C[z]=W_0,z$ at $r=1$. Here commas denote list concatenation and the $W_j$ denote the corresponding logical forests. The target at $Y$ is $C[z_x]$ with $z_0=1$, $z_{t+1}=D_{i-1} C[z_t]$.

Descend through $Y$ and fan the first top principal into $x+3$ spent copies. In the last copy, preserve all $r-1$ nonterminal frames with their tags and waiting summands. Remove their spares. At the terminal use its tag if necessary to retain a unary path of $4-r$ high nodes and nothing else. The active leaf is now exactly three edges below $Y$. Fire it.

~~~text
r    path below Y before firing       path after firing
1    a   a   a                        a   a   i   i   Y'
2    T   a   a                        T   a   i   i   Y'
3    T   T   a                        T   T   i   i   Y'
~~~

Here each $T$ preserves its own waiting forest and tag. The new $Y'$ is a copy of $Y$ with just the active child removed. It has $W_0$ and all the earlier copies of the first top principal, each missing only its root spare. Remove the extra copies in the **original** $Y$, keeping its $W_0$.

After the $T$ frames, lower all remaining high path labels to $i$. Including $Y'$ these give exactly $6-r$ nodes, a legal initial run of $D_{i-1}$. The operation has installed $C[D_{i-1}(\cdot)]$ with the hole at the new anchor. Its contents are the original $W_0$ and a supply of the original top cluster, one copy shorter. Repeat $x$ times in total.

Three copies remain. At $r=1$ trim them to $1[S],S,S$ under the copied anchor. At $r>1$ keep the last copy and discard the other two. Preserve the $r-1$ nonterminal frames, removing their spares if present. The terminal still has its spare. Fan on it to three copies, each of which retains a tag. Trim these to $1[S],S,S$. Thus the hole has acquired $C[1]$ with two leaves for the ordinary return. That return restores all spares and leaves exactly the ready code for the target branch.

Transfinite induction now proves realization. The empty list contributes at least one save beyond $\nu(V)$ by [the extra-zero lemma](342-projection.md#correction-to-the-count-in-note-316). At a limit use the new code at the same request. At a successor the first $x$ calls suffice. Supply each call with the lower bound certified by the preceding one. Any excess calls advance their input. This justification does not assume numerical monotonicity of the rows.

## The seven-node generator

The source row $C_i^*$ contains four consecutive top constructors, one too many. But its requested branch has **exactly three at a time**. With $D_i^3$ denoting three nested constructors, set

$$
z_0=1,\quad z_{j+1}=D_{i-1}D_i^3 z_j,\qquad
C_i^*[x]=D_0D_i^3 z_x.
$$

**Exact ordinal boundary of this grammar.** Every countable notation in the grammar is strictly below $C_i^*$. At a nonempty list compare the first $D_0$ argument with $D_i^4 0$. Its leading path can match at most three consecutive $D_i$ constructors, so it loses at or before the fourth regardless of all waiting summands. Conversely the displayed branches $C_i^*[x]$ are in the grammar and cofinal at $C_i^*$ by [352](352-branches.md#why-no-interval-is-missed). Thus $C_i^*$ is the exact supremum of the ordinals we can encode this way. In particular for any larger countable limit, all sufficiently late branches lie outside this grammar. This restricts literal ordinal codes and single branch substitution. The numerical effects of composing programs require separate analysis.

Put $U=a[a,a[a,a]]$ and $Q_i=a[U^+]$ where $U^+=a[a,a[a,a],S]$. The whole generator uses seven nodes. We claim

$$
\nu(Q_i V)\ge F_{C_i^*}(x)
\quad\text{if}\quad 2\le x\le\nu(V),\quad k=i+x+3\le n^{\nu(V)}.
$$

Fan on the spare at depth three in $Q_i V$ to obtain $k$ copies of $U$. Fire the last high leaf of the last $U$. Its third ancestor is the root with its earlier copies. Repeat inside each new copy of that root for $k-1$ firings in all. Leave at least one earlier $U$ at each fired root. This gives five-node intervals on the active path.

| Offset | Label | Earlier child available |
|---|---|---|
| 0 | $a$ | One untouched $U$, which trims to $a[a]$ |
| 1 | $a$ | $a$ |
| 2 | $a$ | $a$, which trims to $S$ |
| 3 | $i$ | None required |
| 4 | $i$ | None required |

The next root is again at offset zero. Hence the first three offsets support the three tagged frames, while the last two form a short $D_{i-1}$. This is where the waiting siblings carry information unavailable in the path alone.

Spend the first node as the list root. For $D_0$ use first width nine and then five nodes at each of the remaining $i-1$ levels, for $5i+4$ nodes in all. This ends at offset four. The $x$ intervals that follow encode $D_i^3$ and $D_{i-1}$ in turn. Use the last interval for the final three top frames and the first two nodes of $1[1[S]]$. The copied root just beyond that interval supplies the last $S$. The count is exact.

$$
1+(5i+4)+5x+3+3=1+5(k-1).
$$

Trim to these frames, preserving the tags as specified. Fan on the final leaf to supply two bare ones at the head of the final three-node piece. Return with three copies per fan. This creates the compact unit and all spares. The resulting list represents $C_i^*[x]$, so realization and the limit equation prove the claim.

## From the actual program to repeated calls

Use $n\ge5$ and $i=n-4$. Follow [the launch in 533](533-branch.md#3-build-the-generator-once) through the zero at depth seven. At depth six we now have $n$ bare leaves of label $a=n-3$. Fan on the last one to make **four** copies of the depth-five node, each still having at least two high leaves. At depth four trim the copies respectively to $a$, $a[a,a]$, $S$, $S$, and lower their parent to $a$. The next fan spends the last spare and can make $b=n^{n^n}$ copies, paid by the seed $M$. Keep the first as $U^+$ and lower the rest to bare zeros. Lower the depth-three node to $a$. This gives the projection onto $Z M M M$ with $Z=M^{[b-1]}Q_i$.

Consequently $\nu(Z)\le s$. Append one further $M$ and use Church iteration.

$$
Z M =_\beta Q_i^{[N]}M,\qquad
\nu(Q_i^{[N]}M)=n^{\nu(Z)}\le n^s.
$$

The first operand has $\nu(M)=m$. The width condition always holds since $i+x+3=n+x-1\le nx\le n^x$ for $x\ge2$. Each projected answer pays for the next request. This proves the claimed iterate bound. The strict comparison with $L(n)$ uses [the checked depth estimate of 533](../OrdinalBridge/Bridge/Branch.lean), valid for the same initial run.

## A numerical comparison with the previous bound

Put $f=F_{B_i}$, $g=F_{B_i+1}$. The [starting budget](../OrdinalBridge/Bridge/BranchFuel.lean) gives $f(n)\ge N$ and $g(n)\ge f(n)$. The [two-call lemma](537-gap.md#why-comparing-two-inputs-is-delicate) at the three-node notation $B_i+1$ gives $g(N-1)\le g(g(g(n)))$. For $y\ge n$, $g(y)>n^y$ since even $f(y)$ beats row three and $2^{2^y}\ge y^y$ from five. Two further calls give

$$
n^{n^{g(N-1)}}<g^{[5]}(n)
\le F_{B_i+2}(n)<F_{C_i^*}(n).
$$

The final strict inequality uses [uniform comparison](358-uniform.md) with $B_i+2<C_i^*$ and charge four. In particular this improvement survives numerical comparison at the same input. It cannot by itself decide the comparison with $E(n)$. For instance the larger code is still below the ceiling $B_n[n-1]$ in the [bounded calculation of 537](537-gap.md#an-exact-threshold) for $n\ge6$.

## Reproduction and limits

~~~sh
python3 -B -O hydra_siblings.py
lake build Church.Clusters
lake env leanchecker Church.Clusters
~~~

The [compiler](../hydra_siblings.py) generated ten initial branches at $n=5,6,7,8,12$ with $x=2,n$, reusing each output for three more edits. The [application checker](../check_buchholz.py) replayed all moves and the conclusions were compared to [the separate ordinal implementation](../buchholz.py). The five-node corpus over indices through two gave 490 nonempty countable legal inputs with at most three consecutive tops. At requests two and five, the 980 projections comprised 200 successors, 338 ordinary repeats, 58 top repeats, 208 ordinary carries, 50 carries through high frames, and 108, 14 and 4 top collapses of lengths one, two and three respectively. A further case with three nested high frames and waiting siblings at every level exercised a lower carry, a top repeat and another lower carry. Three invalid inputs or traces were rejected.

These finite checks use the projection lemmas and never evaluate a giant numeral. [Church.Clusters](../Church/Clusters.lean) checks closure under branching for all requests, the exact first branch equation and cofinality at the stated supremum. Its parameter $u$ denotes $i-1$. The physical tree simulation, translation to the seven-node generator and new numerical comparisons in this note are handwritten. The three-node restriction is essential to this particular trigger, whose copy reaches just its third ancestor. No upper bound on the hydra follows from that restriction.
