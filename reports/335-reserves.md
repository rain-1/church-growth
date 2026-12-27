# 335. A reserve for a price three edges away

The six proof sometimes moved the small reserve from the first new node to the second. At seven **the second node can have the very same problem**. The useful quantity is the cost of a label in *another copy of the tree*, even if that label is too far down to contribute to the ordinary price of its ancestor.

Here is the local simulation and the new three-edge payment lemma. [Note 336](336-seven.md) proves that the simulation never gets stuck on input seven. [Note 337](337-priorities.md) solves the purely local comparison problem at every height.

## Program, convention and claim

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, $X_0=C_7$, $X_{h+1}=H X_h$. The core of $D\,C_7$ is $X_7\,C_7\,C_7\,C_7$. In the [ordered tree](319-phase.md) an application appends its operator as the last child of the operand. The initial path is $0007$. The rightmost leaf acts. Phase at depth d is $(d-3)\bmod 5$, with root depth zero. Labels at phase p range from zero to $7-p$. The first three layers are numerical zeros.

* Delete an active zero and repeat its residual parent as adjacent siblings any positive finite number of times, seven in D. At depth one save the outer numerical application and delete just the leaf.
* For an active positive a, copy its third ancestor with the last child removed. Call that trimmed tree W. Replace a by the chain $L_1,L_2,W$ with both new labels $l=a-1$. The copy moves down five edges. This is the equation $X_a\,b\,c\,y=y\,X_l\,X_l\,b\,c\,y$.

**Simulation lemma.** The rules below turn each step into a nonempty finite descent in the well-founded game of [note 330](330-guard.md#a-terminating-game-with-room-to-rebuild), subject only to a price test at two kinds of split node. They preserve the ordinary minima and two extra payments for sixes, including a payment three edges above a six. No bound on subtree size or running time is assumed.

## A finite table with three protected phases

Use price $16P(p,v,u,w,a)$ for three ancestors and a positive label. A zero costs zero and missing ancestors are zeros. The [4,894-entry table](../results/hydra-seven.csv) has maximum rank 88. Write b for the old head price.

1. The three new root prices at $L_1,L_2,W$ are strictly below b.
2. Within W, a child f changes history from $i,j,v,f$ to $l,l,v,f$. A grandchild g changes from $j,v,f,g$ to $l,v,f,g$. Every increase ends strictly below b.
3. Grandchild increases are allowed only at these marked pairs.

| Phase | Labels | Actual increases in the finite check |
|---:|:---|---:|
| 4 | 1, 2, 3 | 10,100 + 9,780 + 9,500 |
| 0 | 1, 2 | 7,168 + 7,456 |
| 1 | 1 | 5,040 |

No deeper price changes. These are counts of comparisons over *all assignments*, not events on the actual run. The independent verifier checks 11,712 strict comparisons, 806,400 child pairs and 827,400 grandchild pairs. Even allowing every label at phases 4 and 0, with no other protected phase, the [greatest-layer search](327-reserve.md#finding-the-table) stalls at seven. The displayed marks alone give a local table of rank 78 that fails the later checks. We add the future and sibling inequalities of note 336 before accepting a table.

A search shortcut is worth recording. For a fixed new word the alternatives have the form

$$
P_{\rm new}\le\max(P_{\rm old},P_{\rm head}-1).
$$

All compatible old words pair with all compatible triggers. The minimum over this Cartesian product is the maximum of the two separate minima, with the strict alternative omitted for an unmarked grandchild. Introduce a variable below every member of each group. Using that variable as an upper bound is sound, and setting it to the minimum proves completeness. This is why the solver can skip the cross product. The verifier expands it independently.

## The simulation

The game uses natural number paints. One can prune anywhere. On the active path one can lower a paint, or contract a unary edge whose child has at least the parent's paint, keeping the parent paint. An active zero repeats its residual parent. A positive leaf B uses the context down from its nearest strictly lower ancestor, with a hole at the leaf. The copy root gets $B-1$. Within any earlier sibling subtree beside that path whose **old root** was below B, any paints may be raised to values below B. Nest a positive finite number of copies around a final zero in place of B. The [termination proof](330-guard.md#a-terminating-game-with-room-to-rebuild) uses the old-root condition. We make no change to this game.

At phases 4, 0 and 1, represent **every** raw position by an outer G with a single inner R holding the children. Elsewhere G and R denote the same node. Require

* $G\ge R$, and G covers all prices at distances 0, 1 and 2,
* R covers all prices at distances 1 and 2,
* at a doubled position of positive label a, $G\ge t-(7-p)+a$, where t is the parent's inner paint.

Keep root paint zero. A gap means $G>R$. The first two requirements allow a recently activated node to keep a large guard above a much smaller inner budget.

**Zero.** Prune its inner leaf if doubled, then lower to zero as necessary. Prune at depth one. Otherwise, when the parent is doubled, repeat the inner parent twice, strip the second to a zero and use it to repeat the outer parent. An ordinary parent simply repeats. This retains both paints on all surviving occurrences.

**Positive.** Write H for the outer head paint and prune its inner leaf if present. Spend

$$
B=\min(H,G_{\rm parent},R_{\rm parent},G_{\rm grandparent},R_{\rm grandparent}).
$$

Every entry covers b. Whenever the inherited minimum of $L_1$ is at least B, call this a split. Then $a\ge2$ and $H>B$, because the required positive charge falls by one. At phase 4 or 0 the grandparent is a single node. Both parent paints exceed B since even the inner paint exceeds its child's new minimum. **The paint of the grandparent is exactly B.** This fact will locate the account that matters in note 336.

Use the following preparations, then spend B at the last prepared position.

| Case | Preparation above the context move |
|---|---|
| No split | Lower H to B |
| Split at phase 4 or 0 and every new immediate child price in W is below B | Prepare four nodes at $H-1$, lower the last to B |
| Any other split | Prepare two nodes at $H-1$, lower the last to B |

The four-node preparation slides the low position from the inside of $L_1$ to the inside of $L_2$. It never tests the grandchildren. Both preparations are available by nesting contexts at H, pruning sides and contracting each intervening segment into its root. Prune the terminal zero.

The context move at B reaches at least the old **inner W** because all intervening paints are at least B. Use the [retained suffix construction](332-credit.md#checking-the-retained-suffix). In detail, if the nearest lower ancestor is s edges above inner W and we need c edges down to its new position, nest $1+\max(0,c-s)$ contexts. Contract each extra outer context to one edge. In the last one contract the first $\max(0,s-c)$ intervening nodes. Trim all sides above W and remove its last child. Use the permitted raises to bring **every node** of each eligible earlier subtree in W up to at least $B-1$. All other earlier subtrees stay put.

Set both paints of each new chain position to the maximum of $B-1$, its required outer minimum and any three-edge payment specified below. In a split set just the selected inner paint to $B-1$. Keep the supplied inner W paint and set its outer equal to it. In particular W never creates a gap.

Here is the check on available room.

* At $L_1$ the only possible excess over $B-1$ is inheritance, covered by the preparation.
* At $L_2$ a child price of W at least B already had that much value in the old tree. Both nodes of the old parent of W and every intervening node saw that price. The retained suffix therefore supplies both positions if doubled, since phases agree. If W was the global root its children have price zero. The slide explicitly excludes high child prices. Its outer charge fits under $H-1$, its inner charge under $B-1$.
* The supplied inner W covers old child and grandchild prices and at least $B-1$. Its outer node if present can match it. Indeed if the old inner was at least B, so was the old outer, and both are retained. Otherwise the supplied inner is $B-1$. Inheritance from the inner $L_2$ is at most the maximum of $B-1$ and the new child prices of W, apart from the three-edge payment below which W itself also covers by seeing the six at distance two. Only prices below b become newly visible outside the replacement.
* In an eligible earlier subtree a common floor preserves every inheritance requirement. A high unchanged parent already funded its children. The changed external inner W stays fixed or rises to $B-1$. No new gap arises in the earlier subtree.

**Remaining test.** In an ineligible earlier child $G\ge B$. Its own price fits. A grandchild price increase costs at most $B-16$. If the earlier child has $R=G$, both R and the grandchild's inherited outer paint suffice. If the child is in phase 1 its children have no marked labels. For a gap in phase 4 or 0 we must still show that the increased price fits both R and the grandchild's outer paint. It suffices to cover it at R minus the inheritance deduction for that grandchild. This is exactly the test in note 336.

## How to pay three edges away

Here is the new part. Put $T=37\cdot16=592$. The table checks that a label of at least six in phase 0 or 1 has price above $T+22$. All phase-1 prices of a 1 with parent 1 or 2 are at most $T-16$.

Call an occurrence z in phase 0 or 1 **senior** if it or some earlier sibling has label at least six. In a senior family maintain the following lower bounds on both paints.

| Position | Possible phases | Minimum |
|---|---:|---:|
| z | 0 or 1 | $T+14+z$ |
| Every child v | 1 or 2 | $T+7+v$ |
| Every grandchild u | 2 or 3 | $T+1+u$ |

The offsets are computed from the bottom. Each row has enough for one activation at the next row's largest possible label. Along a row the requirement drops by one on decrement. If two families overlap take the larger requirement.

**Proof of preservation.** When a senior z fires, the two positions above it see the price of the six or seven, possibly in an earlier sibling. The head has its own senior payment. Spending their minimum and keeping at least $B-1$ at all new positions suffices for the decreased z and its new child and grandchild. At a child v the two positions above it are z and the common parent that sees the large sibling. At u they are v and z. These give exactly the other two decrements. Firing below u cannot lower these paints.

A newly created six at $L_1$ or $L_2$ comes from a phase-0 seven. All three new positions have at least $B-1$, enough even for the first row. If the six is $L_2$, its grandchildren are the copied children of W, at phase 3. They are single game nodes. Each had paint at least B or was raised to $B-1$. This last check is essential for the second family. A copied W of label at least six was already senior. Its inner paint is retained and its descendants are never lowered. A copy starting higher preserves or drops the senior condition. A zero repeats a residual unchanged, and an earlier large sibling cannot appear for the first time by repetition unless the repeated node was already large. These arguments prove both families simultaneously.

Now impose a payment at an ordinary phase-2 or phase-3 node u whenever there is a path

~~~text
u → w → x ≥ 2 → y ≥ 6
2   3     4       0       (first choice of phases)
3   4     0       1       (second choice)
~~~

The paint at u must be **at least T**. An ordinary two-edge maximum at u cannot see y. The condition $x\ge2$ keeps the obligation off the global root. We assume sevens have only zero descendants and no phase-4 label at least two has a seven child, as established for our starts in note 336.

**Proof.** Consider each possible creation of this path.

1. When u itself fires, the new x is the copied third ancestor. The expensive y was an earlier sibling of the matching phase-0 or phase-1 ancestor of the active u. Thus this was a senior family. The old u, its parent and its grandparent all have at least $T+1$. The new u keeps $B-1\ge T$.
2. When w fires, the new y is the old phase-0 or phase-1 ancestor. The old w was positive and had that label as its third ancestor. The table checks that its price exceeded $T+22$, already visible to u.
3. Firing x produces a child at most two in the first case. In the second it can make a new six only by activating a seven. The price of that seven was already visible to u at distance two. Decreasing y cannot create a first high label. Repetition only copies existing labels.
4. When w is copied as W, the new u is $L_2$. This is the subtle case. The **old u immediately above W** already had the indicated path. Both u and w had at least T, the latter by seeing y at distance two. If $B>T$ the new u has enough anyway. Otherwise the nearest lower ancestor is strictly above the old u. The suffix retains its paint and the compiler explicitly keeps at least T there. The trigger is phase 1 or 2, where there is no slide. In the second case w is doubled. Both its paints see the high label, so the same suffix argument works.
5. When u itself is W its old paint is retained or increased. Copies starting higher do not lower u either.

This exhausts the creation cases. If the extra payment at $L_2$ passes a charge down to a doubled w, the old inner w already saw the expensive y and can pay T. This proves the simulation lemma.

## Reproduction and limits

~~~sh
python3 hydra_seven.py
python3 -m unittest test_hydra_seven.Seven.test_retained_suffix test_hydra_seven.Seven.test_two_transfers
~~~

[Prover](../hydra_seven.py) · [Rank table](../results/hydra-seven.csv) · [Tests](../test_hydra_seven.py) · [Game move checker](../hydra_reserve.py)

The suffix test deliberately removes one unit from the payment under a buried six and checks rejection for each choice of phases. The successful runs use the same trees with the payment retained. These tests exercise the implementation. The inductive argument is mathematical, and the remaining gap test needs [the next note](336-seven.md).
