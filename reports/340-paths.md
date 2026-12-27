# 340. One fewer copy, at every height

**Theorem.** The 61-bit program D normalizes on every Church input. On every positive input its full β-normal form is a positive literal Church numeral. At zero its normal form is the identity. We do not use η.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

This includes input nine. In fact there is no bound on the height, the number of siblings, or the positive finite number of repetitions chosen at any move. The theorem extends to every arity $d\ge 2$ with $d-1$ copies.

The key is a small arithmetic observation. At arity three, let a down step cost **3**. Let successive up steps cost **4, 1, 1**, repeated. Thus one step up costs more than one step down, two steps up cost less than two steps down, and three steps up cost exactly two steps down. This is just enough to fund a copy *and* to protect the old tree from the copy. A label several generations away now contributes to a reserve by exactly the same rule as a label next door.

[Note 341](341-nine.md) follows the old counterexample into the actual calculation and counts the newly settled programs.

## From numerals to trees

Put $C_n=\lambda f x.f^{[n]}x$ and fix $c=d-1$. Define

$$
H_{d,c}\ g\ a_{d-1}\cdots a_1\,y
= y\,\underbrace{g\,\ldots\,g}_{c}\,a_{d-1}\cdots a_1\,y.
$$

Start with $X_0$ any positive Church numeral and $X_{a+1}=H_{d,c}X_a$. A tree carries natural labels a standing for $X_a$. Different occurrences may use different positive seeds, retained on copying and decrement. Application appends the operator to the operand's list of children. A bare $X_a$ applied to d positive numerals gives a path of d zeros followed by a. For D the seed and arguments are $C_n$, the arity is three, and $a=n$.

**Tree theorem.** Every finite ordered tree with zeros at depths $0,\ldots,d-1$ terminates under the following rules. The root is at depth zero. Stop at a lone root. The active leaf is the rightmost leaf.

* At zero delete the leaf. At depth at least two repeat its residual parent as adjacent siblings any positive finite number of times. At depth one save the outer application and delete just the leaf.
* At a positive a let W be the subtree at the d-th ancestor with its last child removed. Replace the leaf by a chain of c labels $a-1$ followed by a copy of W. Keep the original ancestors in place.

Saturation persists since the copy moves down $2d-1$ edges. A fixed positive integer h bounding the initial labels bounds every later label. There is no sibling order hypothesis on the labels.

For the lambda calculation the repetition count is the positive index of the numeral represented by the zero leaf. Indeed a numeral iterates its first argument. The positive rule expands $X_a$ on d arguments by the displayed equation. Each saved outer application has a positive numeral as operator. At the end restore them, using $C_k C_m=C_{m^k}$ for positive k and m. These β conversions give a literal positive normal form. This proves the claimed implication from the tree theorem. Substitution of $C_0$ in D reduces to the identity directly.

## The terminating game used in the proof

We simulate each tree move by one or more moves of the [ordered game of note 320](320-window.md#an-ordered-version-of-the-hydra-lemma). Its labels are natural numbers called paints. We use only the following moves.

1. Prune a subtree anywhere. On the active path, lower a paint strictly or contract an edge to a sole child of at least the parent's paint, keeping the parent's paint and taking the child's children.
2. Remove an active zero and repeat its residual parent any positive finite number of times. A zero component consisting of one leaf disappears.
3. At an active leaf B with a strictly lower ancestor, choose the nearest such ancestor. Copy the context from it down to a hole at B and paint the context root $B-1$. In the copy we may raise **roots only** of earlier sibling subtrees along this path to paints below B. Replace the leaf by any positive finite number of these contexts nested around a zero leaf.

Here is the well-foundedness argument in brief. For ordered forests allow an auxiliary move at a positive B with no lower ancestor. Substitute any terminating tree rooted below B and permit those same raises beside the path, including earlier components. This defines termination by induction on a bound for component root paints. In an auxiliary move B is at most that bound and the proposed terminating replacement belongs to a smaller bound. Component root bounds never increase. The definitions agree on overlaps.

A finite list of identical copies of a terminating component terminates. Project the group descended from the last component to a play in isolation. Its component roots stay at most the initial root paint a. No auxiliary move there can raise the root of a waiting copy painted a. Waiting copies can only be pruned while waiting. The last group therefore finishes, and the argument continues from right to left.

Attaching a root of any paint to a terminating forest F preserves termination. Induct along successors of F, secondarily on the new root paint. A zero repetition uses the copies argument on the root over a successor of F. A root contraction leaves F with at most a lowering. Pruning, lowering, the empty forest and moves already legal in F are immediate. For the interesting case B sees the new root as its nearest lower ancestor. In F use the auxiliary move to replace B by zero with the prescribed raises. By induction attaching $B-1$ gives a terminating first context around zero. Use this as a replacement in the **original** F, again with the raises, and attach $B-1$ again. Iterate to any finite nesting. Finally insert the resulting terminating replacement in F without raises and attach the original root by induction. This gives exactly the ordinary context move. Induction on height now proves termination first for single trees and then for forests. For a forest the last group finishes in isolation. Earlier trees can have received finitely many raises, but still have at most the same height, so the single-tree result applies to them in turn.

## What a distant label contributes

Write $e=h+1$, $M=d^2+1$. The cost of going from a receiver s to a source t is

$$
C(s,t)=U(i)+dj,\qquad
U(i)=i+d(d-2)\left\lceil i/d\right\rceil,
$$

where the path goes up i edges to their least common ancestor and down j. Always start counting up steps at the receiver. This is a directed cost. The proof uses no triangle inequality. Taking a detour via a higher common ancestor only increases both counts.

The identities that matter are

$$
(d-2)d < U(1) \le U(d-1) < (d-1)d,
\qquad U(k+d)=U(k)+(d-1)d.
$$

Also $U(0)=0$ and U is strictly increasing. At $d=3$ this gives $0,4,5,6,10,11,12,\ldots$.

For a tree T with labels $a_t$ compute

$$
F_T(s)=\max_{t\in T}\{M a_t-C(s,t)\}.
$$

This is nonnegative by taking $t=s$. The [old five bounds](339-eight.md#the-gap-invariant) checked particular families at increasing distances from a gap. Here we pay for every source from the start, discounting the amount by its path cost. We can compute all maxima in $O(d\,|T|)$ arithmetic operations. First compute the maximum over each subtree with a charge of d per edge down. Then propagate these maxima from ancestors, keeping the best contribution for each upward distance modulo d. The next increment of U depends only on this residue. Detours that go above the true common ancestor cannot win.

### The two paints

Represent each raw occurrence s by an outer node G with a single inner child R. Its raw children hang from R. Require

$$
G_s \ge R_s \ge eF_T(s).
$$

For a positive label a also require $G_s\ge R_{\rm parent}-h+a$. Call this last minimum the inherited charge, truncated at zero. At label zero the charge is zero. It never exceeds the parent's R, and it drops by at least one on decrement whenever the new charge is positive.

Above the raw root put $d-2$ dummy pairs at paint $eMh$ and above those a sentinel at paint zero. They supply a full suffix when W is near the root. The raw root has label zero and needs no inheritance. Initially we can use $eMh$ everywhere below the sentinel, or take the indicated minima. **Keep the paint across moves.**

At zero, prune the inner leaf and lower the outer to zero as needed. At depth one prune the outer. Otherwise repeat the residual inner parent twice, strip the spare copy to a leaf and lower it to zero if necessary. This zero repeats the outer parent the requested number of times. No field increases. In particular a path between two copies of the residual parent goes at least as far up and down as the old path between the corresponding positions in one copy. All retained parent paints are unchanged.

The rest of the proof concerns a single positive move.

## The geometry of a copy

Write the old active path, starting at its d-th ancestor, as

~~~text
P₀ → P₁ → ⋯ → P_{d−1} → a
~~~

Let $S_i$ consist of $P_i$ and its earlier branches, omitting the active child subtree. Thus $S_0=W$. The new path continues after $P_{d-1}$ with

~~~text
L₀ → L₁ → ⋯ → L_{c−1} → W′
~~~

Every L has label $a-1$. The root of $W'$ is $2d-1$ edges below $P_0$. W denotes the trimmed original, and $W'$ its copy. All the old positions except the head survive.

### Lemma 1. Old receivers and copied receivers need no extra field

For every surviving old position the new field is at most its old field. For every position in $W'$ the field is at most the old field at its counterpart in W.

The only delicate comparisons cross between $S_i$ for $1\le i<d$ and the new copy. Take a receiver k edges below the root of its piece, and a source j edges below the root of the other piece. The relevant costs are

| Receiver | Old cost | New cost |
|---|---:|---:|
| $S_i$, source in W or its copy | $U(k+i)+dj$ | $U(k)+d(2d-1-i+j)$ |
| W or its copy, source in $S_i$ | $U(k)+d(i+j)$ | $U(k+2d-1-i)+dj$ |

In the first row the saved upward cost is at most $U(k+d)-U(k)=(d-1)d$, and the added downward cost is at least $d^2$. In the second row the added upward cost is at least $(d-1)d$, and the saved downward cost is at most that much. Both new costs are at least the old ones. **The second row includes every depth k in a copied branch**, however far its expensive descendants are buried.

Internal costs in the copy are unchanged. A comparison between W and its copy goes at least as far up and down as the old internal comparison. For a position outside the original $P_0$ subtree the path to or from the copy acquires extra edges in just one direction. Old-to-old paths are unchanged.

Finally, every new L as a source is at least as far down as the old head for any surviving old receiver. For a copied receiver at depth k inside the copy, the old cost to the head was $U(k)+d^2$ and the new cost to an L is at least $U(k)$. The label lost one, worth $M>d^2$. This completes the proof.

### Lemma 2. The first link is cheaper than every intermediate

Let $F'$ denote the new field. Then for $1\le b<d$,

$$
F'(L_0)<F_T(P_b).
$$

In fact every contribution to **any** L is strictly below $F_T(P_b)$ except possibly a contribution from $W'$ to a link after $L_0$.

To check this, match sources one at a time.

* **Old side $S_i$, $1\le i<d$.** For a source j edges below $P_i$ the cost from $L_0$ is $U(d-i)+dj$. From $P_b$ subtract the same $dj$ from the cost. The remainder is $d(i-b)$ when $b\le i$, at most $d(d-2)<U(1)$. When $b>i$ it is $U(b-i)<U(d-i)$. Later links cost still more.
* **W and the exterior.** The path to an old source in W or above or outside $P_0$ uses more upward edges from any L than from $P_b$, and the same number down.
* **A copied source in $W'$.** At relative depth j its cost from $L_0$ is $dc+dj$. Its old counterpart cost $U(b)+dj$ from $P_b$, strictly less since $U(d-1)<dc$. This is where the number of copies enters.
* **A new L.** Even its undiscounted value $M(a-1)$ is strictly below the old head's contribution $Ma-d(d-b)$ at $P_b$.

Every old intermediate has positive field since it sees the head. This also covers a new link whose field is zero.

### Lemma 3. The other links can retain a suffix

Set

$$
B=\min\big(\{G_{\rm head}\}\cup
  \{G_{P_b},R_{P_b}:1\le b<d\}\big).
$$

By Lemma 2 and integrality every intermediate paint is at least $eF'(L_0)+e$. The old head's outer paint is at least $R_{P_{d-1}}-h+a$, hence also strictly above $eF'(L_0)$. Thus $B>0$ and $B-1$ suffices for the first inner paint.

The same argument covers all contributions to a later link except from the copied subtree. For such a link let r be its distance down to $W'$, so $1\le r\le d-2$. Let

$$
D_W=\max_{t\in W}(Ma_t-d\,\mathrm{depth}_W(t)).
$$

The copied contribution is exactly $D_W-dr$. **The ancestor r edges above the original W already sees this amount** by the downward part of the field. If it lies above the raw tree use a dummy pair. Both game nodes at this distance and all pairs closer to W, including W, cover $e(D_W-dr)$. This is why a high value can be preserved even if it exceeds the amount spent at the head.

Consequently the required inner paints on the L chain,

$$
V_j=\max(B-1,eF'(L_j))=\max(B-1,e(D_W-d(c-j))),
$$

are nondecreasing from $V_0=B-1$ to the last link. At $W'$ the value $\max(B-1,R_{P_0})$ covers both the old field and the last of these payments. Lemma 1 covers the new field there.

## Realizing the payments by legal game moves

Prune the inner leaf at the head. Let H be its old outer paint and let A be the inherited charge required by $L_0$ from the old parent.

* If $A<B$, lower H to B when necessary.
* If $A\ge B$, then $a-1>0$ and $H\ge A+1$. Make a two-node chain at paint $H-1$ and lower the second to B. The first will be the outer node at $L_0$. To obtain the chain, nest two contexts at H, pruning sides and contracting the path within each context into its root. Intervening paints were at least H. Prune the terminal zero.

The current B leaf has a lower ancestor because of the sentinel. Every position up to, but excluding, the old inner W has paint at least B. The nearest lower ancestor is therefore at or above the old inner W. Take the context move at B. In the copy raise any earlier child root G at W that is below $B-1$ to $B-1$. Leave all its descendants untouched.

Here are precise shaping instructions. Let s be the distance from that nearest lower ancestor to the old inner W, and m the desired distance from the B position to the new inner W. It is $2c+1$ without the prepared outer node and $2c$ with it. Nest $1+\max(0,m-s)$ contexts. Contract each extra outer context to one edge to the next context by stripping side branches and contracting the intervening nodes. In the final context contract the first $\max(0,s-m)$ edges into its root. Remove side branches above inner W and prune its last child. All contractions are on the active path into a root painted $B-1$ with intervening paints at least B.

Every constructed position on the new chain has at least $B-1$. The supplied inner W gets precisely $\max(B-1,R_{P_0})$. If some $V_j\ge B$, Lemma 3 shows that the corresponding old pair and every game node from there through old inner W had paint at least B. The context starts **strictly above** that pair. The shaping kept the suffix long enough to include both its nodes in the right positions. In particular at least $2c$ edges are available and the furthest needed ancestor is only $c-1$ raw edges above W. The same argument supplies the outer W whenever the retained inner W is high.

Lower the first pair to $(\max(A,B-1),B-1)$, the remaining pairs to $(V_j,V_j)$, and the outer W to match its supplied inner. These lowerings are all on the active path. The nondecreasing payments prove inheritance along the new chain from its second link onward. Inheritance at each surviving child of W holds because its parent's inner paint was either kept or raised to $B-1$, and its own outer paint was made at least $B-1$. No inner paint in those copied children had to rise. Lemma 1 gives every other requirement outside the new chain.

Thus every raw move is simulated by a nonempty finite descent. An infinite raw calculation would contradict well-foundedness of the ordered game. This proves the tree theorem.

## How tight is the argument?

Within this particular comparison, if down costs q per edge, an earlier branch at the parent of the head forces $U(1)>(d-2)q$ to beat the first intermediate. A source in the copied W forces $U(d-1)<cq$ to beat the last intermediate. For increasing U these strict comparisons require $c\ge d-1$. Taking $q=d$ leaves just enough integer room for the $d-1$ intermediate values. The periodic choice above also solves both directions of Lemma 1. This explains the shape of the solution. It gives no impossibility result for other simulations at fewer copies.

## Reproduction and limits

~~~sh
python3 hydra_paths.py
python3 -m unittest test_hydra_paths
~~~

[Compiler](../hydra_paths.py) · [Independent root-raise replay](../hydra_stack.py) · [Tests](../test_hydra_paths.py) · [Applications and the 100-bit census](341-nine.md)

The tests compare the field with a direct calculation over all pairs, check the inequalities over periods at arities 2 through 32 and replay game moves at arities 2 through 8. They include 13,440 moves on 2,240 generated trees with heights bounded by values up to $10^{20}$, no sibling sorting and no rejected starts. The proof for unbounded arities and heights is the mathematical argument above. Lean verification and evaluation of the enormous normal forms are outside these tests.
