# 374. The fourth call can use the other normal form's size

**Lean theorem.** Our 87-bit program has a strictly larger normal form than [Patcail's 90-bit entry](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). [The joint statement](../OrdinalBridge/Bridge/Ranking.lean#L92-L102) includes both literals, closure, exact budgets, normalizing reductions and a strict comparison. The former premise [Rank90](../OrdinalBridge/Bridge/Review.lean) is now [a theorem](../OrdinalBridge/Bridge/Ranking.lean#L71-L77).

There is a much larger gap than the strict inequality suggests. Let $N_{87}$ and $N_{90}$ be the unshared BLC bit lengths of the two full β-normal forms. Write $f=F^B_{B_{11}}$ for the [specified row](352-branches.md) at $B_{11}=D_0D_{11}0$. Then

$$
\boxed{N_{87}>2^{f(N_{90})}.}
$$

[gap_bits](../OrdinalBridge/Bridge/Gap.lean#L85-L91) proves this for **any** reachable full normal forms. The proof takes the size of the 90-bit output and uses it as the argument of a fast-growing function. The 87-bit output exceeds even two raised to that function’s value.

## What is being compared?

Use full β-reduction under abstractions without η. Write $C_n=\lambda f x.f^{[n]}x$, $M=C_2$, $H_2=\lambda g a b y.y\,g\,g\,a\,b\,y$ and $H_3=\lambda g a b y.y\,g\,g\,g\,a\,b\,y$. Applications associate to the left. In order of increasing size the closed terms are

~~~text
(λm.m m m H₂ m m m m) M
(\111(\\\\144321)1111)(\\2(21))
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010

(λm.m m H₃ m m m m) M
(\11(\\\\1444321)1111)(\\2(21))
010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010
~~~

Each reduces to $X_h M M M$ where $X_0=M$ and $X_{i+1}=H_c X_i$. The two-copy clock gives $h=16$. The three-copy clock gives $h=4$. Let their normal forms be $C_p,C_q$. Then $N_{87}=5p+6$ and $N_{90}=5q+6$. Both exist by [the two-copy](../Church/Two.lean) and [three-copy](../Church/Three.lean) termination proofs and the [directed reduction from a run](../Church/Evaluation.lean). Comparing the outputs avoids having to equate two authors' fundamental sequences.

The first obstacle was an **upper** bound for the three-copy calculation. The second was turning it into an input for the last call without assuming that f is monotone. Here are the two arguments.

## 1. Which nodes may we ignore?

Represent application $U V$ by appending U as the last child of the root of V. The operator at the head is the last leaf on the active path. At base two a completed [run](../Church/Evaluation.lean) with m saved outer applications returns $C_{2^{2^m}}$. We will bound m by a length of ordinal descent.

Paint a node with the largest raw label at distances zero, one or two downwards. Saturation means the first three raw layers have label zero, so the root stays painted zero. [TreeRank.of_run](../OrdinalBridge/Bridge/Logical.lean#L279-L293) refines [the earlier simulation](315-hydras.md). Each raw move has one distinguished action followed by edits.

* A save deletes the active leaf. A deeper zero repeats the residual parent twice.
* For a positive leaf $j+1$, find the nearest ancestor painted at most j. Its distance is $3+s$. Copy its path context with $1+\max(0,3-s)$ nested blocks. This gives at most four new blocks.
* The edits can delete branches, lower labels and contract an only child into a parent of no larger label.

A contraction can change which ancestor will be used in a later copy. The solution is to keep **two views of the same state**. The logical tree has the edits already performed. The physical tree carries the rank and can retain the omitted nodes.

The [representation relation](../OrdinalBridge/Bridge/Spacer.lean) has two modes. A full representation may wrap a logical node in extra physical ancestors of sufficient paint. A core representation fixes the physical root at which another child may be appended. Both may skip waiting children. A physical application represents a logical application when its operator has a full representation and its operand has a core representation. Fixing the operand's root prevents the next child from being attached on the wrong side of a spacer.

For example, suppose a positive leaf of paint 2 needs its logical parent of paint 1 as anchor, but the parent's physical paint is 3. A zero grandparent is eligible. The physical copy will reach that grandparent, taking some extra waiting branches along with it. In the new block its head is painted 1. The physical 3 can represent the intended 1 and the new head can wrap it. **We can leave the extra branches there.** If one later blocks the active path we remove it at that time. The [anchor lemma](../OrdinalBridge/Bridge/Spacer.lean#L389-L434) repeats this construction for every copied block.

All subsequent logical edits preserve representation by the same physical tree. Every distinguished action still forces at least one physical move. When a zero must propagate through a spacer, one copy is retained and a duplicate is trimmed to the next zero trigger. At the final boundary there are at most two copies of the residual parent. For the positive move each added block costs at most the old physical mass S. Hence [simulate_five](../OrdinalBridge/Bridge/Spacer.lean#L498-L507) gives $S'\le5S$ at raw boundaries.

## 2. Why a nested copy decreases the rank

Use the [rank of 359](359-upper.md) with fresh index 10. For a physical node t of paint i and child forest F, let R be the decreasing list of child values, keeping duplicates. Let $M_r$ be the maximum of zero and the arguments of descendants visible on paths in F all of whose paints are at least r. Define

$$
A(t)=M_i(F)+D_{10}R(F),\qquad V(t)=D_i A(t).
$$

The plus sign is ordinal addition. [Visible](../OrdinalBridge/Bridge/Visible.lean) computes these quantities together. Since all paints are below 10, each child list is below $D_{10}0$. Every dependency exposed in the argument at threshold i is either below $D_{10}0$ or bounded by a visible argument. In either case it is strictly below $A(t)$. [Legal](../OrdinalBridge/Bridge/Legal.lean) turns this into legality of V, the bounds $B_1\le V<B_{11}$ at a zero root and comparison cost at most $2S^2+2$. The quadratic estimate bounds the nesting needed for comparison even when an unshared copy of the notation would be large.

There are two distinct rules for repetition.

* [ins_repeat](../OrdinalBridge/Bridge/RankOps.lean#L150) replaces a single child principal by any finite number of copies of a smaller principal in the sorted list. This handles the zero rule, since the residual parent has lost a leaf.
* [push_below](../OrdinalBridge/Bridge/RankOps.lean#L294) handles successive **nested** blocks. If $a<b$ and $s<t+D_{10}b$, then $s+D_{10}a<t+D_{10}b$. Whatever prefix s retained, appending the smaller principal cannot cross the old bound.

For the positive move write i for the anchor paint, $j+1$ for the leaf paint and $C[-]$ for the forest with a hole below the anchor. All intervening paints exceed j and $i\le j$. Set $z_0$ to a zero leaf and $z_{s+1}=j[C[z_s]]$. Let $A_*$ be the old anchor argument.

The replacement root drops from $j+1$ to at most j. At thresholds above j the new hole is invisible. This strictly decreases the child list R at the anchor for **every** s. At lower thresholds the context lemma bounds each new maximum by the larger of the old maximum and what the hole itself reveals. Induct on s. At threshold i both the argument of $z_s$ and its children's visible maximum stay below $A_*$. The base case uses the leaf argument $D_{10}0$. For the next block its prefix at threshold j is bounded by the maximum at threshold i. Apply `push_below` with the smaller child list. At thresholds below i, all new arguments are covered by the old visible maximum **including the anchor**. This last assertion is what permits the proof to continue through the surrounding tree. [Descent](../OrdinalBridge/Bridge/Descent.lean) proves strict decrease for any number of nested blocks.

For [rank_run](../OrdinalBridge/Bridge/Ranking.lean#L47-L63) the induction hypothesis must hold for every physical representation of the current logical state. The next physical tree may still contain branches skipped many moves ago. Starting at the singleton representation of the painted path $0,4,4,4$ gives a controlled chain with initial mass four. Each raw step contributes one strict link, possibly realized by several physical moves. Thus the number of saves m is bounded by the chain length. This proves `Rank90`.

## 3. Five exponentiations buy the whole output

Put $x=f(f(4))\ge 2^{16}$ and $y=f(x)$. For any initial mass S with $2S^2+4\le x$, the controlled descent can start at x. Let a be the initial rank and $T(z)=2^z$. The [chain estimate](../OrdinalBridge/Bridge/Control.lean) uses three iterations of $F_a$ to pay for the descent and two more per exponential. There is room for thirteen iterations since $x\ge65536$.

The answer index is $q=T^{[2]}(m)$. For $q\ge1$ we have $q+3\le 2^{2^q}$ and $5q+6\le 2^{q+3}$. Thus [size_budget](../OrdinalBridge/Bridge/Gap.lean#L38-L54) gives

$$
N_{90}=5q+6\le T^{[5]}(m)
   < F^B_{a+1}(x)\le f(x)=y .
$$

The last comparison uses $a<B_{11}$ and the cost bound for a. This is stronger than the index estimate in [373](373-ninety.md).

## 4. Choose the last request

The two-copy launch projects the actual 87-bit run to four successive applications of a code for f. The [realization theorem](../Church/Finite.lean) allows **any request between two and the available credit**. After three calls the credit is at least y. On the fourth call choose any $z$ with $2\le z\le N_{90}$. The request is affordable. Its result is at least $f(z)$, and restoring the outer exponentiation gives

$$
\forall z\in[2,N_{90}],\qquad p\ge 2^{f(z)} .
$$

This is [gap90](../OrdinalBridge/Bridge/Gap.lean#L76-L82). The choice of z is in the proof. Neither closed program receives the other one's answer as input. We need no monotonicity of f in its argument. Take $z=N_{90}$ and use $N_{87}=5p+6>p$. Confluence extends the conclusion to all full normal endpoints.

## Scope and replay

[ForestBound](../OrdinalBridge/Bridge/ForestBound.lean) proves the same prefix bound against any saturated base-two, three-copy tree with labels at most 9 and $2S^2+4\le x$. For example, $2\cdot181^2+4=65526\le65536$. This covers every such tree through 181 nodes, with arbitrary branching. Nodes here count raw atoms. Their BLC representation can be much larger.

In particular it covers every term reducing to a three-copy seed-two launch of **height at most 10**. For positive height h perform the first expansion before painting. The resulting seven-node tree has maximum label $h-1$ and the expansion saves no application. Height zero is immediate. The 94-bit clock has height 16 and lies outside this theorem. We have no ordering against that term, no proof of maximality and no extension to unrelated programs of those bit lengths.

[Proof revision](https://github.com/rain-1/church-growth/tree/801f17c381d5f66a025171dc96781440347a1729) · [Theorem statements](audit87/comparison.txt#L223-L270) · [Axioms and independent checker](audit87/comparison.txt#L271-L293)

~~~sh
git clone https://github.com/rain-1/church-growth.git
cd church-growth
git checkout --detach 801f17c381d5f66a025171dc96781440347a1729
python3 -BO cg_independent87.py .
cd OrdinalBridge
lake exe cache get Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Cardinal.Ordinal Mathlib.SetTheory.Ordinal.CantorNormalForm
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
~~~

For an additional checker, run `bash replay.sh` in OrdinalBridge with Nanoda available. The [reproduction record](audit87/README.md) distinguishes the project rebuild from the dependency cache. The proof uses the standard Lean axioms listed there. The Python check independently decodes both literals and checks their clocks, and the Lean theorems establish the result beyond those finite checks.
