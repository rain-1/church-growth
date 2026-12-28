# 359. The two-copy hydra has a Buchholz upper bound

> [359b](359b-linear.md) tightens this upper bound to $E(10n+2)$ using the rank developed here.

Take the 61-bit program

$$
P=\lambda m.m\,H_2\,m\,m\,m\,m,\qquad
H_2=\lambda g a b y.y\,g\,g\,a\,b\,y.
$$

On a positive Church numeral $C_n=\lambda f x.f^{[n]}x$, write $p(n)$ for the index of the resulting numeral, using full β-normalization without η. Write $B_i=D_0D_i0$ and $E(x)=F_{B_x}(x)$ for positive x, with [our particular fundamental sequences](352-branches.md). The ordinal interpretation is in [357](357-buchholz.md).

**Handwritten theorem.** For $n\ge7$, with $K(n)=10n(n+1)+2$,

$$
\boxed{ E(n-5)<p(n)<E(K(n)). }
$$

The [lower bound](355-lean.md) was already checked in Lean. [Report 359a](359a-race.md) uses the new upper bound to compare running maxima. The upper argument here uses the existing checked simulation and [the numerical comparison rule](358-uniform.md). The **new ordinal assignment and the elimination of contractions are mathematical proofs**, tested separately on finite examples. We explain the formalization boundary below.

This locates the growth up to a polynomial change of input. There is still a large gap between the two numerical bounds. In particular we do not decide whether $p(n)$ beats $E(n)$ eventually.

## The obstacle

[356](356-reserves.md) translates the reduction into a game on finite rooted trees with natural labels. Its special feature is the operation of copying a whole path context. The game also permits contracting an only child into its parent, which will matter a great deal. We first remove that operation. Then two tricks suffice to obtain an ordinal rank.

1. Sort the ranks of the children. This pays for repetitions, but by itself may produce an illegal collapse.
2. Take the largest visible argument as a prefix and append one principal at a fresh high index. This repairs legality and gives enough space for every finite number of nested copies.

## 1. Hide a contraction inside a unary chain

The rules we need are [Church.Paint.Ordinary](../Church/Game.lean). A node is written $i[F]$ where F is its list of children. The final child is active. The game permits trimming (deleting subtrees and lowering any labels), the contraction

$$
i[m[F]]\longrightarrow i[F]\qquad(i\le m),
$$

and two operations at the active leaf.

* If the leaf is zero, delete it and repeat its residual parent as k consecutive siblings at the grandparent.
* If the leaf is $j+1$, go to the nearest ancestor of label $i\le j$. Write that part of the tree as $i[C[j+1]]$, with C the **entire forest context** inside the ancestor. All intervening labels exceed j. Let $z_0$ be a zero leaf and $z_{s+1}=j[C[z_s]]$. Replace the part by $i[C[z_k]]$.

Both rules allow any natural k. The auxiliary special rule in the well-foundedness proof is absent.

Represent a logical node i by a nonempty unary chain

$$
m_0[m_1[\cdots m_t[\widehat F]\cdots]],\qquad m_s\ge i\quad(0\le s\le t)
$$

with the encoded children on the **innermost** node. The extra unary nodes are called spacers. Even the first paint may exceed i. Keep the outermost physical sentinel at zero. Initially every chain is a singleton with the exact logical label.

Two logical moves can now be performed just by changing the interpretation. At a contraction the child's label m and all its spacers are at least i, so append its chain to the parent's chain. **Lowering any label** also leaves the physical tree unchanged. This includes lowering an internal node by a trim inside a residual operand, which is essential in [Many.attach](../Church/Nest.lean). We never need the ordinal rank to decrease under that operation on physical trees.

The remaining moves can be performed physically using subtree deletion, lowering a **leaf**, ordinary repetition and context copying.

* To delete a logical subtree remove its entire encoding. Such a deletion is allowed anywhere in the tree. In the application presentation a last-child deletion uses `drop`, a deletion in that child lifts by `left`, and a deletion in the earlier forest lifts by `right` on trims.
* At an active leaf first delete any spacers below its head and lower its physical head to the exact logical label if necessary. Only a leaf is lowered physically.
* At a zero leaf, if its parent has spacers, repeat the innermost residual parent **twice**, then trim the second copy to a single zero. The first copy now has a zero sibling and the next node up is ready for repetition. Continue once per spacer. Finally repeat the outer head k times. Each of the k surviving copies carries the whole original chain. This also works for $k=0$.
* At a positive leaf all chains strictly between the leaf and the chosen logical ancestor have labels above j. Consequently the nearest physically eligible node belongs to the chain of the chosen ancestor **or lies farther up**. It exists by the zero sentinel. If it lies within that chain, every remaining node toward the leaf on the chain has label greater than j. The new copy gets head j and precisely that inner suffix as its spacers.
* If the physical copy reaches farther up, each new block starts at a new head j. The extra path down to and including the entire chain of the desired ancestor has labels greater than j after that head. In the copied block, prune away all waiting side subtrees on this extra path **strictly above the desired chain**, including the waiting children at the new head. Leave the desired ancestor's own waiting children intact. This makes the extra path unary and therefore part of the representation of the new logical node j. Apply this pruning separately to each of the k nested blocks. The original, uncopied context keeps all its side branches. This proves by induction on k that the result represents the required nesting.

For example, suppose a logical leaf 2 copies from a parent labelled 1 whose physical chain is just a 3. If its grandparent is a physical zero, the copy reaches that grandparent. In each new block delete the grandparent's copied side branches. The new head 1 with spacer 3 now carries exactly the requested parent forest.

Thus contractions and logical lowerings may give zero physical moves. Each raw step in [Context](../Church/Context.lean) and [PairMove](../Church/PairMove.lean) starts with a deletion, so every raw step gives a **strict** decrease once we rank the physical game.

## 2. A rank with a visible prefix

Fix $H$ greater than every paint. The physical rules preserve this ceiling. Let $V(t)$ be one principal per physical node, and let $R(F)$ be the decreasing list of the values of the roots of the forest F, retaining multiplicities. This is the natural sum. For each threshold r, let $M_r(F)$ be the maximum of zero and the arguments $A(t)$ of all nodes of F reachable from a forest root along a path whose labels, including both endpoints, are at least r. All maxima are in the ordinal order.

For $t=i[F]$ put

$$
A(t)=A_i(F)=M_i(F)+D_H R(F),\qquad V(t)=D_i A(t).
$$

The addition in A is ordinary ordinal addition, deleting any final summands of the prefix smaller than the new principal. In particular A is **strictly greater** than the visible maximum. These definitions are structural recursions on finite trees.

**Legality.** Every A consists exclusively of principals of index H. Every R is below $D_H0$. The argument of a fresh $D_H$ is legal there because no summand of R reaches that threshold. For the outer $D_i$, each argument exposed in A at level i is either an R or an A of a node visible from F at level i. Indeed the high summand exposes R and its visible descendants. A surviving piece of the prefix comes from an already visible node, so following further visible edges remains visible. All these arguments are strictly below A. This proves legality by induction using exactly the support test of [352](352-branches.md).

**Propagation.** To replace a forest F by G, it suffices to show

$$
R(G)<R(F),\qquad M_r(G)\le M_r(F)\quad\text{for all }r.
$$

At enclosing label i we have

$$
M_i(G)+D_H R(G)\ \le\ M_i(F)+D_H R(G)
<\ M_i(F)+D_H R(F).
$$

The last comparison uses legality of the fresh principals. Thus the enclosing V decreases. For $r\le i$ the visible maximum in the resulting one-tree forest is the maximum of A and $M_r$ of its children. For $r>i$ it is zero. So both conditions propagate through an arbitrary surrounding forest, since sorting preserves a strict decrease in a multiset element.

Physical subtree deletion and physical leaf lowering satisfy the conditions. For repetition the parent loses a zero leaf, decreasing its V and weakly lowering all its visible maxima. Any number of copies of the smaller V is strictly below the old single principal in the sorted comparison. Repeating maxima costs nothing.

## 3. Why the fresh principal pays for the copy

Use the notation of the positive move. Write $F_*=C[j+1]$ for the original forest and $F_s=C[z_s]$ for the new ones. Write $R_*,M_{r,*},R_s,M_{r,s}$ accordingly.

For every s the hole has acquired a smaller principal, since its root has dropped from $j+1$ to at most j. At every threshold $r>j$ the new hole is invisible. Propagation along the intervening labels, **using only thresholds above j**, therefore strictly decreases each intervening V and A and gives

$$
R_s<R_* .
$$

At lower thresholds the new hole can reveal a large argument. But the unchanged side branches are already covered by $M_{r,*}$, and the intervening arguments have decreased. Thus for $r\le j$,

$$
M_{r,0}\le M_{r,*},\qquad
M_{r,s+1}\le\max(M_{r,*},A_j(F_s),M_{r,s}).
$$

In the base case the new zero leaf has argument $D_H0$, the same argument as the old leaf. At threshold i we have $A_j(F_s)\le A_i(F_s)$ and $M_{i,s}<A_i(F_s)$. Iterating the inequality gives

$$
A_i(F_k)\le M_{i,*}+
D_H R_0 + \cdots + D_H R_k
< M_{i,*}+ D_H R_*=A_i(F_*).
$$

The strict comparison holds because $D_H R_*$ is additively principal and each term of the finite sum is smaller. One high principal pays for arbitrarily many copies.

Finally for $r\le i$ every new $A_j(F_s)$ is below the **old anchor argument** $A_i(F_*)$. The displayed recurrence bounds $M_{r,k}$ by $\max(M_{r,*},A_i(F_*))$. That maximum was already visible at the old anchor. At thresholds above i the whole anchor is invisible. This proves the two propagation conditions for the one-tree replacement and finishes the descent proof.

## 4. Controlling the size of the descent

The initial raw term is the atom labelled n applied to three zero atoms. [Fitting](../Church/Fitting.lean) gives each raw node an inner and an outer node, each of paint $10n(n+1)$, with the outer root added by [enclose](../Church/Two.lean). Two dummy nodes of the same paint and a zero sentinel give **11 physical nodes** initially. Let

$$
H=10n(n+1)+1,\qquad K=H+1.
$$

The rank a of the full tree satisfies $B_1\le a<B_K$ at every sampled state. Indeed the sentinel has label zero, its argument is at least $D_H0$ and its summands all have label H. The simulations keep the sentinel. Since all physical rules preserve the ceiling, H is fixed for the entire descent.

Let S count physical nodes including spacers. Measure S at raw step boundaries. Then

$$
S'\le \max(2n,21)S.
$$

* Deletions, lowering and spacer reinterpretation do not increase S. To simulate a game repetition by k, the chain procedure finishes with at most $\max(1,k)S$ physical nodes. In [the zero case](../Church/Context.lean) the two repetitions have multiplicities 2 and n.
* A context copy of multiplicity k finishes within $(k+1)S$ nodes, since each copied context comes from the current tree. At most two copies occur at a positive raw step. [PairMove.prepare](../Church/PairMove.lean) uses two nestings. In `inner` the three cases start at one and add respectively four, two or zero extra nestings. The outer move can add one more, so the main multiplicity is at most six. Shaping the copied path uses only contraction and trimming. Hence the factor $(2+1)(6+1)=21$.

Next bound the cost c from [358](358-uniform.md). If h is the binary list nesting height there, then $c(a)\le h(a)+1$. The argument A of a node with S nodes in its subtree has at most S summands by induction. In the sum $M+D_H R$ deleting a suffix of M can only reduce its height. Inserting the final summand gives

$$
h(A)\le\max(h(M),\operatorname{length}(M)+1+h(R)).
$$

The height of R is at most the number of children plus the greatest height of their arguments. Taking empty maxima as zero gives $h(A)\le 2S+\max_{t\text{ proper descendant}}h(A(t))\le 2S^2$. Thus the full rank costs at most $2S^2+2$. This estimate is on the depth sensitive comparison cost. It does not require the fully unshared syntax to have polynomial size.

## 5. Seven calls suffice

Take the actual raw run from [Two.observed](../Church/Two.lean) and let k count raw moves and m count saved applications. In particular $m\le k$. The previous sections give precisely the following input to [Control](../OrdinalBridge/Bridge/Control.lean).

* A chain of k strict decreases of countable legal terms, starting at rank $a<B_K$ and staying at or above $B_1$.
* A size S at each state starting at 11, growing by at most the factor $\max(2n,21)$.
* The comparison cost never exceeds $2S^2+2$ at that state.

Why is a fast-growing row an upper bound for such a chain? Start at a request $x\ge\max(256,n,2S^2+4)$. If the next rank is b, two calls $y=F_a(F_a(x))$ can fund the new size and the cost of the notation $b+1$. By [358](358-uniform.md), since $b+1\le a$ we have

$$
F_b^{[3]}(y)\le F_b^{[y]}(y)=F_{b+1}(y)\le F_a(y).
$$

Inductively $F_b^{[3]}(y)$ pays for the entire remaining chain plus y. Since $y>x$, the third call of $F_a$ pays for the full chain plus x. In particular $x+k<F_a^{[3]}(x)$. Four more calls pay for the two exponentiations in $n^{n^m}$. These seven calls fit into $F_{a+1}(x)$.

Choose $x=K(n)$, which is at least 562 here. It satisfies the initial inequalities, and $a+1\le B_K$ with affordable comparison cost. This gives

$$
 p(n)=n^{n^m}<F_{a+1}(K)\le F_{B_K}(K).
$$

[`Bridge.Control.ceiling61`](../OrdinalBridge/Bridge/Control.lean) proves this last chain-to-number implication in Lean. Its chain premise is supplied here mathematically. No monotonicity of a row in its input has been assumed.

## Check and limits

Run `python3 upper61.py`. [The finite test](../upper61.py) considers all 1,291 ordered trees of up to five nodes with sentinel root zero and other labels from 0 to 2. At eligible leaves it tests multiplicities 0, 1, 2 and 6, using four paint assignments on the active path, including nonmonotone spacer chains and physical heads strictly above the corresponding logical labels. It checks 4,368 repetitions, 13,760 context copies, 2,541 pruning cases and 1,017 unary identifications. In 1,680 positive-copy tests with at least one nesting the physical anchor lies farther up than the logical anchor. Of these, 774 require pruning actual waiting subtrees on the newly copied prefixes. The test checks the physical descent both before and after that pruning and compares the resulting encoding with the specified logical move. It uses [buchholz.ot](../buchholz.py) as a separate legality check, and compares visible maxima at every threshold as well as root ranks.

These checks do not constitute a formal verification of the full bound. The remaining Lean work is to track the unary-chain representation, prove the rank descent and size bounds, and extract the quantitative chain from the particular simulation choices. The estimate does not calibrate arbitrary fundamental-sequence conventions. Its quadratic label ceiling comes from the paint scale $10n(n+1)$, so an improved simulation might tighten the comparison substantially.
