# 325. One boundary left at height five

Consider the two-copy operator under full β-normalization without η,

$$
H\,g\,a\,b\,y=y\,g\,g\,a\,b\,y,\qquad
D\,m=m\,H\,m\,m\,m\,m.
$$

Use the phase family of [note 324](324-returns.md). The root has depth zero and the phase of a node is its depth minus three modulo five. At phase p let label zero stand for $C_{n_p}$ with positive index. An atom of height $h+1$ at phase p expands by using two height h atoms at phases p and $p+1$. Thus the literal lambda term is given by

$$
X_{p,0}=C_{n_p},\qquad X_{p,h+1}=\lambda a b y.\ y\,X_{p+1,h}\,X_{p,h}\,a\,b\,y.
$$

Start with $X_{0,h}\,C_{n_4}\,C_{n_3}\,C_{n_2}$. The case $h=n_p=n$ throughout is $D\,C_n$ for $n>0$.

**Theorem.** For $h\le5$, taking $n_1=1$ suffices for a positive literal numeral. The other four indices are arbitrary positive integers. In particular $(5,1,5,5,5)$ is proved at height five. More generally the same proof allows any finite positive multiplicity on a phase 1 zero **when the residual parent consists entirely of zero labels**. Call such a tree pure.

**Consequence for the actual input five.** On $(5,5,5,5,5)$ there is a finite first phase 1 zero move that duplicates a residual parent containing a positive label. We do not know whether the full run ends. [Note 326](326-wave.md) gives a large unconditional lower bound on when this event can happen.

## The boundary

A zero at phase $p+2$ creates waiting children at p. At height five, labels at phase p are bounded by $5-p$. This holds initially, copying preserves phase, and a positive expansion creates two letters one smaller. When a phase 4 head wraps around, its new letters are both zero.

The four-class rule allows arbitrary waiting children at phases 0, 1, 2 and 3. At phase 4 only pure waiting children are allowed. Each pure tree can have unbounded depth. To prove the stronger statement, run with a guard. Stop just before a phase 1 zero would make more than one copy of an impure residual parent. The stopping alternative counts as a finite outcome in the induction. An ordinary return must satisfy the full postcondition below.

We recall the exact operation. $T[U]$ appends child U to T. For a target T at phase p, $R_p(W,X,Y\,|\,T)$ runs up to the first zero leaf at the target, returning the new Y. The input at these positions is $W[X[Y[T]]]$. A zero leaf returns Y. A last child U is processed first under $X,Y,T'$ where $T=T'[U]$. When this gives V, consume the zero and continue with V as target and all its other copies appended to Y. Write $E_s(P,U)$ for P with $n_s-1$ copies of U appended, subject to the guard. On a positive atom b, let L be the atom $b-1$. The three calls are

$$
\begin{aligned}
A &= R_{p+2}(Y,L,L\,|\,W),\\
B &= R_{p+1}(X,Y,E_{p+2}(L,A)\,|\,A),\\
C &= R_p(W,X,E_{p+1}(Y,B)\,|\,B).
\end{aligned}
$$

The result is C. All earlier children of the three older frames are included when those frames are used. The return never changes W or X.

## The order

Use the multiset order of note 324. One element can be replaced by any finite number of strictly smaller elements. A pure forest has measure $z(F)$ given recursively by the multiset of the measures of the child forests of its trees. This order on hereditarily finite multisets is well founded. Map a forest to the sum of $\omega^\alpha$ in descending order, using the recursively computed child ordinals as exponents.

For a pure target, the waiting trees it appends to its parent are strictly smaller than that target in this order. Indeed deleting a zero child and repeating the residual replaces a tree by copies with one fewer child. More generally, first processing the last child replaces that child by smaller residuals, then the remaining target itself can be repeated. Induction on the pure target's measure proves termination and the strict bound. A pure target never reads an ancestor by positive expansion.

The basic values of our new order are pairs ordered lexicographically. At phase 4 use

$$
(a,z(F))
$$

for raw label a and its pure waiting forest F. For phases $p<4$ use $(0,\varnothing)$ for raw zero and

$$
(5(4-p)+a,\varnothing)
$$

for positive a. Thus every positive label at an earlier phase exceeds **all** basic values at later phases. In particular a positive at phase 3 can pay for arbitrarily complicated numerical forests at phase 4. A phase 4 positive exceeds every phase 4 zero even with such a forest.

For phase 4 let $K_4$ be the basic value itself. For phases $i=3,2,1$ let $K_i$ be the multiset consisting of the root's basic value lifted by $3-i$ singleton wrappers, and one $K_{i+1}$ per child. This gives three nested levels over the basic order. By lifting we mean $\alpha\mapsto\{\alpha\}$. Removing an outer parent and retaining just one child, lifted to the old type, strictly reduces a token. If every basic value in a token is below q, the token is below q lifted to its type.

For the four-frame measure, split the window on either side of phase 0.

* Phase 0 contributes its own basic value lifted three times, plus separate $K_1$ tokens for each of its waiting children.
* Join each consecutive stretch in phases 1 through 4 along the active path, retaining the earlier children. If it starts at phase i take its $K_i$, lifted $i-1$ times.

The outer measure is the multiset of all these tokens. It is well founded by four applications of the multiset construction above the basic order. The [implementation](../hydra_frames.py) uses descending tuples for each multiset.

## What must be preserved

Induct on this outer measure for all calls except a phase 0 target with children. At phases 1 through 4 every child added to the parent has token **strictly below** the token of the target as it was at entry. At phase 0 all additions must be pure and the label of the phase 4 parent stays fixed. Its numerical forest can grow.

To dispatch a phase 0 target, first use the child rule until the target is bare. Its phase 1 children form a decreasing multiset by the return claim. At each zero the guard either stops or allows only pure additions to the phase 4 parent. Its basic value can therefore change, but remains in the same raw-label class. The comparisons below include these intermediate child calls as well as the final bare call. A dispatch from outside the induction follows once all charged calls are known to finish.

For a phase 1, 2 or 3 target with a last child, the child call keeps the group intact and drops the oldest frame. If that frame headed the same group, removing the outer parent and lifting the rest decreases the token. On return the child is replaced by smaller tokens. Thus the remaining target has smaller token than before. Even with many copies it gives a smaller measure, since either it is a separate phase 1 token or all copies occur within the same enclosing group. The recursive return adds only still smaller tokens.

At phase 4 with children use the pure-forest argument directly on the last child. It strictly decreases the forest component of the phase 4 token, so the same reasoning handles repetitions. A zero leaf simply returns.

## The five positive cases

In each case follow calls A, B and C above. The string of phases at entry helps locate the groups. When a lower root is used at the next phase, its basic value is smaller too, including the wrap from 4 to 0 since that root must be zero.

**2340.** The active phase 0 label b exceeds every entry at phases 1 through 4. In A the old W and its earlier branches are below b, as are both copies of L. The additions to the phase 2 parent are phase 3 tokens, hence still built from lower basic values. In B, X and Y, the phase 0 root L and the phase 1 copies of A all cost less than b individually. In C dispatch all children have phase 1, and all values in the earlier frames are at phases 2 through 4. Even growth of the phase 4 numerical forest cannot reach b. The final bare root is lower. The guard checks all phase 0 returns.

**3401.** Leave Y's phase 0 tokens unchanged. In A, W at phase 3 fits under the new low phase 1 and 2 nodes. The entire group is below b. In B all phase 2 copies of A and the remaining phase 4 frame are also below b. In C the original W and X return unchanged. All new phase 1 tokens consist of a lower root and later phases, hence are below the original singleton b. The recursive return preserves this strict bound.

**4012.** In A the group rooted at Y changes by replacing the bare phase 2 head b with a phase 2 low node, a phase 3 low node and W at phase 4. All are smaller than b. In B the same position now holds the lower node with the phase 3 copies of A. In C it holds copies of the smaller phase 2 tree B. Since the old group was strictly decreased in each call, any retained X or W can be kept unchanged. The new phase 2 children of Y meet the return bound.

**0123.** W is at phase 0. During its dispatch each of its phase 1 tokens is either waiting, selected as a separate target, or replaced by smaller tokens. The new phase 3 and 4 nodes are below b and can be paid for by the old group containing b. The final bare call of A keeps the phase 0 root and the Y portion of the old group, replacing b by these lower nodes and losing the outer X. The phase 4 parent can acquire pure children in dispatch. Its label stays low. Hence B and C replace the old phase 3 b within its group by a lower phase 3 node with any number of phase 4 children, or by copies of such a node. Their phase 3 tokens are strictly smaller.

**1234.** Here $b=1$. The entire old window is one phase 1 group. In A, W loses the child towards X and is therefore smaller. The detached Y with a phase 4 zero is smaller too, as is the new phase 0 zero. A returns that phase 0 zero with a family of phase 1 tokens smaller than the trimmed W. In B dispatch those tokens decrease. The retained Y portion ends in a phase 4 zero, which can gain any pure numerical forest and still stays below b. At the final bare call the X,Y portion with that zero also fits below the old group. B therefore returns a phase 4 zero with only pure children. The final call substitutes copies of such a zero for b, a strict decrease and exactly the required return bound.

Every invocation has now been justified. Finish the initial unary path by returning towards the root as in note 324. We may choose multiplicity one at the outermost saved application. This proves termination whenever the guard is respected. In particular $n_1=1$ always respects it.

## What follows for D at five

After the first two real moves the depth-three 4 has five children labelled 4. If the run finishes, the last child must reach zero with its four earlier siblings intact by the [waiting lemma](322-forcing.md). Duplicating the residual parent at that instant is an impure copy at phase 1. If the run continues forever, it must encounter such a copy as well, since avoiding it would force termination by the theorem. Thus the guard must fire at some finite step in either case.

The first *opportunity* at phase 1 is move 32, at depth 49. It copies a zero leaf. [The large calculation](326-wave.md) remains within the permitted cases much longer. The open task is to admit a phase 0 residual containing positive labels as a waiting child of phase 4. Such a child can itself use the earlier frames on activation. The pure-forest argument cannot justify that call.

## Coverage and replay

Of the 32 choices of which phases may have index greater than one, 21 pass the three-class theorem at every height. At height five another three pass this proof. Eight masks remain outside these two tests. The counts measure the scope of these tests alone. For example, [earlier methods](320-window.md) already cover every mask at height four.

~~~sh
python3 hydra_frames.py
python3 -m unittest test_hydra_frames
~~~

The [tests](../test_hydra_frames.py) compare 750 bounded examples with direct steps, including cases where a guard or a step budget stops the comparison. A guard hit or budget limit gives no divergence conclusion. The arbitrary-height and four-class arguments are handwritten.
