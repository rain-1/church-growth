# 534. Use the top paint only once

> [Starting after the first move](538-first.md) improves the comparison to $E(4n-2)$ from input two. It uses the same local repair and ranking.

Fix $H_2=\lambda g a b y.y\,g\,g\,a\,b\,y$ and

$$
P=\lambda m.m\,H_2\,m\,m\,m\,m.
$$

Apply this 61-bit function to a Church numeral $C_t=\lambda f x.f^{[t]}x$ supplied separately. Use full β-normalization without η and write $p(t)$ for the literal output index at positive inputs. Put $B_j=D_0 D_j0$ and $E(j)=F_{B_j}(j)$ with [the project's Buchholz branches](352-branches.md).

**Theorem.** For every $n\ge1$,

$$
\max_{1\le t\le n} p(t)< E(4n+4).
$$

The same bound works if any positive starting height at most $n$ and any positive repetition count at most $n$ are chosen independently. The [previous coefficient](359b-linear.md) was ten. This argument alone does not settle $p(n)$ versus $E(n)$.

[Lean proof of the local update](../Church/OrderedRepair.lean) · [Finite checker](../hydra_caps.py) · [Why four is sharp in this model](536-five.md)

Three changes work together. We charge the second reserve coordinate for a raw label. We use the order of waiting siblings to **increase the first reserve at a copied root** in one tight case, without changing any waiting child. Finally we spend only one ordinal constructor per top-painted node. The last change ensures that the shorter ordinal benchmark can pay for the initial tree.

## The machine and the old obstruction

For $1\le d,t\le n$, use $M=C_t$ and $X_0=M,\ X_{i+1}=H_2 X_i$. Start at $X_d M M M$. Termination follows from [Two](../Church/Two.lean). If the run saves $m$ heads, [the readout](../Church/Evaluation.lean) is $t^{t^m}$.

Application $U V$ attaches $U$ as the last child of $V$. At a positive head $i+1$ write $A,B,W$ for its first three residual ancestors, nearest first. The update replaces that leaf by two nodes labelled $i$ above a copy of $W$. Every earlier child of $W$ goes with the copy. A zero head repeats its residual parent $t$ times, or makes one save and disappears at depth one.

Keep the local conditions from [356](356-reserves.md). At each node use a triple $s$ with parent triple $p$, subtraction truncated at zero and inequalities coordinatewise.

$$
s_0\le s_2\le s_1\le s_0+3,\qquad
s_1\le p_0+3,\quad s\ge R(p),
\qquad R(p)=(p_1-4,p_2-1,p_0-1).
$$

Suppose we require the old uniform floor $s_0\ge k b$ at each label $b$ and only decrease the reserve of the copied root. For $1\le k\le7$, put $Q=k(i+1)\ge9$. The four flat triples $[Q-9],[Q-6],[Q-3],[Q]$ along a path with labels $0,0,0,i+1$ satisfy all local conditions. Yet the edge from the second new link to the copied root forces that link's first coordinate to be at most $Q-8<ki$. This rules out the old all-state repair at these scales. The obstruction makes no claim of reachability.

## A charge that can use the second coordinate

Put $H=4n+3$, $\ell(0)=0$ and $\ell(b)=4b+3$ for $b>0$. At a node of label $b$ write $e(s)=\max(s_0,\ell(b))$. Require $e(s)\le s_1$ and $s_0\le H$. Two new conditions matter.

1. For a grandparent $p$ and grandchild $s$ require $e(p)\le s_0+5$.
2. If a child has first coordinate at least its parent's first coordinate, **every earlier sibling has first coordinate at least that child's**.

Initially take $[H-1]$ at the root and $[H]$ elsewhere. The first three raw layers have zero labels. Their reserves stay fixed at these values, since no positive move replaces them and repetition preserves their depths. Repeating adjacent equal copies or deleting a leaf preserves all conditions.

Let $a,b,w$ be the reserves of $A,B,W$. Write $L=\ell(i)$ and $\vee$ for coordinatewise maximum. Use the following new reserves.

$$
\begin{aligned}
x&=R(a)\vee[e(w)-6]\vee[e(b)-5],\\
y&=R^2(a)\vee[e(w)-3]\vee[e(a)-5]\vee(L-3,L,L-3),\\
r&=\max(w_0,L-4),\qquad z=(r,\max(r,e(w)),r).
\end{aligned}
$$

The new path reads $a,x,y,z$. The first two new nodes have label $i$, and $z$ is the reserve at the copied root. Abbreviate $j=x_0$ and $q=\max(j,e(w)-3)$.

### Check the local inequalities

The head has charge $4i+7$, so $a_0\ge4i+4$, $b_0\ge4i+1$ and $w_0\ge4i-2$. In particular $a_0,b_0>0$. We have

$$
 j<\min(a_0,b_0),\qquad y_0\le q,\qquad q\le\max(j,w_0).
$$

For the first inequality use $a_1\le\min(a_0,b_0)+3$, $e(w)\le a_0+5$ by the grandparent condition, $e(w)\le w_1\le b_0+4$, and $e(b)\le b_1\le\min(b_0+3,a_0+4)$. For the second, $a_2-5,e(a)-5\le j$ and $L-3\le j$. For the third, $e(w)\le w_0+3$.

The $R$ operation and maxima preserve the ordering and spread of coordinates. The first link covers $L$ in its second coordinate since $a_2-1\ge4i+3$. The second link has the explicit floor. Their first coordinates are at most $H$. For $z$ use $w_0\le r\le H$, $e(w)\le w_0+3$.

* On $a\to x$ we have $x\ge R(a)$ and $x_1\le a_0+3$ by the strict bounds on the added flat terms.
* On $x\to y$ use $R(x)=R^2(a)\vee R([e(w)-6])\vee R([e(b)-5])$. The last two terms are covered by $[e(w)-3]$ since $e(b)\le w_0+3$. Also $y_1\le j+3$ follows from $a_0-2\le j+3$, $L\le j+3$ and the definition of $j$.
* On $y\to z$ we need $z_1\le y_0+3$. This follows from $e(w)\le y_0+3$ and $L-4\le y_0$. For $z\ge R(y)$ it suffices to show $y_1\le r+4$ and $y_0,y_2\le r+1$. Use $a_1\le b_0+3\le w_0+6$, $e(w)\le w_0+3$, and $L\le r+4$.

The grandparent conditions $e(b)\le x_0+5$ and $e(a)\le y_0+5$ are explicit. Also $e(x)\le r+5$ since $L\le r+4$, $a_1\le w_0+6$ and $e(b)\le w_0+3$. At the old sibling list $x_0<a_0$, so no new sibling obligation arises. The other new links have just one child.

### How a waiting sibling finances an increase

Consider any earlier child with reserve $s$ in the copy of $W$. If $r=w_0$ then $z\le w$ with unchanged first coordinate. All its old child edges and all grandparent obligations originating there are preserved. For the remaining condition $e(y)\le s_0+5$ we already know $y_0\le w_0+1\le s_0+5$. If $L>w_0+1$, then $i>0$ and $b_0\ge L-2\ge w_0$. Thus $s_0\ge b_0$ by sibling order, which suffices.

If $r>w_0$, the only possibility is $i>0$ and $w_0=L-5$, with $r=w_0+1$. Now $b_0\ge w_0+3$, so every earlier $s$ has $s_0\ge w_0+3$ and $s_1\le w_0+3$. All three coordinates equal $w_0+3$. This proves $z\to s$ and $e(y)\le s_0+5$. For any child $u$ of $s$ we have $u_0\ge s_1-4=w_0-1$ and $e(z)\le w_0+3$, so $e(z)\le u_0+5$. Raising the parent's first coordinate weakens the sibling test. Every deeper obligation is unchanged.

## Physical simulation without the dummy chain

Use [the chain simulation of 359b](359b-linear.md). Each raw node is a unary physical chain of length at least $n$ with paints at least $s_0$ and at most $H$. At a node of raw label $b$ its first $b$ positions also cover the parent's first coordinate. Start with exactly $n$ positions per chain all at $H$ and add a single zero sentinel above the tree.

Keep the first $i$ inherited guards at the head, expose position $i+1$ at paint $j+1$, and make $3n$ nested copies of the path context from the nearest ancestor of paint at most $j$. The strict margin at both intervening ancestors guarantees that the copy reaches $W$. Trim the final block at the inner node of $W$, keeping its earlier children. Delete other side trees from the copied path. There are three boundary choices.

* When $w_0\le j$, group the blocks into three groups of $n$. All new positions are at least $j$, including the retained guards. Here $q=j$ and $r\le j$ since $L-3\le j$.
* When $w_0>j=q$, keep the entire last $W$ chain, use $n$ blocks for $x$ and all intervening positions for $y$. Here $r=w_0$.
* When $q>j$, the parent of $W$ covers $e(w)-3=q$ by the edge condition. This parent exists. Indeed at the raw root $w_0=H-1$ and $a_1=H$, so $j\ge H-4=e(w)-3$. Keep the full last chains of $W$ and its parent for $z$ and $y$ and use the preceding positions for $x$. Again $r=w_0$.

These choices meet the first coordinate and inheritance requirements exactly as in 359b. In the case $r>w_0$ each earlier child's entire chain already covers $w_0+3$, sufficient for its new inherited charge. Repetitions pass through spacers using a second copy trimmed to a zero trigger. A save deletes the leaf chain. All actual physical actions use only deletion, leaf lowering, repetition and context copying.

The initial physical size is $S=4n+1$. Each raw move takes at least one physical move. Between raw boundaries the size grows by at most $\max(t,3n+1)\le4n$.

## Shorten the rank at the top

Write $R_F$ for the decreasing list of the principal values of the roots of a physical forest $F$. For a physical node $v=i[F]$ define $V(v)=D_i A(v)$, with

$$
A(v)=
\begin{cases}
 R_F & i=H,\\
 M_i(F)+D_H R_F & i<H.
\end{cases}
$$

Addition is ordinal addition. In a forest $M_r$ is the maximum of zero and the following contributions of nodes reached along a path with **every** paint at least $r$, starting from a forest root.

$$
\widehat A(v)=\max(D_H0,A(v)).
$$

This floor matters. Without it, lowering a top-painted leaf to a smaller paint would increase its contribution from zero to $D_H0$.

**Legality.** Induct on the tree with the [support test](352-branches.md). For every child of paint $H$ its argument $a$ already satisfies $G_H(a)<a$ and all indices are at most $H$. Thus $a<D_Ha$, since even a leading $H$-principal of $a$ has argument strictly below $a$. Consequently $G_H(R_F)<R_F$ and $R_F<D_H R_F$, just as in [362](362-upper.md). This proves the top case.

For $i<H$, the appended principal is legal. The prefix is zero, a cap or a previously legal argument. Any summand of smaller index than $H$ in the prefix disappears on addition. For all $r\le i$, each member of $G_r(A(v))$ is below $A(v)$ or bounded by a descendant contribution visible in $F$ at threshold $r$. In the top case every support member comes from a visible child's argument or its support. In the lower case the final summand exposes $R_F<A(v)$ and its support. The surviving prefix uses the induction hypothesis along an already visible path. The cap itself exposes only zero. Setting $r=i$ proves legality in the lower case since $M_i(F)<A(v)$ there.

**Descent.** A strictly decreasing child list with weakly decreasing visible maxima propagates through a parent. At paint $H$ its argument is exactly that list. At a smaller paint use strict increase of $D_H$ on legal arguments and monotonicity of ordinal addition in the prefix. Taking the maximum with a fixed floor preserves the weak inequalities. Deleting a subtree, lowering a leaf or repeating the parent of a zero leaf therefore works as in [359](359-upper.md).

For a positive copy, the active leaf has paint $j+1$, the anchor paint is $i\le j<H$ and every intervening paint exceeds $j$. Write $F_*=C[j+1]$ for the old forest at the anchor and $F_k=C[z_k]$ for the replacement with $z_0$ a zero leaf and $z_{k+1}=j[F_k]$. At thresholds above $j$ the new hole is invisible. Its principal strictly decreases by root paint. Thus along the intervening path all arguments strictly decrease, including at the top paint, and $R_{F_k}<R_{F_*}$.

At threshold $i$ the only additional contribution can come from the hole. The original maximum already covers the cap because the path to the leaf is visible. The anchor and all new block roots are below $H$, so the [nested-copy estimate of 359](359-upper.md#3-why-the-fresh-principal-pays-for-the-copy) applies unchanged. More explicitly, $M_i(F_k)$ is at most the old maximum plus $D_H R_{F_0}+\cdots+D_H R_{F_{k-1}}$ by induction. Hence

$$
 A(i[F_k])\le M_i(F_*)+D_H R_{F_0}+\cdots+D_H R_{F_k}
 < M_i(F_*)+D_H R_{F_*}.
$$

Each new block argument satisfies the same upper bound since $M_j\le M_i$. At thresholds $r\le i$ all new contributions therefore lie below the old anchor argument or were already visible. Above $i$ the anchor is invisible. This proves descent through the rest of the tree.

## The initial comparison now fits

The sentinel rank lies in $[B_1,B_{H+1})$ throughout. A top argument has at most as many summands as children. A lower argument appends at most one to a descendant argument or the cap. A leaf has list length at most one. A nonempty forest supplying a cap has at least one node, so the argument length never exceeds subtree size. The binary nesting estimate of [359](359-upper.md#4-controlling-the-size-of-the-descent) therefore still gives comparison cost at most $2S^2+2$ at size $S$. The top case omits a constructor and the floor contributes nesting one.

Initially all $4n$ nonsentinel nodes have paint $H$. Their singleton values, from the bottom up, are $D_H0,D_H^20,\dots,D_H^{4n}0$. The sentinel's last summand absorbs its visible prefix, giving

$$
a=D_0D_H^{4n+1}0,\qquad c(a)=4n+1.
$$

Let $x=H+1=4n+4$. Then $c(a+1)\le4n+2\le x$. The first call gives $z=F_a(x)\ge2^x\ge\max(256,2n,2(4n+1)^2+4)$ for $n\ge1$. The last inequality holds at one and the exponential grows by a factor 16 at each increment. The chain multiplier $4n$ fits [Control](../OrdinalBridge/Bridge/Control.lean) at parameter $2n$. The [seven-call argument](359-upper.md#5-seven-calls-suffice) now gives

$$
t^{t^m}\le (2n)^{(2n)^m}<F_a^{[7]}(z)
=F_a^{[8]}(x)\le F_{a+1}(x)\le F_{B_x}(x)=E(x).
$$

The last comparison uses [the uniform charge bound](358-uniform.md). The argument is uniform in both initial parameters and does not use monotonicity of a row in its input.

## Replay and status

Run `python3 -B hydra_caps.py`. The [checker](../hydra_caps.py) covers 261,284 local repairs with initial ancestor first coordinates through 24 and exhibits the seven old floor obstructions. In 1,539 cases the simple edge estimate for an earlier child needs strengthening. Nine raise the copied root. It also checks legality and descent with paints zero through three on 3,941 sentinel trees of size at most five, using 7,796 prunings, 5,910 leaf lowerings, 11,820 context copies and 2,512 repetitions. These are finite checks of a handwritten proof. The [Lean module](../Church/OrderedRepair.lean) checks the general local repair, including the exceptional increase, the earlier-child conditions and the price available near the root. The full translation into physical moves and the modified ordinal ranking remain handwritten. The proof also uses the existing checked growth arithmetic and normalization theorem.

~~~sh
lake build Church.OrderedRepair
lake env leanchecker Church.OrderedRepair
~~~
