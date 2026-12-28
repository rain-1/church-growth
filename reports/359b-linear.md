# 359b. Put the decrement counter in the length of a chain

Let $H=\lambda g a b y.y\,g\,g\,a\,b\,y$, $C_t=\lambda f x.f^{[t]}x$ and

$$
P=\lambda m.m\,H\,m\,m\,m\,m.
$$

On positive inputs use full β-normalization without η and write $p(n)$ for the output index. Put $B_i=D_0D_i0$ and $E(i)=F_{B_i}(i)$ with [our fundamental sequences](352-branches.md). This is the diagonal at the limit $\psi_0(\Omega_\omega)$ in [357](357-buchholz.md).

**Theorem.** For every $n\ge7$,

$$
\boxed{ E(n-5)<p(n)\le\max_{1\le t\le n}p(t)<E(10n+2). }
$$

In particular each function beats the other after an explicit linear rescaling of its argument. The result still leaves $p(n)$ versus $E(n)$ open. We need no assumption that either one is monotone. The upper proof combines a **handwritten tree invariant** with [Lean arithmetic](../OrdinalBridge/Bridge/Control.lean). The lower bound is [fully checked](355-lean.md).

## One theorem for three clocks

Let $A(h,t)$ be the numeral index of $H^{[h]} C_t$ applied to three further copies of $C_t$. Set $A^+(h,t)=t^{A(h,t)}$ for the result after one additional argument $C_t$. For any $1\le t\le h\le n$ and $n\ge7$,

$$
 A(h,t),\ A^+(h,t) < E(10n+2).
$$

For $t\ge7$ and $t\le h\le t^t$, both also exceed $E(h-5)$. Use [launch_two](../Church/Launch.lean) with index $h-5$ and width parameter $h-2$. The request $h-5$ fits under $t^t$, and $h-2\le t^{t^t}$ pays for the width. [Finite.lower](../Church/Bounds.lean) applies. Thus the relevant scale of the diagonal for the four programs of [359a](359a-race.md) is their **starting height** $t$, $t^2$ or $t^t$, up to a constant factor.

This yields a comparison that the previous quadratic upper bound did not give. For every $n\ge11$,

$$
\max_{1\le t\le n}\{A(t,t),A^+(t,t)\}
 < E(10n+2)< A^+(n^2,n).
$$

Indeed $10n+2+5\le n^2$. The launch can request $10n+2$ directly. This proves that the strict 69-bit quadratic program beats the entire prefix of both the 61-bit program and its strict 65-bit extension. With the [power-clock comparison](359a-race.md) we get a strict ordering of these three groups of running maxima from eleven onward.

## The new invariant

[359](359-upper.md) assigned a decreasing rank to physical trees. The first implementation used labels as high as $10h(h+1)$ for a raw input of height h. The factor $h+1$ ensured that decrementing a raw head could buy one extra guard while keeping the main labels far apart. We can store that finite counter in the **number of nodes** available along a chain instead.

Use the same raw machine and reserves $(s_0,s_1,s_2)$ as in [356](356-reserves.md). Read the tree from its root towards the active last leaf. At a raw node of label b require

$$
10b\le s_0\le s_2\le s_1\le s_0+3 .
$$

For a child s of p require

$$
s_1\le p_0+3,\qquad p_1\le s_0+4,\qquad
p_2\le s_1+1,\qquad p_0\le s_2+1 .
$$

Replace each raw node by a physical unary chain subject to three requirements.

1. Its length is at least h. Every paint is at least $s_0$ and at most $10h$.
2. **The first b nodes also have paint at least $p_0$**, where p is the parent reserve. The raw root has label zero.
3. All raw children hang from the innermost node, in their original order.

Start each of the four raw nodes at the constant reserve $10h$ in all three coordinates. Give each a chain of exactly h nodes of that paint. Place above the root one dummy chain of h nodes of the same paint, and then a zero sentinel. The initial physical size is $5h+1$.

A save deletes the entire head chain. For a zero repetition trim the head to one physical zero. As in [359, §1](359-upper.md), repeat the innermost residual parent twice, trim the second copy to zero, and continue outwards until the complete parent can be repeated t times. The surviving chains retain exactly the same parent obligations. The final size is at most t times the old size.

## A positive move

Write W, B, A for the third ancestor, grandparent and parent of a raw head $i+1$. Lowercase w, b, a denote their reserves. The head must become a path of two i nodes with reserves x and y, then a copy of W with its active child removed. Use truncated subtraction and coordinatewise maxima as in [Prices](../Church/Prices.lean).

$$
\begin{aligned}
x &= \max((w_0-6)\mathbf1,(a_1-4,a_2-1,a_0-1)),\\
y &= \max((w_0-3)\mathbf1,(a_2-5,a_0-2,a_1-5)),\\
j &= x_0,\qquad q=\max(j,w_0-3).
\end{aligned}
$$

The [local inequalities of 356](356-reserves.md) give $j<a_0,b_0$, $y_0\le q$, and all the reserve conditions on the new edges $a\to x\to y\to(w_0,w_0,w_0)$. Resetting W to this flat reserve preserves the earlier child edges and their inherited first-coordinate obligations. Also $q\le10h$.

**Spend one guard.** Keep the first i nodes of the old head chain. Trim its $(i+1)$-st node to a leaf and lower it to $j+1$ if necessary. This works since its paint is at least $a_0$. The i retained nodes will supply the entire new inheritance from A to x.

**Copy once with multiplicity $3h$.** The nearest physical ancestor of paint at most j exists by the sentinel. Every node of A and B, as well as the i retained nodes, has paint above j. Therefore the copy reaches at least the innermost node of W. Each of the $3h$ nested blocks starts with a new j and follows the old intervening path of paints strictly above j.

In the innermost block, stop at the innermost node of W, keeping its waiting children and deleting its active child. If this node was the selected anchor, the new j itself carries those children. In **every** copied block delete all other waiting side trees. Keep the original uncopied context intact. The result attached under A is now a single chain with the required forest at its end. Each block contributes at least one node, including the truncated final block.

Where to draw the two new boundaries depends on the price of W.

* **$w_0\le j$.** Use the i old nodes and the first h blocks for x, the next h blocks for y and the final h blocks for the copy of W. Every block paint is at least $j=q\ge w_0,y_0$. This also works when the anchor lies outside W.
* **$w_0>j$ and $q=j$.** The entire old W chain is present in the last block. Keep it as the new W. Start y after the first h blocks and end it just before that chain. There are at least $2h-1\ge h$ full blocks available for y. W pays the inheritance from y because $w_0>j\ge y_0$.
* **$q>j$.** The parent of W has first coordinate at least $w_0-3=q$ by the edge inequality. At the top the dummy chain pays this price. Thus both the W chain and its parent's chain are present in full in the last block. Use them for W and y respectively, after trimming the parent's side trees. Everything before them goes to x. The parent chain pays both $y_0$ and j, and W pays $y_0$.

In each case the first i nodes of x pay $a_0$, the first i of y pay j and the entire new W chain pays $y_0$. The remaining children of W have unchanged obligations. The use of a positive context copy guarantees strict ordinal descent even if the preliminary trimming had no effect.

## The first call pays for the extra nodes

Let S denote physical size at raw step boundaries. A positive move makes at most $3h$ copies of a subcontext, hence $S'\le(3h+1)S$. The zero and save cases also satisfy this bound since $1\le t\le h$. This fits the general chain of [Control](../OrdinalBridge/Bridge/Control.lean) at parameter $2h$, where the permitted multiplier is $\max(4h,21)$.

Use [the rank of 359](359-upper.md) with fresh index $10n+1$ for every $h\le n$. Every sampled rank a lies between $B_1$ inclusive and $B_{10n+2}$ exclusive, with cost at most $2S^2+2$. We need a better bound **only on the initial rank**.

Initially the tree is a unary chain of equal paints, apart from the zero sentinel. Each argument of a node in the rank has a single summand. Indeed the leaf starts with $D_{10n+1}0$. The first nonleaf has a positive child rank instead of an empty forest. Further up, the child's principal is larger than the grandchild's, by induction because consecutive nonsentinel paints agree. The new high summand therefore absorbs the entire visible prefix under ordinal addition. The same argument applies at the sentinel. Each physical node contributes two singleton constructors. At depth $d=2(5h+1)$ the [comparison cost](358-uniform.md) is $d-1$, by the singleton recurrence $c_{r+1}=\max(r,c_r,2)$ with $c_0=1$.

Put $x=10n+2$. We have paid $c(a)+1\le x$ initially. One call of $F_a$ raises x to at least $x^2$, which is at least $256$, $2h$ and $2(5h+1)^2+4$. Now the [chain argument of 359](359-upper.md) applies without change. Seven further calls pay for the ordinary answer and nine for the extra-argument answer, even with both bases raised to $2h$. All ten fit into $F_{a+1}(x)\le E(x)$. This proves the claimed upper bounds.

## Checks and limits

[Control.linear_prefix](../OrdinalBridge/Bridge/Control.lean) proves the numerical estimates from a rank chain and the initial cost bound. [Race.square_at and square_vs_linear](../OrdinalBridge/Bridge/Race.lean) check the quadratic launch and the resulting comparison, respectively. The launch is unconditional. The comparison takes the chain hypothesis. Run `cd OrdinalBridge && ./replay.sh`.

Run `python3 linear_paint.py` for [4,000 seeded local examples](../linear_paint.py) of the positive move and 4,000 zero repetitions. There are 565 low, 2,794 high and 641 expensive positive cases. In 95 low cases the physical copy reaches above W. The checks exercise the chain boundaries, waiting children, price constraints and size bounds. They make no reachability claim. The translation to physical trees, rank descent and initial rank calculation are mathematical arguments outside Lean.

This locates the growth up to a linear change of argument. It does not show that the coefficient ten is necessary or that the two-copy hydra eventually outruns the unshifted diagonal.
