# 466. Four copies in 51 bits beat Double at 57

Use the 33-bit operator $H=\lambda f y.y\,M\,f\,y$ where $M=C_2=\lambda f z.f(f z)$. The final y is used twice, once to set a repetition count and once to start the resulting iteration. A 51-bit program gets further than [Double](390-level.md) at 57 bits.

~~~text
(λu.u u u u) H
010001010110101010000001010110000001110011101011010
~~~

Every binary application tree of copies of H has a full β-normal form. The largest answer at each leaf count comes uniquely from the left spine. The winners with five and six copies improve on the four-copy answer, but all 64 trees from two through six copies score less than an intermediate index at level **six** in [w218](383-triple.md). That 61-bit source reaches level $2\uparrow\uparrow18$. No unrestricted maximum follows.

Use unshared BLC syntax, full normalization without η and left association. Write $C_n=\lambda f z.f^{[n]}z$ with brackets denoting iteration. All comparisons are handwritten. The executable checks are described below.

## Two ladders and a multiplication rule

Define $X_i=H^{[i]}H$ and $Y_i=H^{[i]}M$. For a closed term P write $P^a$ for a unary power $\lambda z.P^{[a]}z$, using P itself at exponent one. All uses at exponent one below are either on an argument or abbreviate an unchanged term. For a positive integer a, $P^a$ applied to an argument makes a copies of P in composition. Applying M to this operation doubles a. Reducing under the binder directly verifies the product, with no η rule.

The single local move

$$
 (H U)V\to^* V\,M\,U\,V
$$

explains every successor below. All rows start at zero. First $Y_i C_x$ gives $C_{f_i(x)}$ for $x\ge2$ and $X_i Y_j$ gives $Y_{B_i(j)}$, where

$$
\begin{aligned}
 f_0(x)&=x^2,& f_{i+1}(x)&=f_i^{[2^x]}(x),\\
 B_0(j)&=j+1,& B_{i+1}(j)&=B_i^{[f_j(2)]}(j).
\end{aligned}
$$

The first line uses $C_x M\to^*C_{2^x}$ and the second uses $Y_j M\to^* C_{f_j(2)}$. At a successor the numeral iterates the previous operation on the original operand.

Next consider applying $Y_i$ to positive powers. We obtain

$$
 Y_i(Y_j^a)\to^*Y_j^{R_{i,j}(a)},\qquad
 Y_i(X_j^a)\to^*X_j^{L_{i,j}(a)}.
$$

The exponents have the following exact recurrences.

$$
\begin{aligned}
 R_{0,j}(a)&=L_{0,j}(a)=2a,\\
 R_{i+1,j}(a)&=R_{i,j}^{[f_j^{[a]}(2)]}(a),\\
 L_{i+1,j}(a)&=L_{i,j}^{[R_{B_j^{[a]}(0),i}(1)]}(a).
\end{aligned}
$$

In the R calculation the prefix $Y_j^a M$ is the numeral obtained by applying $f_j$ exactly a times to two. In the L calculation the prefix $X_j^a M$ gives $Y_b$ with $b=B_j^{[a]}(0)$. The next application $Y_b Y_i$ gives a power of $Y_i$ of exponent $R_{b,i}(1)$, ready to act on the original $X_j^a$. Both recurrences now follow by induction on i.

Finally define c by

$$
 c_0(j)=j+1,\qquad
 \boxed{c_{i+1}(j)=c_i^{[L_{B_j(0),i}(1)]}(j).}
$$

Then $X_i X_j\to^*X_{c_i(j)}$. For the successor, $X_j M\to^*Y_{B_j(0)}$. The remaining operation is $Y_{B_j(0)}X_i$ acting on $X_j$, exactly the power supplied by L. These are nested finite recursions in the indicated order, so all of them terminate. Structural induction on an application tree of H now gives a single $X_k$.

To read it back, $H v$ for closed normal v reduces to $\lambda y.y\,M\,v\,y$. Each layer adds 28 bits and the seed H costs 33. Consequently the **exact** score is $33+28k$.

## The choice of parentheses

Each n-leaf tree T is encoded here as $(\lambda u.T[u])H$, at cost $35+4n$. The expression $T[u]$ replaces every leaf with u. Label a leaf by zero and a node with children i and j by $c_i(j)$.

Each $f_i$ is increasing in the argument and increases with i by its iteration formula. Then $B_i(j)$ strictly increases with j and i, and both R and L at least double their positive input and are nondecreasing in their parameters. For R and L this follows successively by comparing the counts and the steps in the displayed recurrences. In particular $L_{d,i}(1)\ge 2^d$ since each higher d allows at least two iterations of the previous row. Already $L_{1,i}(1)\ge4$. Hence

$$
 c_{i+1}(j)\ge c_i^{[4]}(j),\qquad c_i(j)\ge i+j+1.
$$

The c rows strictly increase in either argument, by induction using increasing starting points and nondecreasing counts. Put $a=\max(i,j)$. Then

$$
 c_{c_i(j)}(k)\ge c_{a+1}(k)>c_a(c_a(k))\ge c_i(c_j(k)).
$$

Thus every left rotation strictly increases the root label, even inside a larger tree. This proves unique maximality of the fully left-associated shape.

The left spine starts at 0, then 1, then **65,536**. Indeed $H H H\to^*M M M M H H$ by six head steps, reproducing the phenomenon in [398](398-lower.md). The four-copy tree now computes $c_{65536}(0)$. At each subsequent copy the preceding label chooses the next row.

## Why this beats Double

Use the definitions in [390](390-level.md), writing $v_i$ for that report's finite rows to avoid a clash.

$$
\begin{aligned}
 v_0(x)&=x^2,&v_{i+1}(x)&=v_i^{[x]}(2),& A(x)&=2^{v_x(2)},\\
 d_1(x)&=A^{[x/2]}(2),&d_{s+1}(x)&=d_s^{[x]}(2),& K(x)&=d_{2x^2}(2).
\end{aligned}
$$

On even inputs from two, Double produces the numeral of index $K^{[m]}(p)$, with $p=d_2(2)$ and $m=2(p-1)/3$.

First $f_i(x)\ge2^{v_i(x)}$ for $i\ge1$. At i equal to one, $f_1(x)=x^{2^{2^x}}$ and $v_1(x)=2^{2^x}$. For the induction keep x of the $2^x$ calls, lowering the starting point to two and retaining the extra exponential on the last call. Thus $B_1(j)=j+f_j(2)\ge A(j)$ for $j\ge2$.

Now $B_{s+1}(j)\ge d_s(j)$ for $s\ge1$ and even $j\ge2$. At the first step, $f_j(2)\ge j$ allows at least $j/2$ calls to $B_1$. Each later step uses at least j calls, with even intermediate indices as every $B_i$ for $i\ge1$ preserves evenness. Hence for $j\ge3$,

$$
 B_j(0)=B_{j-1}^{[4]}(0)\ge B_{j-1}(2)\ge d_{j-2}(2).
$$

Since the counts at zero are four, $B_j(0)\ge1+3j$ by induction. We conclude that $c_1(j)\ge2^{B_j(0)}\ge 2j^2+2$ on $j\ge2$, and therefore for even $j\ge2$

$$
 c_1^{[2]}(j)\ge B_{c_1(j)}(0)\ge K(j).
$$

At $j=c_2(0)\ge65536$ the iteration count in $c_2(j)$ is at least $2^{B_j(0)}\ge2^p$. Its first $c_1$ call passes p. At least $2m$ calls remain, so $c_2(j)>K^{[m]}(p)$. We have actually used only

$$
 c_{65536}(0)\ge c_3(0)\ge c_2^{[2]}(0).
$$

The 51-bit answer has length $33+28c_{65536}(0)$, strictly above Double's $6+5K^{[m]}(p)$.

## Measuring the six-bit saving

We can say precisely how much room that comparison leaves. Let D be Double's numeral index, $s=5D+6$ its unshared bit length and $e(x)=2^x$. Then

$$
 \boxed{N_{51}>e^{[\,2^{131066}\,]}(s).}
$$

This places a tower of twos of height **$2^{131066}$** on top of the old answer's entire bit length. The height counts exponentiations, not bits.

Indeed $c_2^{[2]}(0)>D$ by the preceding proof. For $x\ge2$,

$$
 c_2(x)\ge c_1(x)\ge 2^{1+3x}.
$$

Thus $c_2^{[3]}(0)>2^{1+3D}>5D+6$ and a fourth call gives $c_3(0)\ge c_2^{[4]}(0)>e(s)$. Every further application of $c_3$ to a value at least two exceeds e there. Finally the four-call inequality iterated down from row 65,536 yields

$$
 c_{65536}(0)\ge c_3^{[4^{65536-3}]}(0)>e^{[2^{131066}]}(s).
$$

The first inequality follows by induction on the row, using monotonicity to replace each call by four calls to its predecessor. The exact length formula only increases the lead. This bound compares two specific terms. The [wiki table](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) jumps from 49 to 61 bits and does not settle optimality in between.

## Why a 59-bit spine still falls short

Write $P=\Phi_0,\ Q=\Phi_1$ for the transformations in [390](390-level.md), acting on increasing functions $h(x)\ge x^2$ of integers at least two.

$$
 (P h)(x)=h^{[2^x]}(2),\qquad
 (\Phi_{a+1}h)(x)=(\Phi_a^{[x]}h)(2),\qquad
 h_b=Q^{[b]}f_0.
$$

These transformations preserve order and the class of functions. In fact $P h\ge h^{[2]}$, because $2^x-2$ steps from two already reach x. By induction $\Phi_{a+1}h\ge\Phi_a^{[2]}h$ pointwise. At two there is equality. For $x>2$ the extra $x-2$ applications of $\Phi_a$ to $u=\Phi_a^{[2]}h$ give at least $u^{[2^{x-2}]}(2)\ge u(x)$ by the doubling property of the transformation. To see the last step, each application of u adds at least two, so $2^{x-2}-1$ steps reach x. This also proves the doubling property at the next level. Strict increase with x follows from the strict increase of each successive value at two.

**Bounding a recursion.** Suppose a family $w_i$ starts with $w_0(z)\le h(x)$ whenever $z\le x$, and $w_{i+1}(z)$ iterates $w_i$ on z a number of times at most $h(x)$ whenever $i,z\le x$. Additional fixed parameters are allowed if bounded by x, and these assumptions must hold for all $x\ge2$ in range. Then for $i,z$ and all parameters at most x,

$$
 w_i(z)\le (P^{[2i]}h)(x)\le (Q^{[2]}h)(x).
$$

For the first inequality note that $(P^{[2]}u)(x)\ge u^{[u(x)]}(x)$. Spend all but two of the $2^x$ calls of $P u$ to reach x, then one to reach at least $u(x)$. The final call permits $2^{u(x)}\ge x+u(x)$ iterations of u from two. Thus two P transformations cover one successor, by comparing successive values against the growing upper bound while the parameters remain fixed.

For the second inequality, $(Q^{[2]}h)(x)\ge (Q h)^{[2^x]}(2)$. Before the last call the argument is at least $2x+1$, since each step adds at least two. The last call gives at least $(P^{[2x+1]}h)(2)$, which covers $(P^{[2x]}h)(x)$ by reserving the last P step. Here $(P^{[2x]}h)(2)\ge x$, so two of the four iterations supplied at two suffice.

Apply this estimate successively with every argument and subscript bounded by $x\ge2$. The middle column bounds both the initial result and the count. The right column then bounds the entire row family.

| Family | Initial and count bound | Result bound |
|---|---|---|
| $f_i$ | $h_1(x)\ge2^x,x^2$ | $h_3(x)$ |
| $B_i$ | $h_3(x)$ | $h_5(x)$ |
| $R_{i,j}$ | $h_4(x)$ | $h_6(x)$ |
| $L_{i,j}$ | $h_7(x)$ | $h_9(x)$ |
| $c_i$ | $h_{10}(x)$ | $h_{12}(x)$ |

Indeed $f_j^{[a]}(2)\le(P h_3)(x)\le h_4(x)$ and similarly $B_j^{[a]}(0)\le h_6(x)$. Therefore the R count inside L is at most $h_6(h_6(x))\le h_7(x)$. For the last line, $B_j(0)\le h_5(x)$ and $h_9(h_5(x))\le h_{10}(x)$.

A six-leaf tree needs five applications of c, so its label is at most $h_{12}^{[5]}(2)$. One further application covers the affine readout since $u^2>33+28u$ for $u\ge32$. Now $h_{14}\ge h_{12}^{[8]}$ pointwise by two uses of $Q v\ge P^{[2]}v\ge v^{[4]}$. The 61-bit block index at level six is $(\Phi_5 f_0)(2)\ge h_{16}(2)$ by repeated level doubling. This proves the claimed upper bound with room to spare.

## Replay

Run `python3 -BO ladder51.py`. The [checker](../ladder51.py) enumerates all 64 source shapes at two through six leaves, checks the literal encodings and launch, and tests both readout formulas, composition and the common local β-rule. Its capped evaluation of c is exact at threshold 65,537. At row zero add one, at $(1,0)$ use 65,536, and all other positive-row cases exceed 65,536 by strict monotonicity. The exact proof for unbounded indices and the comparisons are mathematical arguments.
