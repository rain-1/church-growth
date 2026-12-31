# 635b. When one tower is two levels taller

~~~text
37.18675853  0100011010000001011100001100110110110
             (λx.x x) (λa b.a (λc.c (c b)) a)
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$, $n\ge40$. Brackets denote iteration and $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η, with only literal numerals up to renaming contributing to the running maximum.

Put $D b c=c(c b)$, $H a b=a(D b)a$ and $T_i=D^{[i]} M$. Let N denote numerals of index at least n with the parity of n, and $P_j$ a waiting power $[T_j]_p$ with a count of the same kind. A power of M is a numeral. The [search](../gap635.py) proved this table for **every** $i\ge24$.

| i modulo four | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| $T_i T_{i+2}$ | $P_{i-3}$ | $P_{i+1}$ | $P_{i+1}$ | N |

There is a direct use in this source. In an internal call one branch manufactures a numeral, the other a waiting power of height $2n^2-1$. We do not know the score of the whole program.

## How the gap of two appears

Write $Y_i=H^{[i]}H$. The input gives

$$
 H H M=T_1(D H)T_1=(D H)^{[2]} M\, T_1=Y_{2n^2}T_1 .
$$

Indeed $(D H)M=[H]_{n^2}$ and $(D H)[H]_p=Y_{2p}$. Each $Y_{j+1} z$ reduces to $Y_j (D z) Y_j$. Descending to the inner operator exposes $Y_1 T_{2n^2}$. Now $Y_1 b=(D H)^{[2]} b\, (D b)$. Hence we encounter $(D H) T_{i+1}$ with $i=2n^2-1$.

Set $x=T_i$ and $G_x=H(H x)$. Direct expansion gives

$$ (D H) T_{i+1}=G_x(G_x x),\qquad G_x x=(T_i T_{i+2} T_i)(H x). $$

* For odd n, i is one modulo four. Thus $T_i T_{i+2} T_i=T_{i+1}^{[p]} T_i$. Its first step gives N, and the remaining even count preserves N. Hence $G_x x$ is a waiting power of $H x$.
* For even n, i is three modulo four. Thus $T_i T_{i+2} T_i$ is $P_i$, and $G_x x$ requires $T_i^{[p]}(H x)$.

For the first branch we used $T_{j+1}T_j\in N$ and $T_j^{[2]} N\in N$. To check these together, $T_1$ preserves N and $T_1 T_1=T_1^{[2]}M$ is numerical. Also $T_1$ sends powers of M to N. Induct with the formulas

$$
T_{j+1} T_j=T_j^{[2]}T_j,\qquad
T_{j+1} T_{j+1}=T_{j+1}^{[2]}T_j\in P_j,\qquad
T_{j+1} P_j=T_j^{[2p]}T_j\in N .
$$

The first pair is numerical since $T_j T_j$ gives a power of its parent which $T_j$ sends to N. All subsequent pairs preserve N. Since $T_{j+1}N$ gives $P_j$, this also proves pair preservation at the new level.

## Verifying the infinite table

All ordinary products of N, towers and powers normalize to ordinary data. A numeral on a numeral is exponentiation, and on an operator it forms a power, multiplying existing counts. For $i,j\ge1$,

$$
T_i C_t=[T_{i-1}]_{t^2},\qquad
T_i T_j=T_j^{[2]} T_{i-1},\qquad
T_i [T_j]_p=T_j^{[2p]} T_{i-1}.
$$

Counts keep the required parity and size. Induct on maximum height. A highest tower on lower data uses only lower products. A highest argument calls the highest tower repeatedly from the lower left parent. In both cases the result is numerical or a power strictly below the maximum. Additional copies act on lower data. This proves termination and the strict drop together. All the displayed data also normalize in isolation, by applying the outer constructor to a fresh variable and normalizing the children of its variable head.

The checker stores 0 for N, positive j for $T_j$ and negative j for $P_j$. Here is how it avoids a general formula in two unbounded, independent heights.

1. Ask only for gap two at all four residues of the left height. To propose an answer for one residue, gap and right power flag, take the first representative $i\ge24$ and evaluate the finite product. Propose N if numerical, otherwise record the output height **relative to i**.
2. Unfold one bare product with a shared symbolic shift $+4k$, $k\ge0$, on every nonzero height. Each required call has the same shift on both sides. Enqueue its residue, gap and power flag. Require exact agreement with the proposed answer, including the offset.
3. For $2p$ calls, demand a repeated state in the first 80 steps with period one or two. The actual count is even and at least 80. Use the state on the cycle at an even step. Equality of tags includes the symbolic offset. Concrete exponents can change on each visit since the call rule applies to every representative.
4. The smallest symbolic left height allowed is 18. Check the overlap from 18 through 23 by direct finite recursion for every rule. A call whose representative lies there is now covered both on the first few literal instances and when the shift takes it into the infinite tail.

The work list closes at **59 rules** with gaps from $-5$ to 4. Correctness follows by induction on the already terminating evaluation of an actual product. All subcalls in the checked unfolding use smaller evaluation trees. For an orbit, apply this reasoning through every actual copy, repeating the validated transitions after a cycle. Thus the proposals become consequences of the equations. The search fails with stride one or two. That failure only rules out this particular form of table for those strides.

~~~sh
python3 -B gap635.py
python3 -B -m unittest test_gap635
~~~

[Tests](../test_gap635.py) include the open β identities, comparisons of every rule against literal rows out to 72, and rejection of an insufficient orbit budget. The reduction from the source and the well-foundedness argument are handwritten. The next question is how the surrounding $G_x$ acts on these two kinds of result.
