# 462. A third copy destroys the 43-bit construction

The [43-bit program](461-shorter.md) scores more than the 44- and 46-bit entries. An obvious experiment is to add one more occurrence of the duplicated variable. Both 47-bit arrangements fail. In fact **every binary application tree with three or more leaves F has no full β-normal form**.

~~~text
D = λf z.f (f z)
F = λx.x (λy.y D x)

(λu.u u u) F     01000101101010000110000101100000011100111010110
(λu.u (u u)) F   01000110011010000110000101100000011100111010110
~~~

We consider full β-reduction without η. No claim about weak-head divergence is required. Write $T(X)=\lambda y.y\,D\,X$ with fresh y and $P_j=\lambda z.F^{[j]}z$. As before $Z[A,B]_r$ denotes Z followed by r copies of the argument pair A,B. Report [461](461-shorter.md) establishes

$$
 F F\to^*P_m,\qquad P_j D\to^*C_{G(j)}
$$

for the particular even $m=G(G(H_8))$ and every even $j\ge2$ in the second identity. The first reduction stops before expanding the F calls under the binder. For any positive r, $C_r P_j\to^*P_{jr}$ by direct composition.

## A computation that pays for another copy of itself

For any closed X, $F(T(X))\to^*T(T(X))\,D\,X\to^*D\,D\,T(X)\,X\to^*X[D,X]_4$. Therefore

$$
 F P_j\to^* F^{[j]}(T(P_j))
 \to^* F^{[j-1]}\big(P_j[D,P_j]_4\big).
$$

Each pair replaces $P_a$ by $C_{G(a)}P_j\to^*P_{jG(a)}$ whenever a is even and at least two. Starting at $a=j$, the multiplier **j remains fixed through all four pairs**. Every new index is even and at least two. Thus $F P_j$ reduces to $F^{[j-1]}P_b$ for another such b. At least one F is still waiting. Repeat at the innermost application forever.

The three possible minimal trees with at least three leaves, assuming each child has at most two, are

$$
 F(F F)\to^*F P_m,\quad
 (F F)F\to^*F^{[m-1]}(F F)\to^* F^{[m-1]}P_m,\quad
 (F F)(F F)\to^* P_m P_m\to^*F^{[m]}P_m .
$$

Each admits the infinite reduction above. Every larger tree contains one such subtree. All abstractions use their argument, so the non-erasing argument proved in [460](460-descent.md) rules out any full normal form. One copy is already normal and two copies normalize by 461. This gives a complete classification in this grammar. Other operations in the leaves can behave quite differently.

Run `python3 -BO small43.py`. The [finite check](../small43.py) reconstructs the 47-bit sources, exposes the four pairs at even indices two through eight and verifies composition with factors two and three by β-contractions under a binder. The unbounded recursion proof is handwritten.
