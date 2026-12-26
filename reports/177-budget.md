# Paying for a loop that replaces a transformer

Here is a sufficient test for the next scale after [the first-order budget](169-words.md). Use full β-normalization without η and the literal Church encoding as in [note 167](167-landmarks.md). If a program's numerical index on its tail can be reconstructed by the recipes below, then for **some fixed finite j** that index is eventually at most

$$F_{\omega^{\omega^j}}(n).$$

This also bounds its running maximum eventually. Such a program cannot cross every fixed row below $\omega^{\omega^\omega}$. The theorem permits the 41-bit function $R\,n=n\,H\,n\,n\,n$, $H\,h\,f\,y=y\,h\,f\,y$. It is a much coarser estimate on R than the one in note 167. The distinction here is that even the new theorem has a limit on the *kind* of object a loop can carry.

## The recipes

First take the finite recipes in note 169 on ordinary numerical data, including explicitly coded lists and tuples. Include elementary operations and tests, finite cases, counted loops, construction of numerical routines from a fixed recipe, and applications of such routines. A first-order routine P accepts data and returns data. Also allow construction and application of transformers T which accept first-order routines and return first-order routines. Closures can capture the current state at construction. Fixed finite tuples are allowed at each sort. Loops can replace data, routines and transformers by new ones from a fixed step recipe at every iteration. The number of iterations is computed before the loop. There is no unbounded recursion and no evolving object with a transformer as its own input. This final restriction still permits a *fixed recipe* for repeatedly changing the current transformer.

For instance an iteration invariant $N$ represents numerical data. $P=N\to N$ can be implemented by a numerical routine, $T=P\to P$ by a transformer. The endomorphism $T\to T$ can be the fixed body update, but using it as a new loop-carried type would require an additional theorem. This applies to inductive derivations that actually supply the implementations. A mere assertion of extensional closure on Church numerals does not produce a size bound.

## Monotone majorants

Work on a common integer tail starting at $x_0\ge 6$, with the convention of note 167. Use increasing numerical functions p above or equal to successor s as majorants. Order them pointwise. Write $D_0p(x)=p^{[x]}(x)$. Transformer majorants A map such functions to such functions and dominate $D_0$. Require that $p\le q$ on any final interval implies $A(p)\le A(q)$ there. Thus they also preserve tail equality.

Define operators on transformer majorants by

$$
(B_0 A)(p)(x)=A^{[x]}(p)(x),\qquad
(B_{j+1} A)(p)(x)=(B_j^{[x]} A)(p)(x).
$$

They preserve all the stated conditions. This follows by induction from iteration, using that both the current majorant and the argument increase when x increases. Each $B_j$ is monotone and enlarges its operand, and $B_{j+1}A\ge B_j A$. The estimates we need are

$$
(B_j A)(p)\ge A(A(p))\ge (A(p))^{[2]}.
$$

Indeed $A\ge D_0$ and each extra diagonalization admits at least two repetitions.

Say $R_x(p,A)$ holds of the current state when

1. all current data have size at most $p(x)$, counting numbers in unary,
2. each stored routine on data of size at most $y\ge x$ returns data of size at most $p(y)$,
3. for every $y\ge x$ and q dominating p on $[y,\infty)$, each stored transformer sends routines bounded by q on that tail to routines bounded by $A(q)$ on that tail. Here bounded means the size convention of item 2 with y as the lower threshold.

Condition 3 is uniform in the routines supplied later. All three conditions persist when increasing the majorants on the relevant tail or increasing x. We use $p\ge F_5$ on this tail for the proof, taking $x_0$ sufficiently large for all the fixed elementary operations.

## One inductive statement

Every fixed recipe admits some j so that it takes $R_x(p,A)$ to $R_x(C(p),C)$ with $C=B_j A$, uniformly in p and A.

A single call of a stored numerical routine on the current data costs at most $p(p(x))$, covered already by $A(p)(x)$. An elementary data operation costs no more on a common tail. A transformer call on the present routines gives a routine bounded by $A(p)$ directly. Newly constructed routines can be bounded by applying the induction hypothesis for their body on argument sizes up to any $y\ge x$, starting from $R_y(p,A)$. A newly constructed transformer on arbitrary input routines bounded by $q\ge C(p)$ on $[y,\infty)$ can run its body from $R_y(q,A)$. Hence the returned routines are bounded by $C(q)$, exactly the required clause. Finite choices use the largest subrecipe index.

To see the uniformity under repetition, enlarge step indices to a common j. For k successive steps, put $A_0=A$, $p_0=p$ and

$$A_{i+1}=B_j A_i,\qquad p_{i+1}=A_{i+1}(p_i).$$

By induction $p_i\le A_{i+1}(p)$ since $A_{i+1}(A_{i+1}(p))\le A_{i+2}(p)$. Thus it suffices to cover $A_{k+1}$ on arguments at least p. This handles fixed sequences of steps as well as counted loops with $k\le p(x)$.

The count can be *much* larger than x. Put $C=B_{j+1} A$, take any $y\ge x$ and any $q\ge p$ on $[y,\infty)$. At $z=C(q)(y)$ we have $z>p(y)\ge k$, enough steps to pay for the whole loop. Consequently

$$
A_{k+1}(q)(y)
\le A_{k+1}(q)(z)
\le C(q)(z)
\le (B_0 C)(q)(y)
\le (B_{j+2} A)(q)(y).
$$

The final inequality uses two applications of $B_{j+1}$ to A. This supplies both the new numerical bound (take $q=p$) and the uniform transformer bound for any future routines. Compute a loop count first as a separate recipe and use the fixed-sequence case. These arguments prove the induction without assuming a primitive recursive bound on a loop count.

## Identifying the ordinal

Extend the $D_i$ of note 167 to indices $\beta<\omega^\omega$ by

$$
D_{\beta+1}p(x)=(D_\beta^{[x]}p)(x),\qquad
D_\lambda p(x)=D_{\lambda[x]}p(x).
$$

Use the usual last-term fundamental sequences from note 167, now also setting $(\gamma+\omega^\lambda)[x]=\gamma+\omega^{\lambda[x]}$ for nonzero limit exponents. The same induction as in that note gives $D_\beta s=F_{\omega^\beta}$. More explicitly, on a row $F_\alpha$ with $\alpha=0$ or last exponent at least $\beta$, the operation appends one copy of $\omega^\beta$ to $\alpha$. Successors append x copies of the previous power at argument x, and limits use exactly the new exponent rule. A second induction gives $B_jD_\beta=D_{\beta+\omega^j}$ if $\beta=0$ or its last exponent is at least j. The base is the successor definition of D. The step uses x repetitions and the final power of $\beta+\omega^{j+1}$. These identities can equivalently define the needed $D_\beta$ by composing finitely many $B_i$ starting from $D_0$, so no unrestricted monotonicity in ordinal indices is assumed.

Start the recipe with $A=D_0$, $p=F_5$. Then $C=B_jD_0$ satisfies $Cs\ge F_5$ on our tail, and

$$C(F_5)\le C(Cs)\le(B_{j+1}D_0)s=F_{\omega^{\omega^{j+1}}}.$$

This proves the claim after renaming j. The hierarchy is unbounded so finite initial outputs do not change the eventual record ceiling.

## Scope

The 41-bit witness has T as its evolving state, with seed $C_n$ interpreted at that type. Applying the seed to a numerical routine gives its n-fold iterate. A fixed update $H$ sends the current transformer h to the transformer taking f to the routine $y\mapsto(h^{[y]} f)(y)$. That loop changes only a routine. Iterating H n times changes a transformer. Thus the theorem applies, while the sharper analysis of note 167 still distinguishes the off-by-one comparison with $F_{\omega^\omega}$.

This is a mathematical majorization theorem for a recipe language. Automated use requires checking the sorts of all evolving states. A loop replacing maps of type $T\to T$ is outside it. Run `python3 -m unittest test_landmarks.OrdinalBounds` for the separate sharper comparison of the example.
