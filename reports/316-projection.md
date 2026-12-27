# 316. Keep two layers of the calculation

How much of a numerical computation can we reuse at a higher type? The [hydra calculation](315-hydras.md) usually ends by counting applications of a numeral. Marking two layers lets us use exactly that count to iterate a completely different operator.

Let $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, and

$$
X_{i+1} A B Y=(Y\,\underbrace{X_i\cdots X_i}_{c})\,A\,B\,Y,\qquad c\ge3.
$$

Use full β-normalization without η and write $p_t(n)$ for the literal output index of $X_t M M M$. Use the [third diagonal and two 58-bit programs of note 174](174-third.md), with $U(n)=F_{\omega^{\omega^\omega}}(n)$ and

~~~text
K g a b y = y g a b y
P- m = m K m m (m m) m
P+ m = (m m) K m m m m
~~~

For $n\ge6$ the [68-bit E and 72-bit S](315-hydras.md), both at $c=3$, satisfy

$$
U(n-1)<p_-(n)<p_n(n),\qquad
U(n)<p_+(n)<p_{n^n}(n).
$$

We also show $U(n)<p_t(n)$ whenever $t\ge n^2$. These are **lower bounds**. In particular the first estimate does not locate E relative to $U(n)$, the 77-bit stack or the $\varepsilon_0$ diagonal. It already beats every fixed row below $\omega^{\omega^\omega}$ by the [coefficient comparison](183-copy.md), and so beats the 47-bit program. All lower bounds transfer to running maxima, since the increasing unbounded references absorb finite prefixes. Only positive inputs are needed in this note.

## Ordering the trees

Work first with a fixed base $n\ge2$ for all zero labels. For any application tree V on the $X_i$ let $\nu(V)$ be the number of outer zero applications set aside in reducing $V M M M$. Let $\mu(V)$ be the index of the resulting numeral. Thus

$$
\mu(V)=n^{n^{\nu(V)}},\quad
\nu(M)=n^n,\quad
\nu(V M)=n^{\nu(V)},\quad
\nu(M V)\ge\nu(V)+1.
$$

For the third identity, applying the entire numeral to M sends its index z to $n^z$. **Correction.** The fourth relation was originally printed as equality. The added M is inside the three observing arguments. At $n=2,V=M$ the left side is 16 and the right side is 5. The [extra zero lemma in note 342](342-projection.md#correction-to-the-count-in-note-316) proves the inequality, which suffices for the successor comparison below.

A tree embeds a smaller tree if labels may be decreased and child subtrees deleted to obtain the smaller one. All retained edges and their left-to-right order are kept. This relation is preserved by forming applications. On saturated trees the larger tree has at least as many outer zero applications.

To prove this last assertion induct over reductions of the larger tree, using termination from note 315. If its rightmost leaf is outside the chosen embedding, one move leaves the smaller tree embedded. A zero move can repeat a parent, in which case retain one copy. If the leaf is matched it corresponds to the smaller tree's rightmost leaf. When both are positive the new chains have ordered labels and the copies of the trimmed ancestors preserve the embedding. For two zeros use the same move on both sides, with the same outer increment. If only the larger head is positive, expanding it still embeds the unchanged zero leaf by ignoring the new children. This covers all cases including a smaller tree consisting of a single root. For different numerical seeds, require the seed index at each matched node on the larger side to be at least that on the smaller side, including positive nodes that may later expose their seed. This condition survives copying and lowering of heads. At a zero move retain just the required number of repeated parents. For different bases compare **output indices** by restoring the ordered sequence of saved powers at the end. Any surplus powers only increase the result.

For terms write $V\succeq W$ when $\nu$ of V is at least that of W in **every application context** on our operators, including the empty context. Tree embedding suffices by the preceding argument after adding three M arguments. β-equivalence also suffices because the numerical index uniquely determines the count. We can therefore interleave raw reductions with pruning and label decreases. In particular $V\succeq M$ for every tree V, and $\nu(V A)\ge\nu(V M)\ge\nu(V)$.

## A projection with an arbitrary operator

For any trees V and Y,

$$
V\,M\,Y\,Y \succeq Y^{[\nu(V)]}Y.
$$

Here is a direct simulation. In the tree for $V M M M$ mark the root and its one child. Replace their two zero labels by Y while replaying the old reduction. More precisely Y may be a whole tree. Keep its original children to the left of the newly appended children at each marked site.

* A zero at depth at least two acts as before. When its parent is marked, repeat the mark with that parent.
* A positive head has depth at least three. In the new copy of its trimmed ancestor, erase the marks by pruning each inserted Y back to a zero atom. The untouched original marks stay in place.
* When an outer zero would be set aside, its live counterpart is Y with no remaining appended children. Leave this application outside and continue in its operand.

At each stage the remaining root is marked, and all its appended children are marked too. This proves the simulation by induction on the original trace. There are exactly $\nu(V)$ outside applications of Y when the root Y is reached. The proof uses a fixed three-layer saturation even when V and Y describe quite different computations.

## From the projection to growth

Use the numerical maps and operations on maps from note 174. Numerical maps on $[n,\infty)$ are increasing and at least successor s. Operations on them preserve comparisons on every tail and increase their input weakly. Put

$$
A f=f^{[n]},\quad (W_0(T)f)(x)=(T^{[n^x]}f)(x),\quad
(W_{k+1}(T)f)(x)=((W_k^{[x]}T)f)(x).
$$

All the W operations are inflationary and preserve tail comparisons, as shown there. A tree B realizes f when $\nu(B V)\ge f(\nu(V))$ for every V. A tree D realizes T when for every B realizing f, the tree $D B$ realizes $T f$. Likewise for operations on T. These tests are preserved by $\succeq$, by definition of the contextual order. M realizes both s and A. In the latter test use $M B V=B^{[n]}V$.

**Claim.** $X_{k+1}$ realizes $W_k$ for all $k\ge0$.

At the first stage $V M M M$ is a numeral of index $\mu(V)>n^{\nu(V)}$. Every further application to M increases that index. Thus $X_1 D B V$ supplies at least $n^{\nu(V)}$ iterations of D on B, followed by V. This proves the base case. More generally, for every $i\ge1$ we can lower all copies of $X_{i-1}$ in the defining equation to M. Consequently

$$
X_i D B V\succeq (D^{[m]}B)V
$$

for the index $m\ge\mu(V)$ of V followed by c copies of M.

For the step take $Y=X_{k+1}$ and $S_j=Y^{[j]}Y$. We first show $S_j$ realizes $W_k^{[2^j]}$ as an operation on T. At zero this is the induction hypothesis. For the next step,

$$
S_{j+1} D B V=(Y S_j D B)V
\succeq (S_j^{[m]}D) B V,\qquad m\ge\mu(B)\ge2.
$$

On an operator D realizing T, each of these m applications gives the full $2^j$ transformations by the previous assertion. Keeping two groups suffices. This argument tests the intermediate result on arbitrary B and V, so it remains valid at the next iteration.

Now in $X_{k+2} D B V$ let R be V applied to the first $c-3$ copies of Y. We have $\nu(R)\ge\nu(V)$. Lower the next copy of Y to M and use the projection on $R M Y Y$. The resulting head dominates $S_{\nu(R)}$, which supplies at least $2^{\nu(R)}$ applications of $W_k$. Retain $\nu(V)$ of them to obtain exactly the $W_{k+1}$ test. This proves the claim.

## Returning from the measurement to the actual answer

Let $t\ge n\ge6$ and put $T=W_{t-2}^{[n]}A$. By note 174 the one-copy comparison with clock t and seed $C_{n^n}$ has index

$$
r_t(n)=(T g)(n),\qquad g(x)=x^{n^n}.
$$

Use the claim on $X_t M M M$ and write $v=\nu(M)=n^n$. Since $v\ge n+1$,

$$
\nu(X_t M M M)\ge ((W_{t-2}^{[v]} A)s)(v)
\ge ((W_{t-2}T)s)(n)\ge(T^{[3]}s)(n).
$$

The last step uses $W_{t-2}\ge W_0$. On $x\ge n$, $T\ge W_0(A)$, which sends f to $x\mapsto f^{[n^{n^x}]}(x)$. In particular $T s\ge g$ since $x^{n^n}\le n^{n^x}$, using $x\le n^{x-n+1}$ and $x-n+1\le n^{x-n}$. Put $h=T(Ts)$. Then $h(n)\ge r_t(n)$ and $h(x)\ge(Ts)(x)>n^x$. Also T allows at least two iterations of its operand, so

$$
(T^{[3]}s)(n)=(T h)(n)\ge h(h(n))>n^{r_t(n)}.
$$

The left side of the earlier estimate measures a **finished numeral**. For a tree of numerical index p, applying it to three M's gives index $n^{n^{n^p}}$. Therefore $\nu(X_t M M M)=n^{p_t(n)}$. Removing the common exponential gives $p_t(n)>r_t(n)$.

At $t=n$ this beats the 58-bit minus program. At $t=n^n$ the seed g is at least the seed $x^n$ of the plus program. At $t\ge n^2$ even the latter seed beats U, by the lower estimate of note 174 since $t-2>n$. This proves all comparisons.

## Reproduction and limits

~~~sh
python3 hydra_programs.py
python3 -m unittest test_hydra_programs
~~~

[The recognizer](../hydra_programs.py) applies these lower bounds to a larger set of source programs in [note 317](317-census.md). The tests exercise the finite projection and the boundary reductions. They cannot check the unbounded growth claim by printing the outputs. The proof leaves the advertised Buchholz-scale comparison in [the source](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam) open here.
