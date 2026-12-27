# 312. The second copy doubles the leading coefficient

> **Sharper two-copy result.** [Note 314](314-cut.md) narrows the interval to $G_j(2n-1)<p_{j+1}(n)<G_j(2n)$ for $j\ge3$, $n\ge16$ and $G_j=F_{\omega^j\cdot2}$.

Consider two strict Church programs. They differ by one variable occurrence and its application node.

~~~text
R = λm.m (λg a y.y g   a y) m m m    41 bits
P = λm.m (λg a y.y g g a y) m m m    47 bits
~~~

Use full β-normalization without η and score the index of the literal $C_k=\lambda f x.f^{[k]}x$. As in [note 311](311-words.md), take $M=C_n$, $X_0=M$, $X_{i+1} a y=y X_i X_i a y$ and $p_i(n)=\operatorname{index}(X_i M M)$. Thus P gives $p_n(n)$. Let

$$
L_j=F_{\omega^j},\quad G_j=F_{\omega^j\cdot2},\quad J=F_{\omega^\omega}
$$

in the [x-iteration convention](167-landmarks.md). We have the uniform bound

$$
\boxed{G_j(n)<p_{j+1}(n)<G_j(2n+1)}\qquad (n\ge16,\ j\ge2).
$$

The upper half is the [word descent](311-words.md). Here we prove the lower half. At $j=n-1$ the ordinary program R is between one and two calls of $L_j$ at n. P is between one and two calls of $G_j$ at n. The new coefficient is **ordinal right multiplication by two**, $\omega^j+\omega^j$. It does not say that the answer is twice as big.

## Measuring a word by its action on two zeros

A word represents a right-associated expression over the $X_i$. Use the exact word application $\star$ of [note 311](311-words.md), dropping the star in products and associating products to the left. For letters alone write $X_i$, so M is the one-letter word 0. Word concatenation will be explicit.

Define $\nu(U)$ by the length of the all-zero word $U M M$. Its length is $\nu(U)+1$. The numerical index of that word is $\mu(U)=n^{n^{\nu(U)}}$. In particular

$$
\nu(M)=n,\qquad \nu(U M)=n^{\nu(U)}.
$$

The latter follows by applying the all-zero word to M once more. This measurement is taken from the chosen word description. We never need to choose a canonical representative of an arbitrary β-equivalence class. [Note 313](313-copies.md) changes this measurement to prove a different growth law for three or more copies.

Order words by subsequence embedding with weak increase of matched letters and a compulsory match of the two endpoints. Write $U\succeq V$ when U is the larger word. Two properties of the action count A will be useful.

1. Increasing either argument in the word order cannot decrease A. Hence word application is monotone, since the result prepends the computed number of copies of the first word's endpoint to the second word.
2. Prepending any nonempty prefix to the first argument increases A strictly.

For the first property induct on the rank of the **larger** call in note 311. Fix embeddings, and use the single-letter case when the smaller first argument has length one.

* If the larger first word starts with a block of k removable zeros, the matched part of this block consists of some $l\le k$ initial zeros of the smaller word, possibly none. Remove just these l from the smaller word. The zero rule works for any initial block leaving a nonempty word, since successive blocks simply multiply iteration counts. Pair the first $n^l$ of the $n^k$ repetitions. The larger residual call is strictly lower in rank, and the accumulated prefix lengths stay ordered, so all operands remain embedded. Extra repetitions only increase the sum.
* If the leading positive letter i of the larger word is skipped, or matches a smaller letter, use the **last** recursive equation on the larger side. Replacing i by at least one copy of $i-1$ preserves the chosen embedding and strictly decreases rank.
* If the leading letters match at the same positive i, pair the four calls in order. The first pair has embedded operands. The resulting ordered counts and ordered endpoints give the embeddings for the second pair, then the third and finally the last. Each larger call has strictly decreased rank.

For property 2, replace every extra letter by zero on the smaller side. The zero rule now supplies at least two calls, the first giving exactly the old count. All counts are positive.

Consequently $\nu$ is monotone, strictly increases on prepending letters, and $\nu(U V)>\nu(V)$ for all words. For strict increase, the first call on M strictly increases and the second sees a strictly longer prefix of the same endpoint. Every word dominates M, so every measure here is at least n.

## Two ways of using the same clock

Put $v=\nu(U)$. For any words B and U and any $i\ge1$,

$$
X_i B U=(U X_{i-1} X_{i-1}) B U
\succeq (U M M) B U=B^{[\mu(U)]} U.
\tag{1}
$$

All these are assertions about the word algorithm. The first equality is precisely the four-call rule. The last equality follows by applying the all-zero word of length $v+1$ to B and then to U. It first prepends $n^v$ zeros to B, which then runs $n^{n^v}$ copies of B on U.

We also need a bound at a **higher type**. For $h\ge1$, $U X_h X_h$ is an all-h word of length $q+1$ with $q\ge v$ by monotonicity on the two arguments. Put $T_0=X_h,\ T_{k+1}=X_h T_k$. Then $U X_h X_h=T_q$. By (1), $T_{k+1}B\succeq T_k(T_k B)$, so $T_q B\succeq X_h^{[2^q]}B$ by induction and monotonicity of application. Each additional application prepends letters. In particular

$$
X_{h+1} B U\succeq (X_h^{[2^v]}B)U .
\tag{2}
$$

The same scalar v works at every h. This lets us keep the two copies of $X_h$ through the calculation instead of replacing both with M immediately.

## Transferring a numerical lower bound

Say B realizes a lower bound b when $\nu(B U)\ge b(\nu(U))$ for every word U. Use increasing functions at least successor s on the tail from n. Every word realizes s. Define

$$
D_0 b(x)=b^{[x]}(x),\qquad D_{d+1}b(x)=(D_d^{[x]}b)(x).
$$

If B realizes b, then $X_i B$ realizes $D_{i-1}b$ for every $i\ge1$. At one use (1) and $\mu(U)\ge v$. At the successor use (2), keeping v of the $2^v$ transformations and invoking the preceding result on the changing operand. This is a transfer on **all words**, including the ones that represent operators of no fixed simple type.

## The first copy buys a whole block

Fix $j\ge2$. We first show that $X_{j-1} X_j$ realizes $L_j$. By (1) it is enough to estimate $W=X_j^{[m]}U$ at $m=\mu(U)$. Let $b_t=D_{j-1}^{[t]}s$. The transfer gives

$$
n^{\nu(W)}=\nu(W M)\ge b_m(n).
$$

Each D transformation on a function b dominates $b\circ b$ on the tail, directly at zero and by inflation at higher levels. Therefore $b_v(n)>v$ and

$$
b_{v+1}(n)\ge b_v(b_v(n))>b_v(v)=L_j(v).
$$

One further step gives $b_{v+2}(n)>n^{L_j(v)}$, since $b_{v+1}\ge F_3$ and $F_3(t)>t^t$ on this tail. There are enough steps since $m\ge v+2$. Removing the common exponential gives $\nu(W)>L_j(v)$ as required.

## The remaining copies buy a second block

This is where $j\ge2$ matters. In (2) put $h=j-1$ and $B=X_j$. Among the $2^v$ transformations keep **one plus v**. The first gives the word $X_{j-1} X_j$ just studied. The remaining v transform its lower bound by $D_{j-2}$ successively. Hence

$$
\nu(X_j X_j U) >
(D_{j-2}^{[v]}L_j)(v)=(D_{j-1}L_j)(v).
$$

Strict bounds transfer by exactly the same induction, since every iteration count is positive and the reference functions are increasing. Thus $X_j X_j$ has already obtained one application of $D_{j-1}$ **after** reaching $L_j$.

The original program supplies n copies of $X_j$ acting on $X_j$. After the first, the remaining $n-1$ each transfer one more $D_{j-1}$. With $T_n=X_j^{[n]}X_j$ this gives

$$
\nu(T_n M)>(D_{j-1}^{[n]} L_j)(n)=F_{\omega^j+\omega^j}(n).
$$

The last equality is the aligned fundamental sequence $\omega^j+\omega^{j-1}n$ from [note 175](175-towers.md). Finally $X_{j+1} M M=T_n M M$ has index $n^{\nu(T_n M)}$, proving the strict lower bound. The proof deliberately makes no matching-coefficient assertion at $j=1$.

## What this orders

For $n\ge16$ the [41-bit program](167-landmarks.md), P, the matching diagonal and the [45-bit quadratic program](173-quadratic.md) satisfy

$$
J(n-1)<r(n)<p_n(n)<J(n)<r_{\mathrm{quadratic}}(n).
$$

Indeed $L_j^{[2]}(n)<G_j(n)$ by the successor at $\omega^j+1$ and the polynomial coefficient test. The next level $L_{j+1}$ beats the whole upper interval by note 311. The increasing comparison bounds absorb finite prefixes, so these strict separations also order the eventual running maxima. Returning $C_k$ costs $5k+6$ bits without sharing, preserving the same order.

More generally, compare programs with arbitrary [product clocks](173-quadratic.md) from both families, allowing the ordinary family any tree seed. The clocks give the number k of applications of the chosen H.

* Larger k eventually wins whenever the clocks are eventually strictly ordered. At the same height the double-g version beats every single-g version. The latter's two-call upper bound is uniform once n exceeds the fixed seed size.
* At tied height two double-g programs agree pointwise on the positive tail. The ordinary programs use the existing seed comparison. Clock arithmetic is exact in [hereditary base n](33-towers.md).
* All these fixed clock expressions are eventually smaller than $J(n)$, by the elementary bound in note 173. Hence all results lie below $J(J(n))$ eventually. Even the [77-bit linear stack](183-copy.md) eventually wins against every such program, since its height $n-2$ lower bound eventually dominates $F_{\omega^\omega+1}(n)$.

For the two examples that prompted this comparison, the [earlier upper bound](309-projection.md) at height $2n+1$ was already sufficient to lose to the **81-bit** quadratic stack, whose lower bound has height $n^2-2$. The new result explains why that quadratic advantage can be removed entirely.

~~~sh
python3 omega47.py --compare 00010101011000000001010101101110111011010101010 000101010110011000000001010110111011010101010
python3 landmarks.py 00010101011000000001010101101110111011010101010 --against diag
python3 -m unittest test_word47 test_omega47 test_landmarks test_product_clock
~~~

[The comparator](../omega47.py) uses these theorems as sufficient rules for strict sources. A nonmatch is unknown. The tests check small embeddings, β instances of the clock, the ordinal cut and the resulting program order. They do not prove the universal inequalities. This is a handwritten argument, and we have not determined the smallest possible upper shift inside the doubled row.
