# 299. Three orders of the same four letters

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, and N for a numeral of index at least n and of the same parity, for $n\ge2$. A literal numeral scores its index. All other outcomes leave the running maximum unchanged.

Start with $X_0=M$, take n updates and return $X_n M$. The following three programs all diverge under full normalization on every sufficiently large input.

| BLC | $X_{i+1} b$ with $X=X_i$ | Divergence from |
|---|---|---:|
| `0001010110000001011100110101101010` | $X(b b)X$ | 3 |
| `0001010110000001010110110101101010` | $b X b X$ | 5 |
| `0001010110000001010111010101101010` | $X b b X$ | 4 |

For positive n every binder in these terms is used. Thus we can show an infinite reduction **inside** a subterm by [the non-erasing lemma](224-relay.md). This need not show divergence at weak head. Brackets denote composition powers. In the following reductions $N N$ is another N by exponentiation.

## The outside orders

**Left.** $X_1 b=(b b)^{[n]} M$ sends numerals to numerals. Consequently $X_2 N=X_1(N N) X_1$ is a positive power of $X_1$. Then $X_3 N=X_2(N N) X_2$ contains $X_1 X_2$, hence $X_2 X_2$. But
$$X_2 X_2=X_1(X_2 X_2)X_1.$$
This repeats forever. Each further $X_{i+1}N$ contains $X_i(N N)$.

**Right.** $X_1 b=b^{[n]} b M$ again preserves numerals. So $X_2 N=X_1 N N X_1$ is a positive power of $X_1$. Then $X_3 N=X_2 N N X_2$ is a positive power of $X_2$. Hence $X_4 N=X_3 N N X_3$ contains $X_2(X_2 N)$ since that power is at least n. Writing $P=X_1^{[p]}$ for $X_2 N$, we find $X_2 P=X_1 P P X_1$. And $X_1 P=P^{[n]}P M$ contains $P P=X_1^{[p]}P$, which contains $X_1 P$ again. Each further $X_{i+1} N$ contains $X_i N$.

## The middle order alternates twice

Here $X_{i+1} b=b X_i b X_i$. All $X_i$ at positive height normalize by induction, because each body starts with a bound variable and has only earlier states and variables as arguments. The same holds for any finite positive composition power, with just one leading binder. Such a power cannot be a numeral.

Write $P_r=X_1^{[r]}$ and $Q_r=X_2^{[r]}$. The step $X_1$ preserves N and $X_1 X_1=(X_1 M) X_1 M$ gives N too. Thus
$$
 X_2 C_v=X_1^{[v]} C_v X_1=P_p,\qquad
 X_2 P_p=(P_p X_1) P_p X_1=N P_p X_1=N'
$$
where $N'$ denotes another numeral in the class. The last expression expands to iterated $X_1$ on $X_1$. Counts p generated from N have the parity of n. The dangerous product is
$$X_1 X_2=(X_2 M) X_2 M=P_p X_2 M,$$
which contains $X_1 X_2$ itself. At odd $n\ge3$, $X_3 M=X_2^{[n]} M X_2=P_p X_2$ already contains it.

At even n all counts below are even unless a single operator is specified. We have $X_3 C_v=X_2^{[v]} C_v X_2=Q_r$. Since $X_2 X_1=X_1 X_1 X_1 X_1$ is numerical, $X_2 X_2=(X_2 X_1) X_2 X_1=X_2^{[e]} X_1=P_p$ for even e. Thus $Q_r X_2$ is numerical by alternation. This gives
$$X_3 Q_r=(Q_r X_2) Q_r X_2=N Q_r X_2=X_2^{[er]} X_2=N'.$$
So $X_3$ alternates between N and Q. In turn $X_4 M=X_3^{[n]} M X_3=X_3^{[s]}$. Finally $X_5 M$ contains $X_4(X_4 M)=X_4(X_3^{[s]})$, which contains $X_3 X_3$. This exposes $X_3 X_2=X_2 X_2 X_2 X_2=P_p X_2 X_2$ and the dangerous product. Every $X_{i+1}M$ contains $X_i M$ after expansion.

This gives the exact answer for the middle program. At zero $C_0 C_0=I$. At one $X_1 M=C_1$. Two and four end at the single-binder powers above. Three and every input from five diverge. Its sole hit is **one**.

## Three relatives without a final argument

Start at M again unless specified. Take n updates and return the state.

* `0001011000011000010101101101011010`, the internal form. Put $L(a)=\lambda b.b\,a\,b\,a$ and update $X\mapsto X L(X)$. Write $U=L(M)$, $P=U^{[n]}$ for the first state and $V=L(P)$. The second state $P V$ contains $U V=(V M)V M$. But $V M=P^{[n]} M P=N P$ since U preserves N. Thus $U V$ contains $P V$ again. For every $n\ge2$ full normalization fails, since later updates retain the earlier state.
* `0001011000011100000010111101011010`, the swap. Update $X\mapsto M T_X$ for $T_A b c=A c b$. For $n\ge2$ the [split lemma](290-shift.md) applies unchanged. Captures are M or closed applications in its grammar L, never bare swap atoms. Each positive state is $M T_A$ in L. On fresh f and x, $(X_n f)x$ could normalize to a word $f^{[k]}x$ only if $X_n f$ were a pure chain of M on f. Its left child is an application. This rules out any numerical answer on the tail.
* `0001011000000101110011010110000010`, the left order with seed $Z=C_0$. The states alternate between Z and $\lambda b.Z$. Indeed the second update gives $\lambda b.Z(\lambda c.Z)=\lambda b.I=Z$. The record is zero.

## A third fixed permutation

`0001011000011000000101110101111010` uses $X\mapsto X T$ with $T a b=a b M$. From $C_p$ the next two states obey $U a b=a\,b\,[M]_p$ and $W b=b\,M\,M\,[M]_{p-1}$, writing $[M]_j$ for j successive arguments. Then $W T=M\,M\,M\,[M]_{p-1}$ by [the appending calculation](138-three.md). For $n\ge2$ all these states normalize. The intermediate rigid heads miss. Each reset is computed by primitive recursion on p using exponentiation. Iterating this fixed primitive recursive function with the input n as a parameter gives a primitive recursive bound on all numerical answers. This differs sharply from the [other two orders](297-fixed.md) with b in head position.

## Replay

[fixed34.py](../fixed34.py) recognizes the terms. The three orders and the internal form also allow an independent update count given by an application tree on m. Such counts are at least n on the tail, so the divergence proofs still apply. The small-input claims above use the original clock. Run `python3 -m unittest test_partial34`. The proofs of the infinite chains and the arithmetic bounds are handwritten.
