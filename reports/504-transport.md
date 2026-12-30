# 504. Two clocks inside a 38-bit iterator

Rank 33136919 looked blank. In the [short observations](../results/unrouted/observations38.csv.gz), it had **no recorded numeral** through 32. The missing entries at 6, 11, 16, 21, 26 and 31 were the important ones. Each scores $n^n$. The first actual hit is already $46\,656$.

The [new prover](../transport504.py) finds exact tail scores for 13 of the [955 remaining programs](../results/unrouted/remaining38.csv) in [note 500](500-eight.md). Three neighboring programs illustrate the range. One hides its numerical hits behind expensive reductions. In another, *each outer step consumes two inner steps*. In the third, the inner clock runs modulo three and the outer modulo four.

Supply $M=C_n=\lambda f x.f^{[n]}x$ for free. Use full normal-order β normalization without η. Only a literal $C_k$ scores k. A miss means there is no such normal form. It can include divergence. The record through N is the largest score through that input, initially $-1$. Write $X[A]^j$ for j successive arguments A and $A^{[j]}X$ for iterating the operator A on X.

## The hidden power

~~~text
33136919  00010101100001100000000000000110101010
          λm.m (λa.a (λb c d e f g.g g)) m m
33137012  00010101100001100000011100001101101010
          λm.m (λa.a (λb c.b (λd.d c))) m m
33137064  00010101100001100000010111010001101010
          λm.m (λa.a (λb c.b c (λd.c))) m m
~~~

In each row, let B denote the argument appended by $\lambda a.a\,B$. The output is $M[B]^n M$. In the first row $B=K^{[5]}D$, with $K x y=x$ and $D x=x x$. More generally take $B=K^{[d]}D$ for $d\ge1$. At $n\ge2$,

$$
M\,B\,B = B^{[n]}B = K^{[d-1]}D.
$$

Every further B consumes one K until D reappears. Then $D B=B B$ returns to the preceding display. Immediately before M, the head is D precisely when $n\equiv1\bmod d$. Then $D M=M M=C_{n^n}$. Any remaining wrappers give $K^{[j]}D$ after the final M, always a miss. This proves total normalization for this family on the tail. For the first row the smaller inputs give $C_0 C_0=I$ and $C_1 B C_1=K^{[4]}D$ up to β. Both miss.

## The countdown

In the second row, put $T x y=y x$ and $B b c=b(T c)$. The inner iteration does not reach a fixed point. Instead

$$
B^{[n]}X\,s = X\,(T^{[n]}s)
$$

by induction on n. The first three B arguments give $M\,B\,B\,B=E_n$ where $E_j=B(T^{[j]}B)$. Now the clock runs **backwards**. For arbitrary z,

$$
B(T(T z)) B = T(T z)(T B) = T B(T z) = T z B = B z.
$$

Thus $E_{j+2}B=E_j$. At the bottom $E_0 B=E_1$ and $E_1 B=E_0$. For $n\ge6$ the $n-3$ remaining B arguments suffice to reach this two-cycle. They leave $E_0$ when $n\bmod4\in\{2,3\}$ and $E_1$ otherwise.

Now $E_0 M=B(T M)=\lambda c.M c=_\beta M$ since M itself is an abstraction. On the other branch $E_1 M=B M=\lambda c.M(T c)$. Its normal form is $\lambda c x.x[c]^n$, a miss. This determines the domain from six onward.

### A whole family with two adjacent hits

Replace $T c$ in B by $T^{[t]}c$ for any fixed $t\ge1$. Writing out the wrappers directly costs $31+7t$ bits, since every replacement $v\mapsto\lambda h.h\,v$ costs six bits plus one for shifting the sole occurrence of c. Put $E_j=B(T^{[j]}B)$ with this modified B. The β identity $(T X)(T Y)=X Y$ gives

$$
E_j B =
\begin{cases}
E_{j-t-1} & j>t,\\
E_{t-j} & 0\le j\le t .
\end{cases}
$$

The first three arguments now reach $E_{tn}$. For $n\ge3(t+1)$ there are enough remaining steps to reach $r=(-n)\bmod(t+1)$ by repeated subtraction. The remaining $\lceil n/(t+1)\rceil-3$ steps alternate between r and $t-r$. At each possible final index $0\le j\le t$, the same cancellation gives

$$
E_j M = B(T^{[t-j]} M) = \lambda c.M(T^{[j]}c).
$$

This scores n precisely at j zero. Otherwise the normal form is $\lambda c x.x[T^{[j-1]} c]^n$, a miss. The two winning classes are therefore **$t+1$ and $t+2$ modulo $2(t+1)$**. They have least eventual period $2(t+1)$. The proof above holds for all t independently of the search budgets.

## Transporting an observation

In the last row $B b c=b\,c\,(K c)$. Observe the inner iterate by applying it to B. Put $a=K B$, $b=K a$, $c=K b$. This time

$$
(B X) B = (X B)\,a,\qquad
M\,B\,B\,B = B\,B[a]^n .
$$

Starting at $B B$, the first three a arguments give $B c$, a and B in succession. From B, another three give $B a$, $B b$ and B. Hence for $n\ge3$ the observed head is B, $B a$ or $B b$ according to $n\bmod3$.

There are $n-3$ further B arguments. They fix $B a$ and send $B b$ to B. From B the cycle is

$$
 B \to B B \to B c \to a \to B.
$$

Only $B B$ scores after the final M. Indeed $B B M=B M (K M)=M(K M)(K(K M))=M$. The other cases give $B M=\lambda u.u^{[n]}(K u)$, a, B or K, all misses. Thus for $n\ge4$ the two clocks score n exactly on **0 and 5 modulo 12**. These residues have no nonzero translational symmetry modulo twelve, so the least eventual period is twelve.

## The automated argument

All three examples use the same search over symbolic terms. Keep M opaque in ordinary β reductions, except for $M I=I$, $M(K X)=K X$ for positive n and $\lambda x.M x=M$ by β. The implementation uses the uniform threshold $n\ge32$.

On seeing $M F X$ with further arguments, first try a cycle of $Y\mapsto F Y$. Equality of representatives suffices by congruence, even when obtained by recursively simplifying another iterator. If this fails, observe the iterate through a prefix of the remaining arguments, denoted $A(Y)=Y\,u_1\cdots u_j$. On a **fresh symbol z**, try to establish

$$
A(F^{[k+p]}z)=_\beta C(A(F^{[k]}z)).
$$

The checker finds C by replacing copies of the smaller expression in the larger by a hole, outside binders. It demands that no z remain. A result completely independent of z can be returned directly once enough steps are available. Otherwise, write $n=k+r+p q$ with $0\le r<p$. Substituting for z repeatedly gives

$$
A(F^{[n]}X)=_\beta C^{[q]}(A(F^{[k+r]}X)).
$$

Now look for a cycle of C. If it starts at j and has length e, require $k+p j\le32$ and split n modulo $pe$. This suffices to determine q modulo e on each branch. The last example finds $C(Y)=Y a$ even though the unobserved iterates grow.

The countdown rule recognizes an F appending a fixed block. It seeks an offset o where the state is $J(T^{[n]}s)$ by exposing $M G X$ just before that step and checking $G z t=z(T t)$ with T independent of z. Here s is the first argument of the block, and J applies X to its input and appends the remaining block. Search for $d\ge2$ and $k\ge0$ satisfying

$$
F(J(T^{[k+d]}z))=_\beta J(T^{[k]}z).
$$

After $q=\lfloor(n-k)/d\rfloor$ steps the state is $J(T^{[n-dq]}s)$. The remaining $n-o-q$ steps can be solved by an ordinary cycle of F starting here. This count is nondecreasing. The checker requires that even at 32 there are enough steps to reach the cycle, then splits modulo d times its period.

Finally a tree of M applications scores by $C_u C_v=C_{v^u}$ for positive indices. A concrete normal form can be checked directly. Three leading binders, a rigid variable head after one binder, or the second variable heading a nonempty application after two binders all rule out a literal numeral. Resource limits give no proof. Every accepted split covers all its residue classes.

## Replay

Run `python3 transport504.py`. The script checks the open countdown identities for t from one through six and recovers these tail laws. Entries omitted within a row miss.

| Rank | Scores for $n\ge32$ |
|---:|---|
| 28516405 | 1 on 3 mod 4 |
| 29353915 | 0 on 0 mod 4 |
| 29353918 | none |
| 29476641 | n |
| 30043701 | none |
| 30043964 | 0 on 9 mod 10 |
| 30275633 | n on even inputs, 0 on odd |
| 32891382 | n |
| 33136919 | $n^n$ on 1 mod 5 |
| 33137012 | n on 2 and 3 mod 4 |
| 33137064 | n on 0 and 5 mod 12 |
| 34794214 | none |
| 34800089 | n on even inputs |

A separate bounded evaluator agreed on 35 concrete samples across one cycle per row and timed out on 19. It also checked $6^6$ directly. Timeouts contribute nothing to the proofs. These are exploratory proofs with a Python checker. Any fixed finite initial segment affects the running maximum only by a fixed constant, so each of these records is computable. No conclusion follows about the other programs or about the minimum size of a universal fold.
