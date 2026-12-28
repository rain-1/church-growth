# An 83-bit lower bound for BBλ

[Both submissions](SUBMISSIONS.md) · [Pinned proof](https://github.com/rain-1/church-growth/blob/971496f2642b8072999293610067772ee1a36d14/Church/Feedback.lean#L368-L382) · [Printed result](reports/audit379/core.txt#L120-L142) · [Proof walkthrough](reports/379-feedback.md)

The following 83-bit program produces a larger full normal form than the [82-bit entry](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). If the 82-bit answer occupies N bits, this one occupies **more than $2^{2^N}$ bits**. This compares the two literal programs without relying on an ordinal label or on the tightness of a published lower bound.

~~~text
(λm.m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
(\11(\\\\144321)1111)(\\2(21))
01000101010101011010000000000101010101101111011110111011010101010100000011100111010
~~~

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$. Each closed normal numeral $C_p$ costs $5p+6$ unshared BLC bits. The seed costs 16 bits, the two-copy operator 39, and the remaining syntax 28. No input is provided externally.

## Standalone bound

For a function f and an operator B on functions, write $f^{[r]}$ for r-fold iteration. Set $s(x)=x+1$ and define

$$
\begin{aligned}
 (D f)(x)&=f^{[x]}(x),\\
 (E_0(B)f)(x)&=(B^{[x]}f)(x),\\
 (E_{j+1}(B)f)(x)&=((E_j^{[x]}B)f)(x),\\
 U(x)&=(E_x(D)s)(x),\qquad L=U^{[16383]}(6).
\end{aligned}
$$

Then the answer is $C_p$ with $p\ge2^{2^L}$. In particular

$$
 \boxed{\mathrm{BB}_\lambda(83)\ge 5\cdot2^{2^L}+6}.
$$

[Flat.Sources.bb83](Church/Placement.lean#L141-L146) packages the bound as a witness at exactly 83 bits. The [finite recurrence](Church/Flat.lean#L14-L29) fixes the integer. The identification with $F_{\omega^{\omega^\omega}}$ in the convention of [375](reports/375-flat.md) is explanatory and outside the formal claim.

## Why the comparison works

A Church numeral can request a number of repeated applications. It can also supply a value to the next function. The [two-copy lower bound](reports/375-flat.md) exploits both roles to fund repeated diagonal calls. Its initial clock gives height four. Even a projection to height three is enough.

For the 82-bit program take $K=\lambda g a b y.y\,g\,a\,b\,y$ and $P=\lambda n.n\,K\,n\,n\,n\,n$. The program reduces to $P(P(C_2))$. The [upper theorem](Church/Feedback.lean#L271-L291) gives $P(C_n)\to_\beta^* C_m$ with $2\le m<U(x)$ whenever $x\ge4$ and $2\le n<x$. Each strict inequality leaves a spare unit to split the next clock into two batches, even at odd counts. Starting with $2<6$, two diagonal calls bound the index and a third covers the complete length in bits. Thus $N<L$.

[Church.Feedback.review83vs82](Church/Feedback.lean#L368-L382) joins both source literals, sizes, existence of normal forms, the standalone bound and the strict gap. [Confluence](OrdinalBridge/Bridge/Submissions.lean#L10-L16) extends the comparison to all completed reduction paths. The same proof covers [up to 16,382 calls](Church/Feedback.lean#L340-L346) of P on seeds two through five.

Use the [core replay instructions](SUBMISSIONS.md#replay) to check the comparison without Mathlib. We welcome checks of the transcribed reference program, the BLC convention and any earlier sources for this construction. This is a proposed lower bound. Priority and optimality are open.
