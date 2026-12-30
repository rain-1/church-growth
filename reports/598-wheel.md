# 598. When one extra turn changes a numeral into divergence

These two programs from the [comparison queue](597-frontier.md) use the same operation. The 36-bit program gives a literal Church numeral at 7, 13, 19, … and diverges at 3, 9, 15, … . The 37-bit one normalizes everywhere. **Both running records eventually beat $F_4$ and stay below $F_\omega$.** Even the diverging program has a primitive recursive record.

~~~text
36.7203459   000100011010011000010110110000110110
P m = (λa.a a)       (m (λa.a m (λb.b a)))

37.13850570  0001000110011101000010110110000110110
Q m = (λa.a (m a))      (λa.a m (λb.b a))
~~~

At input $M=C_n=\lambda f x.f^{[n]}x$, write $R a b=b a$, $F a=a M(R a)$, $U=M F$ and $X=U M$. Brackets in a superscript mean iteration. Use full normal-order β reduction without η. Only a literal $C_j$ earns j. A miss in this table has a normal form. The other failure already diverges before weak head.

| n | P gives $U U$ | Q gives $F U$ |
|---|---|---|
| 0, 1 or positive even | Miss | Miss |
| $6k+1$ from 7 | Numeral | Numeral |
| $6k+3$ | Divergence | Miss |
| $6k+5$ | Miss | Numeral |

At zero both return I. At one both return F up to β. For positive n, U itself normalizes, since expanding $F^{[n]}z$ with z fresh keeps z at the head and all payloads normalize by induction. Both computations pass through the same expression

$$F U=X(R U),\qquad U U=F^{[n-1]}(F U).$$

## The odd cycle

Use the [homogeneous towers](260-restarts.md). A height-zero tower is a numeral of index at least n with the parity of n. A positive tower is $A_k(T)=\lambda b.b\,T\cdots T$ with k copies of a tower one level shorter. The counts k obey the same restrictions as the indices. Write $v[T]_k$ for v with those k extra operands. Positive height guarantees a miss, by the single binder.

For odd $n\ge3$, the heights in the orbit of F from M cycle through $0,1,2,0$. A numeral on the left preserves height, multiplying the length of a positive tower. A positive tower on a numeral loses one level. Two positive towers of heights at most two give a numeral. The [pairing proof](260-restarts.md#a-separate-three-state-loop) applies even to different towers. So the height of X is n modulo three.

* **Height zero.** If $X=C_k$, then $F U=A_k(U)$, a normalizing miss. But $F(F U)$ demands $M U U$ since $k\ge3$. This reduces to $U^{[n]}U$, which demands $U U$. Each F demands its operand as operator and U is a positive iteration of F. Now $U U$ itself demands $F(F U)$, closing a strict cycle. On the trip from $F(F U)$ first contract the outer F at the head, then simplify the copies of $F U$ to the appender. A hypothetical finite weak-head cost strictly decreases on the head step and cannot increase on the other contractions or on taking a demanded prefix, by [the spine lemma](115-spine.md). The cycle is impossible at finite cost.
* **Height one.** Write $X=A_a(C_x)$. Now
  $$F U=C_x U[C_x]_{a-1}=(F^{[nx]}C_x)[C_x]_{a-2}.$$
  The orbit from $C_x$ also uses just the three heights. There are enough numerical operands to descend to zero since $a=n^x$. The remaining $n-1$ updates for P are whole triples. Both score.
* **Height two.** Write $X=A_a(Y)$ and $Y=A_b(C_x)$. Then
  $$F U=(U C_x)[C_x]_{b-1}[Y]_{a-1}.$$
  The first expression $U C_x$ has height two. The numerical operands remove those levels and the remaining even count of Y operands preserves numericality in pairs. Q scores. The $n-1$ further updates for P leave height one.

## The even multiplication table

When $n\ge2$ is even, F always increases height by one on the orbit. A tower W on M gives a numeral by pairing, and F wraps W in an appender of that length. All the new lengths are at least $n^n\ge2n$. The first length is $n^n$ and each paired numerical result uses a numeral product with both indices at least n.

To handle towers applied to **different** towers of unbounded height, let $f(i,j)$ be the height of a product, operator first. Fix an even height limit d and require every positive length to be even and at least d, with d at least two. For $0\le i,j\le d$ use the first applicable row.

| Condition | $f(i,j)$ |
|---|---:|
| $i=0$ | j |
| $j=0$ or $i=1$ | 0 |
| $j=1$ or i and j of opposite parity | $i-1$ |
| Otherwise | 0 |

Induct on the pair of heights sorted largest first, in lexicographic order. A numeral repeats the list or exponentiates. For $i>0$ the product starts at j and repeats $z\mapsto f(z,i-1)$ once per entry. All recursive products have smaller sorted pairs, since after the first step z is at most $i-1$. New lengths stay large by list repetition.

For $i=1$ the first numerical operand gives height zero. For $i=2$ the update decreases a positive z by one and then alternates between zero and one. An even count at least d leaves the parity of j. For $i\ge3$ put $k=i-1$. The update sends zero to k and one to zero. A larger z of the parity of k goes to zero, and one of the opposite parity goes to $z-1$ and then zero. From zero the updates alternate between k and zero. These are precisely the last two rows.

Take $d=2n$. We have $X=A_a(Y)$, $Y=A_b(Z)$ with Z of height $n-2$. As before

$$F U=(U Z)[Z]_{b-1}[Y]_{a-1}.$$

The starting height is $2n-2$. The first Z brings it to zero, and subsequent pairs preserve zero. The first Y gives height $n-1$, and subsequent pairs preserve that height. This includes $n=2$. Thus Q misses and the extra $n-1$ updates of P raise the height to $2n-2$, another miss.

## How big are the hits?

On scoring residues the entire arithmetic above stays at heights at most two. A product at these fixed heights is primitive recursive on the indices and lengths. It uses exponentiation, repetition and a counted scan of smaller products in the sorted-pair induction. There are only finitely many height pairs. The orbit lengths and final counts in the displayed formulas are primitive recursive loops over those operations, including the $nx$ updates. With the residue test first, the records through N are primitive recursive, so eventually below $F_\omega$ in [our convention](167-landmarks.md).

For a lower bound take $n\equiv1\bmod 6$, $n\ge7$. One triple from a numeral $C_x$, $x\ge n$, first creates $Y=A_a(C_x)$ with $a=n^x$, then $Z=A_b(Y)$. Now $Z M=M[Y]_b$ has height one, of the form $A_c(C_x)$ with $c\ge a$ by pairing off all but the last Y. Hence

$$F Z=C_x Z[C_x]_{c-1}.$$

The first two numerical operands bring the height down to zero with index at least x. Indeed $C_x Z$ repeats Y, its product with $C_x$ ends in a list of copies of $C_x$, and applying that list to $C_x$ only increases the index. The remaining $c-3>x$ operands each send z to $x^z\ge z2^z=F_2(z)$. Thus **one triple strictly exceeds $F_3(x)$**.

Every numerical index and length in this orbit is one modulo three by multiplication and exponentiation. In the height-one case for X, $nx$ therefore leaves a single update after $\lfloor nx/3\rfloor$ triples. If their output is $C_y$, that update creates a list of copies of $C_y$. The next $C_x$ gives at least $y^x$ and all the remaining numerical operands increase the index. P also adds whole triples. At any large cutoff N choose the last such n, so $N-n\le5$. There are more than $N+1$ triples already in Q. The first reaches N, and N further triples beat $F_4(N)$. This establishes both record bounds without assuming monotonicity on all inputs.

Run **python3 -B wheel598.py**. It checks the source identities, the small exceptions, 2,401 products at three multiplicities and the final even scans through input 24. The all-input argument and growth bounds are handwritten. The height table applies to arbitrary towers with the stated length restrictions. The two exact domain predictions in [the checker](../wheel598.py) are specific to these sources.
