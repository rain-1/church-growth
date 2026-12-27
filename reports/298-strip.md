# 298. A strip wide enough for every even input

Swap the last two operands of the [total winner](297-fixed.md).

```text
0001011000011000000101101111011010
P m = m (λx.x (λa b.b m a)) m
```

**P diverges at weak head on every even input from six onward.** Thus it is excluded from the total race. Its numerical record is still open. The proof also gives weak-head divergence at every even input from four for the [33-bit squaring program](288-square.md).

Supply a Church numeral $M=C_n=\lambda f x.f^{[n]}x$, using ordinary β reduction and no η. Weak head evaluation demands only the operator of an application until a lambda appears. Put $q=n^n$, $T a b=b\,M\,a$, $Y_j=T^{[j]}M$, $W_i=T^{[i]}T$. The single input calculation in [note 211](211-gap.md) needed a [separate finite computation](202-strip.md) for a gap of 255. Here the corresponding gap is $q-1$. We can prove all the required entries together.

## Fold the two parities into one table

Let n be even and at least four. A numerical block is M or a numeral with index a positive power of q. Call this level zero. At level $b>0$ allow either $Y_{2b}$ or its composition power with exponent a positive power of q. Let $F(a,b)$ denote the output **level** of $Y_{2a+1}$ acting on any block at level b, wherever the rule below gives a unique answer. Exponents are suppressed. The table proof must work for all their possible values.

For $i>0$,
$$
Y_i U=(U M)Y_{i-1},\qquad Y_i C_v=Y_{i-1}^{[n^v]}.
$$
By [the parity lemma](176-parity.md), an even number of copies of an odd height on a numerical block returns a numeral. Any positive number of copies of an even positive height on M returns a power of its predecessor. The indices and exponents at these returns are positive powers of q by [the arithmetic in note 202](202-strip.md). In fact $n^v$ is a power of q for every allowed v, counts multiply and numerical indices combine by exponentiation.

Thus $F(a,0)=a$ and $F(0,b)=0$. At positive b the right block applied to M gives $Y_{2b-1}^{[s]}$ with s even and at least q. Start at level a, representing $Y_{2a}$, and apply the map $z\mapsto F(b-1,z)$ exactly s times. This gives $F(a,b)$. The value of s can depend on the block. The following claims are uniform.

* $F(a,1)=0$.
* $F(1,b)=b-1$ for $b\ge1$.
* For $a,b\ge2$ in the strip $2-q\le b-a\le q-1$,

$$
F(a,b)=
\begin{cases}
0& b-a\text{ even},\\
b-1& b-a\text{ odd}.
\end{cases}
$$

Column one uses row zero. We prove the diagonal independently before using it to establish row one.

For the diagonal $F(a,a)$ the first step is $F(a-1,a)$ and the crucial neighbouring cell is $F(a-1,a-1)$. For $a\ge2$, $F(a-1,a)$ starts at level $a-1$ under row $a-1$. Its first step is zero by the preceding diagonal. It therefore ends at $a-1$. Now $F(a,a)$ starts at a, goes to $a-1$, then zero, and repeats the pair $a-1,0$. This proof starts at $F(1,1)=0$ and is independent of the strip. Now for $F(1,b)$ with $b>1$ the first step goes to zero by column one. Subsequent steps alternate between $b-1$ and zero by the diagonal, so the final level is $b-1$.

Prove the strip by induction on $a+b$. For $b=2$ iterate row one. Positive levels decrease by one and zero goes to one. In the strip $a\le q\le s$, so the final level is the parity of a. For $b\ge3$ put $d=b-a$. The first step $F(b-1,a)$ has smaller sum and difference $1-d$ in the strip. For odd d it gives zero. The remaining odd number of steps ends at $b-1$ by the diagonal. For even d the first step gives $a-1$. The second, $F(b-1,a-1)$, has difference $-d$ still in the strip since the upper endpoint $q-1$ is odd. At $a=2$ use column one. This step gives zero, and an even number of steps remain. This proves the formula.

In particular for positive odd h, $Y_h Y_{h+q-1}$ has $a=(h-1)/2$ and $b=a+q/2$. For $a\ge2$ this gives a numeral because $4\mid q$.

## How the strip forces divergence

Write $B=W_1$, $C=W_2$. For numerical $C_v$ we have $B C_v=T^{[n^v]}$. On $T^{[r]}$ with r a positive power of q,
$$
B(T^{[r]})=Y_r T=Y_{r-2}^{[q]} M=Y_{r-3}^{[s]}.
$$
Here s is another positive power of q. On this last block B returns $(Y_{r-3}^{[s]} M)T$, another power of T by odd height. Consequently $B^{[n^v]}M$ is an even power of $Y_h$, h odd and at least $q-3$. Applying that power to B gives a numeral. The first copy yields $(B M)Y_{h-1}=Y_{h+q-1}$, the second is exactly the strip entry, and even many remain. Hence $C^{[2]} C_v=(B^{[n^v]} M)B$ is numerical.

Now $W_3 M=C^{[q]}$ and $W_3(C^{[p]})=(C^{[p]}M) C$ is again an even power of C for p a positive power of q. Thus $W_4^{[2]}M=(W_3^{[q]}M)W_3=C^{[r]}W_3$ for positive r. This demands $W_2 W_3$.

For positive i,j the strict appender $W_i$ gives
$$W_i W_j=W_{j-1}^{[q]} W_{i-1}.$$
As in [note 211](211-gap.md), for even $i\ge2$ and odd $d>0$, start at $(i,i+d)$ and demand the innermost pair $i-1$ times. The result is $(d+1,1)$, which produces $W_{q+d}$. One surrounding copy now forces $(d+1,q+d)$, another pair in the same family. Every swap spends a head contraction, and the intervening forward reductions cannot increase finite head cost by [note 115](115-spine.md). This rules out a weak head. The identity
$$W_{i+1}^{[2]}M=(W_i^{[q]}M)W_i$$
propagates divergence to $W_i^{[r]} M$ for all $i\ge4,r\ge2$ by strictness.

Finally P starts with M and appends n arguments T. The first three give $T^{[n]}$, then $W_n$, then $W_n T=W_{n-2}^{[q]}M$. For even $n\ge6$ the last call diverges. Additional arguments cannot rescue it. The [diagonal descent of note 288](288-square.md) likewise reaches $W_{q-3}^{[q]}M$, with $q-3\ge4$ for every even $n\ge4$.

## Replay and limits

Run `python3 -m unittest test_partial34 test_finish41b`. The new tests iterate the table recurrence at sample counts including the two edges of the strip and check the original program. The proof is uniform in q, while the tests are finite. Nothing about the growth of successful odd inputs follows from the even calculation.
