# 465. The first nested challenger to Double costs exactly $8p+41$ bits

Let $p$ be the **numeral index output by Melo's 49-bit source**. This report gives two exact results, both restricted to specified syntax.

* Among all 66 programs of at most 60 bits in the copy grammar below, every one normalizes. The unique largest answer is still [Double](390-level.md) at 57 bits. This includes every binary bracketing.
* Within the right-associated part of that grammar, the **shortest** program with a larger answer than Double has $8p+41$ bits. We can exhibit it without printing it. We also obtain the unique best placement of every available application, for every budget starting at 49.

The second result shows why adding another right-associated application is a poor way to spend four bits here. At the winning budget Double gets to iterate a three-step process a number of times controlled by p. The challenger has to write enough repetitions into its syntax to pay for every one.

[390](390-level.md) places Double below even the $H(4)$ stage of the published 61-bit program. Thus this class cannot win at 60. These are handwritten theorems with finite checks. The upper bounds leave arbitrary λ terms, other kernels and nested binders open.

## Grammar and numerical operators

Use full β-normalization without η and count bits of the unshared BLC syntax tree. Application associates left. Square brackets count iterations. Define

$$
 M=C_2,\quad C_x=\lambda f z.f^{[x]}z,\quad
 R_a=\lambda g y.(y^{[a]}g) M,\quad
 X_{a,r}=\lambda x.x^{[r]} R_a,\qquad a,r\ge1.
$$

A source is $(\lambda u.B) X_{a,r}$ for any binary application tree B on b copies of u, including a single leaf. The cost is $29+4(a+r+b)$, since $R_a$ costs $25+4a$, $X_{a,r}$ adds $2+4r$, the outer abstraction costs $4b$ and its application costs two.

For the right-associated part with at least two copies, write

$$
 P(a,r,s)=(\lambda u.u^{[s]}(u\,u)) X_{a,r},\quad s\ge0.
$$

Its cost is $37+4(a+r+s)$. Put $h=a+r+s-1$ so this is $41+4h$. Define $A_h=P(1,h,0)$ as in [456](456-ascent.md). Double lies outside this branch.

Recall the arithmetic in [388](388-spines.md). With $W_j=R_a^{[j]} R_a$, for $j\ge2$ the operation $W_j$ sends an even numeral of index x at least two to the numeral of index $D_{a,j-1}(x)$. Concretely, for $f_0(x)=x^2$, $f_{i+1}(x)=f_i^{[x^a]}(2)$, put

$$
 L_a(x)=2^{f_{x^a}^{[a-1]}(f_{x^a+a-1}(2))},\quad
 D_{a,1}(x)=L_a^{[x^a/2]}(2),\quad
 D_{a,j+1}(x)=D_{a,j}^{[x^a]}(2).
$$

Indeed $R_a v C_x$ gives $v^{[x^a]} M$. A pair of $W_1$ applications gives $L_a$ by the two-step rule in 388. Pair the bottom calls, then proceed by finite iteration. Write $d_i=D_{1,i}$. We use the bounds proved in 388. On even arguments each $D_{a,i}$ is increasing in the input, in a and in i, and at least exponential. For $x\ge a$ we have $D_{a,i}(x)<d_i^{[2]}(x)$. Also $d_i(2)>2^{i+5}$ by induction from $d_1(2)=2\uparrow\uparrow6$ and $d_{i+1}(2)=d_i(d_i(2))$.

## The exact three-step rule with two adjustable counts

Fix $a,r$, abbreviate $X=X_{a,r}$, and for $j\ge r$ with $j+a\ge3$ define

$$
 E(a,j,r)=D_{a,j-1}^{[r-1]}(D_{a,j+a-2}(2)).
$$

When $j=r=1$ the outer iteration is empty and no row zero is needed. The identity $W_j R_a\to^* W_{j+a-1} M$ for $j\ge1$ follows by opening the outer $R_a$. So $X W_j\to^* C_{E(a,j,r)}$. Reducing the outer redex of P and applying X once gives $X^{[r+s]}R_a$. The first two calls produce $W_r$ and then $C_{E(a,r,r)}$ when $r+s\ge2$ and $a+r\ge3$.

Starting from $C_n$ for even $n\ge2$, the following are the results of one, two or three calls.

| Calls | Reduct | Full length for the first two exits |
|---|---|---|
| 1 | $\lambda z.R_a^{[n^r]}z$ | $4+(21+4a)n^r$ |
| 2 | $W_{rn^r}$ | $25+4a+(20+4a)rn^r$ |
| 3 | $C_{K_{a,r}(n)}$ | $K_{a,r}(n)=E(a,rn^r,r)$ is the next **index** |

One call multiplies the count by n exactly r times. The next concatenates r copies of the resulting operation starting at $R_a$. Each wrapping by $R_a$ adds $20+4a$ bits for a closed payload and one more bit if the single free z moves under a binder. These directed reductions work under binders without η. All numerical steps preserve evenness. Hence arbitrary further iterations terminate.

## Which placement wins?

**Theorem.** For each $h\ge2$ the unique largest output of P at cost $41+4h$ is that of $A_h$. It is also the unique maximum through that budget within P.

First fix $a$ and $\ell=r+s$. For $r\ge2$ moving one unit from s to r leaves $\ell$ unchanged and strictly increases the initial index, each subsequent cycle function pointwise, and both unfinished lengths at the same n. This follows directly by increasing the row, argument or iteration count in E. The same holds starting at $r=1$ when $a\ge2,\ell\ge2$. Thus we can set $r=\ell$.

Here is the quantitative estimate for changing a. For $j\ge r\ge1$ with $a+j\ge3$,

$$
 \begin{array}{ll}
 2^{E(a,j,r)}<d_{j+a-1}(2) & (a\ge2),\\
 2^{E(1,j,r)}<d_{j+1}(2) & (a=1).
 \end{array}
$$

For $a\ge2$, let $u=j+a-2$. If $u\ge2$, the outer row in E has index at most $u-1$. Opening $D_{a,u}(2)$ therefore bounds E by $D_{a,u-1}^{[b]}(2)$ with $b=2^a+r-1$. Raise the starting point to $2a$ and use the two-step bound from 388 b times. We get

$$
 E(a,j,r)<d_{u-1}^{[2b+2a]}(2)
$$

since $2a$ extra calls reach at least $2a$. But $d_{u+1}(2)=d_{u-1}^{[d_u(2)]}(2)$ has at least one further application, because $a,r\le u+1$ and $d_u(2)>2^{u+5}$. For $u=1$ the only case here has $a=2,j=r=1$. Its index $D_{2,1}(2)=L_2^{[2]}(2)<L_1^{[4]}(2)$ by 388, while $d_2(2)=L_1^{[d_1(2)/2]}(2)$. For $a=1$ we have $E(1,j,r)=d_{j-1}^{[r]}(2)$, and $d_{j+1}(2)=d_{j-1}^{[d_j(2)]}(2)$ has more than r calls. This proves both estimates.

For an $a\ge2,r=\ell\ge2$ contender the first numeral n is $E(a,r,r)$, versus $m=E(1,h,h)=d_{h-1}^{[h]}(2)$ in $A_h$. Since $h=a+r-1$, we have

$$
 n\ge d_{h-1}(2)>2^{h+4},\qquad m\ge d_h(2)>2^n.
$$

We record a useful comparison rule. If $a,r\le h$, $h\ge2$, $n\ge2^{h+4}$ and $m\ge2^n$, then the numerical lead survives one complete cycle. In fact for **any** $v\ge2$,

$$
 K_{1,v}(m) \ge d_{v m^v-1}(2)>2^{K_{a,r}(n)}.
$$

To see this, $60h^2 n^h<2^n$. Indeed for $c=\lfloor\log_2 n\rfloor\ge h+4$, the logarithm on the left is less than $6+c(c+3)<2^c$. Hence $v m^v-1>rn^r+a$, enough rows by the estimates just proved. After matching the complete cycles, either computation can have zero, one or two calls left. The same elementary inequality bounds the length after **zero, one or two** calls starting at n by $2^n$. Starting at m each of those three lengths is at least $5m+6$ by the table. The larger computation has at least as many complete cycles since $h\ge r$. Any remaining cycles only increase its index. This proves strict victory.

For completeness the short launches require three small exceptions.

* If $\ell=1$, the result is $R_a R_a$ of length $45+8a$, with $a=h$. This is smaller than $A_h$ for $h\ge2$.
* For $a=r=1,\ell=2$ the answer is $R_1(R_1 M)$ of length 64.
* For $a=r=1,\ell\ge3$ the third call yields the numeral of index $2\uparrow\uparrow5$, since applying the preceding answer to $R_1$ gives the same reduct as applying it to M. Compare with $P(1,2,\ell-2)$, which reaches $C_p$ in **two** calls with $p=d_2(2)>2^{2\uparrow\uparrow5}$. The comparison rule now applies with the fixed parameter 2, regardless of $\ell$.

Finally $A_1$ has length 53. For $h\ge2$, $P(1,h,1)$ adds one call to $A_h$ and strictly improves the score, seen by comparing successive exits in the table. In particular at the third exit $K_{1,h}(n)\ge d_{hn^h-1}(2)>2^{hn^h+4}$ covers the preceding linear cost in $hn^h$. Since $A_{h+1}$ wins at that new budget, the maxima increase strictly.

## The exact crossover

Double is $(\lambda u.u\,(u\,u\,u))X_{1,2}$. By [386](386-melo.md) its normal form is the numeral of index

$$
 K^{[b]}(p),\qquad K=K_{1,2},\qquad b=2(p-1)/3.
$$

Here $p\equiv1\bmod 3$ since it is a power of two with even exponent. The key identity is $X_{1,2}(C_p X_{1,2})\to^* X_{1,2}^{[2p]}R_1$, using composition of the p-fold operation. The first two calls give $C_p$.

Set $h=2p-1$. The first numeral n of $A_h$ exceeds $2^{h+4}$. It also satisfies

$$
 2^n<d_{h+1}(2)\le d_{2p^2}(2)=K(p).
$$

Now $A_h$ has $\lfloor(h-2)/3\rfloor=b-1$ complete cycles remaining and two unfinished calls. Double also has $b-1$ cycles left after its first. The comparison rule with $v=2$ preserves its lead and covers that final unfinished exit. So Double wins over every P through $41+4(2p-1)=8p+37$ bits.

At $h=2p$, $A_h$ starts at an index strictly above p. There are exactly b complete cycles and no unfinished calls. Each cycle $K_{1,h}$ dominates $K_{1,2}$ strictly. This proves the claimed first cost $41+8p$. It refers to the right-associated family P. It is not a lower bound for arbitrary programs.

## All bracketings through 60 bits

The budget requires $a+r+b\le7$. The [checker](../copies60.py) gives counts 1, 3, 7, 16, 39 at respectively 41, 45, 49, 53, 57 bits. There are no larger costs through 60. Single copies return the already normal X. All pairs and all fully right-nested trees are covered above. Here are the others.

**Three leaves with $r\ge2$.** The extra bracketing is $X X X$. When $r=2$, $a=1,2$ and $X X=C_n$ up to β. The answer $C_n X$ has length $(31+4a)2^n-(27+4a)$ by iterating the rigid body $z(z R_a)$. Here $n\le d_3(2)$, using the estimate above when $a=2$. For $r=3$ we have $a=1$ and $X X X\to^*R_1^{[n^3]} X$, where $n=d_2^{[3]}(2)<d_4(2)$. Its length is $43+24n^3$. All three lengths are less than $d_6(2)$ by exponential growth, far below even $K(p)$.

**Four leaves with $r\ge2$.** Only $a=1,r=2$ fits. Alongside the right comb and Double there are Left and Power from 386, both smaller, and $(X(X X))X$. The latter gives $R_1^{[p^2]}X$ and length $39+24p^2<K(p)$.

**The case $r=1$.** For $a=1$ all three-copy forms give the length-64 answer above. Every four- or five-copy form reaches a left spine of four to six copies of M, possibly with one final $R_1$ or X. These finite prefixes are checked by substitution. For $a=2,3$ set $q_a=D_{a,a-1}(2)$ so $R_a R_a R_a\to^*C_{q_a}$. The left-associated three-copy result is a left spine of $a+1$ copies of $R_a$ followed by M, because $(R_a R_a)X\to^*X^{[a]} R_a M$. This gives $C_{2^{q_2}}$ at two and $R_3^{[q_3]}M$ at three. The four-copy case only fits at two. Four of its forms append $R_2$ or X to $C_{q_2}$ or $C_{2^{q_2}}$. The balanced one is the $p2$ case of [389](389-census.md), already below Melo. For any positive t, $C_t R_a$ costs $4+(21+4a)t$, $C_t X$ costs $4+(27+4a)t$ and $R_a^{[t]}M$ costs $16+(20+4a)t$. These follow from the same closed and open wrapping rules as above, with X appending one argument each time. Since $q_a<d_a(2)$ by 388, all these scores are below $d_6(2)$ too.

Run `python3 -BO copies60.py` to see all 66 literals, the finite launch partition, and small-index checks of the general formulas. The checker uses explicit head contractions for the short trees and tests both nonnumerical exits independently by full normalization. It does not evaluate the immense numerical answers.
