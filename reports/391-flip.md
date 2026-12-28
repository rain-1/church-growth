# 391. Swapping the two arguments costs a diagonal

Here is a 49-bit program from [Lambweh's residual search](https://github.com/rain-1/lambweh/blob/c3cc36a/results/sweep/remaining49.csv.gz). It has a literal Church numeral as its full β-normal form. Its bit length beats [the wiki's 48-bit example](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions), yet loses to the 47-bit one.

~~~text
0100011010000110011000000101100000011100111010110

M = λf x.f (f x)
B = λg y.y M g
W = (λu.u u) (λx.x (x B))
~~~

In [Melo's term](385-melo.md) the body of B reads $y\,g\,M$. We just exchange g and M. The new order builds huge iteration counts while keeping the level of iteration small. We can pin the answer down to a single input interval of a **finite** row.

Use full β-normalization without η and count unshared BLC syntax bits. Application associates left. Write $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Define the same rows as in [390](390-level.md), starting with squaring.

$$
 f_0(x)=x^2,\qquad f_{i+1}(x)=f_i^{[x]}(2).
$$

**Theorem.** For the program above, $W\to_\beta^* C_w$ where

$$
 \boxed{f_6(2)< w < f_5^{[3]}(2)=f_6(3).}
$$

The output therefore has $5w+6$ bits. We also get a numeral on replacing M everywhere by **any even seed** $C_n$, $n\ge2$. The numerical interval is for two alone. These proofs are handwritten.

## Keep the counts while crossing the diagonal

Fix even $n\ge2$, put $M=C_n,\ q=n^n,\ H=B B$, and let $E_i=B^{[i]} M$, $O_a=E_{2a+1}$. A power of an operator t with positive exponent k means the unary map $\lambda z.t^{[k]}z$ when built by a numeral. We only use its action on supplied arguments. Eleven head contractions give

$$
 W\to^* H\,M\,M\,M\,H
 \to^* M\,M\,B\,M\,M\,H
 \to^* E_q\,M\,H
 \to^* O_{q/2-1}^{[q]} H.
$$

This uses $M M\to^*C_q$ and $E_{i+1}y\to^*y M E_i$. In particular $E_{i+1} E_{j+1}\to^* E_j^{[q]} E_i$.

[Note 140](140-coupled.md) tracked the shape of the result. Here we retain the numbers. Write $d_a$ for the index of $O_a E_{2a}$ and $G_a(x)$ for the index of $O_a^{[2]} C_x$, on even $x\ge n$. Set $h(x)=n^{n^x}$. Then

$$
 d_0=h(n),\quad G_0=h^{[2]},\qquad
 J_a(t)=G_a^{[t/2]}(n),\qquad R_{a+1}(p)=J_a^{[p-1]}(q).
$$

For $a\ge1$ put

$$
 L_a(p)=G_{a-1}^{[(R_a(p)+q-2)/2]}(d_{a-1}).
$$

The exact recurrences are

$$
 \boxed{d_a=L_a(1),\qquad G_a(x)=L_a(n^x).}
$$

To prove these formulas, level zero acts by $O_0 C_x=C_x M M\to^* C_{h(x)}$. Suppose all facts hold through $a-1$. Applying $E_{2a}$ successively to M, the first step gives a power of $O_{a-1}$ of exponent q. Given such a power of exponent t, the next application acts with it on M, then applies the resulting numeral to $O_{a-1}$. The exponent becomes $J_{a-1}(t)$. This proves that $E_{2a}^{[p]} M$ acts as the power of exponent $R_a(p)$ for every $p\ge1$.

Now apply $O_a$ to the plain $E_{2a}$ or its p-fold power, using $p=1$ for plain. The result is $O_{a-1}^{[R_a(p)]} E_{2a}$. The first call gives $O_{a-1}^{[q]} E_{2a-2}$ by the pair identity. Hence there are $q+R_a(p)-1$ calls on $E_{2a-2}$. The first gives $C_{d_{a-1}}$, the rest pair up. This proves $L_a$. Finally $O_a C_x=C_x M E_{2a}$ gives the power of exponent $n^x$, proving $G_a$. Every numeral obtained has even index at least n. All iterations are finite by induction on a.

## Which level survives?

A numerical argument has level zero. At level b positive take $E_{2b}$ or a positive even power of it of exponent at least q. When $O_a$ is applied to an argument of level b, write F for the returned level. Every positive return is powered. In the small square $0\le a,b<q$ the following simpler version of [305](305-coupled.md) suffices for both modes.

* $F(a,0)=a$ and $F(0,b)=0$.
* For $a,b>0$, the result is $b-1$ if $a=1$ or $b-a$ is odd, and zero otherwise.

Indeed for $b>0$ the rule just proved gives row $b-1$ iterated from level a, for an even count $R_b(p)\ge q$. The lower bound follows from $G_i(n)\ge q$, immediate by the recurrences. The diagonal is already known, so a row started at zero alternates with its own index. Row zero acting on a positive level b gives $O_{b-1}^{[R_b(p)]}M$, numerical. Column one thus gives zero. Row one starts its iteration at one, goes to zero, then finishes at $b-1$. Column two counts down to zero by row one and then alternates. There are enough steps since $a<q$.

For $a\ge2,b\ge3$ induct on $a+b$. The first call in row $b-1$ goes to zero when $a,b$ differ in parity. Otherwise it goes to $a-1$, then zero, including $a=2$ by column one. In each case the remaining alternating calls give the asserted answer.

Set $a=q/2-1$. The first of the q calls on H gives $O_a H\to^* E_{q+2a}$, of level $q-1$. For $n\ge4$, a and $q-1$ are both odd, and $a>1$. The next call gives a numeral. The remaining even count preserves numericality. For two the levels after the four calls are $3,2,1,0$. In particular all these programs normalize.

## The exact 49-bit answer

Now $n=2,\ q=4,\ h=f_1$. Define

$$
 S(x)=G_1^{[R_2(2^x)/2]}(d_1),\qquad G_2(x)=G_1(S(x)).
$$

The first call $O_1 H$ gives $E_6$. The second gives $O_2^{[4]} E_2$. The first of these four inner calls gives $O_0^{[4]} E_4$. Its first step gives $O_1^{[4]}M$. So the index at the end of that inner call is

$$
 v=h^{[3]}(G_1^{[2]}(2)).
$$

Three remaining inner calls give a power of $E_4$ of exponent $2^{G_2(v)}$. The third outer call therefore gives $O_1^{[R_2(2^{G_2(v)})]}E_2$. Including the final call leaves exactly the pairs in

$$
 \boxed{w=S(G_2(v)).}
$$

## Bounding the index

The rows $f_i$ strictly increase in i and x on integers at least two, by comparing iterations with squaring. We have $J_0=f_2,\ d_1=f_2(7)$ and $G_1(x)=f_2(R_1(2^x)+3)$. Since $R_1(p)=f_2^{[p-1]}(4)$,

$$
 f_3(x)<G_1(x)<f_3(2^x+2)<f_3^{[2]}(x).
$$

For the lower bound $2^x-1\ge x$. For the upper use $R_1(p)<f_3(p)$ and spend one more application of $f_2$ to absorb the three. Thus $J_1(t)<f_4(t)$ and $J_1^{[2]}(t)>f_4(t)$ for even $t\ge4$. For the second inequality $J_1(t)>2t$, so the next call uses more than t iterations of a function larger than $f_3$.

Consequently, for even $x\ge4$,

$$
 f_5(x)< S(x) < G_2(x)< f_5(2^x+2).
$$

In detail, put $r=R_2(2^x)$. The $2^x-1$ calls from four include at least x pairs, so $r>f_5(x)$. Also $r<f_5(2^x)$ by the single-call upper bound. Each $G_1$ call adds more than two, so $S(x)>r$. For the upper bound $d_1<f_3^{[2]}(2)$, hence $G_2(x)<f_4(r+4)<f_5(2^x+2)$.

We have $v<f_3^{[5]}(2)\le f_4(5)$ since $h^{[3]}(y)<f_3(y)$ for $y\ge2$. Hence $2^v+3<f_4(6)<f_5(2)$. It follows that $2^{G_2(v)}+2<f_5(2^v+3)<f_5^{[2]}(2)$. Applying the bounds to $S(G_2(v))$ proves the claimed interval.

## Placing the two neighbors

For [the 48-bit length](388-spines.md), $k_2=16,\ k_{j+1}=g^{[k_j-1]}(16)$ with $g(t)=t\,u^{[t]}(2)$ and $u(x)=x^{2^x}$. Since $u(x)\le h^{[2]}(x)$, $g(t)\le f_2(2t+1)\le f_2^{[2]}(t)$ for $t\ge2$. Thus $k_{j+1}<f_3(2k_j)\le f_3^{[2]}(k_j)$. In particular $22\cdot2^{k_5}-18<f_3^{[8]}(2)\le f_4(8)<f_5(2)$.

The 47-bit index is $A_2(A_2(2))$ from 388, where $A_2(x)\ge 2^{f_x(2)}$. Already $A_2(2)>8$ and $f_8(2)>f_6(3)$. The 47-bit program therefore wins, and [385](385-melo.md) puts Melo above it. This is a comparison of individual terms.

Run `python3 -BO flip49.py` to check the BLC, finite head reductions and the predicted table and two-step cycles for eight values of q. The table tests include artificial counts not arising from a seed. Neither the general induction nor the bounds follow from the finite checks alone.
