# 465b. Five diagonal calls from one occurrence of the operation

A 60-bit program gives a larger normal form than **any** of the fully right-associated sources through 60 bits in [465](465-copies.md). It falls short of 57-bit Double. The exact comparison is more interesting. We can put the program strictly between three and four whole feedback rounds starting from Melo's answer, with an exponential gap on either side.

~~~text
M = λf z.f (f z)
B = (λm.m m m (λx.x (λg y.y g m)) m) M
010001010101101010000110000001011011011110100000011100111010
~~~

Use full β-normalization without η and measure unshared BLC syntax trees. Application associates left. Square brackets count iterations. Let $C_n=\lambda f z.f^{[n]}z$ and $a_1=2,\ a_{k+1}=2^{a_k}$. Denote by $B_k$ the displayed source with k copies of m **before** the inner abstraction, so $B=B_3$. The reference to m inside that abstraction has one-based index four, costing five bits. The entire abstraction costs 24. Including the outer binder, its argument, the trailing m and applications gives $48+4k$ bits.

## Why sixteen appends matter

Put $T=\lambda g y.y\,g\,M$ and $I=\lambda x.x\,T$. The leading spine of k copies of M gives $C_{a_k}$, so $B_k\to^*I^{[a_k]}M$. That is M with exactly $a_k$ copies of T appended to the right of a **left-associated** application. The same T plays three different roles in succession.

As in [390](390-level.md), let $f_0(x)=x^2$, $f_{i+1}(x)=f_i^{[x]}(2)$, $D(x)=2^{f_x(2)}$, $d_1(x)=D^{[x/2]}(2)$ and $d_{i+1}(x)=d_i^{[x]}(2)$ on even inputs at least two. Put $W_j=T^{[j]}T$. The [two-step numerical rule](456-ascent.md) gives $W_j C_x\to^*C_{d_{j-1}(x)}$ for $j\ge2$ by pairing calls to $T T$ at the bottom, then iterating at each higher level.

For any even $n\ge2$, three appends to $C_n$ give successively

$$
 \lambda z.T^{[n]}z,\qquad
 W_n,\qquad
 W_n M\to^*C_{d_{n-1}(2)} .
$$

Indeed $W_n T\to^*W_n M$ by the rule of T. Thus every third operation gives another even numeral. Set $b_0=2,\ b_{i+1}=d_{b_i-1}(2)$. For $k\ge2$ the clock $a_k$ is one modulo three. The final extra append gives a single lambda around nested copies of T. Each adds 24 bits and increases the index of the one free variable by one. We obtain the exact score

$$
 N(B_k)=4+25b_{(a_k-1)/3},\qquad N(B)=4+25b_5 .
$$

For $k=1$ the result is $W_2$, of length 77. These are finite normalizing computations for every positive k.

## Comparing the iterations one at a time

Let $p=d_2(2)$ be Melo's index, $K(x)=d_{2x^2}(2)$, $z_0=p$, $z_{j+1}=K(z_j)$. [386](386-melo.md) shows that Double gives $C_{z_m}$ for $m=2(p-1)/3$.

**For every $j\ge0$** we have

$$
 b_{j+1}<z_j,\qquad b_{j+2}>2^{2^{z_j}} .
$$

For the first comparison $b_1=d_1(2)=a_6<p$ and the smaller input always selects a smaller row. For the second, $b_2=d_{a_6-1}(2)$ has at least three rows to spare over $p=d_2(2)$. Each increase of a row sends its value at two to at least two raised to that value. If $b_{j+2}>2^{2^{z_j}}$, then $b_{j+2}-1>2z_j^2+3$, giving the same surplus again. Likewise the first comparison for $j\ge1$ has at least three rows to spare because $2z_{j-1}^2\ge b_j+2$. Thus

$$
 \boxed{2^{5z_3+6}< N(B) < 2^{N(B)} < 5z_4+6.}
$$

The upper gap uses $z_4\ge2^{2^{2^{b_5}}}$ and $2^{2^{b_5}}>4+25b_5$. By 465, the best right-associated program through 60 is $A_4$, of length $29+96(d_3^{[4]}(2))^4$. This is already below $b_2$, since $d_3^{[4]}(2)<d_5(2)$ and $a_6-1>8$.

## How long would a clock have to be?

There is an exact threshold. Write $p=a_h$. Such an h exists. The function $f_1(x)=2^{2^x}$ maps towers of twos to towers of twos. The higher rows preserve this by iteration from two. Consequently D sends all the inputs here to towers, and $p=d_1(d_1(2))$ is a tower.

For $2\le k\le h$ there are at most $(p-1)/3=m/2$ triples. Even allowing the final linear size factor, Double wins by the row surplus above. At $k=h+1$ the count $(2^p-1)/3$ exceeds $m+2$ and $b_{m+2}$ already beats the numeral length of Double. Hence the first cost in this clock family to beat Double is **$52+4h$**, where h is the tower height of Melo's answer index. In the [right-associated branch](465-copies.md) the corresponding threshold is $41+8p$. Both are far above 60 bits. Neither threshold constrains unrelated encodings.

[append60.py](../append60.py) checks the source, seed sharing and full clock expansions at 52, 56, 60 bits and the first two appends on small numeral indices. The arbitrary-index formulas and comparisons are handwritten.

~~~sh
python3 -BO append60.py
~~~
