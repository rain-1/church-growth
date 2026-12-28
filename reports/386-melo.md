# 386. Three applications change the type, and then change it back

The 49-bit term in the [BBλ table](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) has a particularly productive extension. Four extra bits buy a much larger **Church numeral**. Another four let the program use that family of computations at an index calculated from its own earlier output. Two 57-bit sources with exactly the same leaves differ by a factor of two in the number of these feedback rounds.

All sizes below are unshared BLC bit lengths after full β-normalization without η. All numerals are literal $C_x=\lambda f z.f^{[x]}z$. Superscripts in brackets mean iteration. Applications associate left. The reference is [Melo's term as analyzed by Tromp](https://tromp.github.io/blog/2026/01/28/largest-number-revised), credited there to Patcail and 2014MELO03. We compare the actual outputs without an ordinal convention.

> [390](390-level.md) compares the strongest program here with the entire family in [388](388-spines.md) and with w218.

## The sources

~~~text
M  = C₂
T  = λg y. y g M
U  = λx. x (x T)
L  = λx. x T x
V₃ = λx. x (x x)
V₄ = λx. x (x (x x))
~~~

In increasing **output** order, with all abbreviations expanded when measuring source costs,

| Bits | Name | Closed source | Result |
|---:|---|---|---|
| 49 | Melo | $(\lambda u.u\,u)\ U$ | $C_p$ |
| 53 | Tree | $(\lambda u.u\,u\,u)\ U$ | $35\cdot 2^p-31$ bits |
| 57 | Power | $(\lambda u.(u\,u)(u\,u))\ U$ | $C_{p^p}$ |
| 53 | Right3 | $U\ V_3$ | $C_{G_2(A_7)}$ |
| 57 | Diagonal | $(\lambda u.u\,u\,u\,u)\ L$ | $C_{D^{[q-1]}(q)}$ |
| 57 | Right4 | $U\ V_4$ | $C_{G_3^{[2]}(A_9)}$ |
| 60 | Delay | $(\lambda u.u\,u\,u\,(\lambda v.u))\ U$ | $48(K^{[r-1]}(p))^2+29$ bits |
| 57 | Left | $(\lambda u.u\,u\,u\,u)\ U$ | $C_{K^{[r]}(p)}$ |
| 57 | Double | $(\lambda u.u\,(u\,u\,u))\ U$ | $C_{K^{[2r]}(p)}$ |

The symbols are defined below. In particular $r=(p-1)/3$ is an integer. The two main literals are

~~~text
53  (λ1(1(λλ12(λλ2(21)))))(λ1(11))
01000110011000000101101100000011100111010000110011010
57  (λ1(111))(λ1(1(λλ12(λλ2(21)))))
010001100101101010000110011000000101101100000011100111010
~~~

## The 49-bit starting point

Put $A_1=2$, $A_{j+1}=2^{A_j}$. The left spine of $j$ copies of $M$ reduces to $C_{A_j}$, by $C_a C_b\to^* C_{b^a}$ for positive indices. Write

$$
W_0=T,\qquad W_{j+1}=T W_j,\qquad H=W_1=T T.
$$

The literal opening $U U\to^* M\,M\,M\,M\,M\,M\,H\,M$ takes 28 head contractions, as in Tromp's Lemma 1. Thus the original program applies $H$ a total of $A_6$ times to $M$.

Here is the arithmetic that makes this safe. For $s,x\ge2$ define

$$
d_{s,0}(x)=x^s,\qquad d_{s,i+1}(x)=d_{s,i}^{[x]}(2).
$$

The term $P_{s,i}=T^{[i]} C_s$ represents $d_{s,i}$ on numeral arguments. The base case is the Church rule. At the successor, $T P_{s,i} C_x\to^*P_{s,i}^{[x]}M$, giving a finite iteration of the preceding representation. All rows are strictly increasing in $x$, nondecreasing in $s$, and at least $x^2$. They increase with the row number because the first $x-1$ iterations already pass $x$.

$H$ applied once to a numeral $C_n$ produces $P_{2,n}$. Applied **twice** it produces a numeral again. Indeed for $n\ge2$,

$$
H(H C_n)\to^* P_{2,n} T M
\to^* M P_{2,n-1} M M
\to^* C_{F(n)},\qquad F(n)=2^{d_{2,n}(2)}.
$$

The penultimate expression first computes $d_{2,n-1}^{[2]}(2)=d_{2,n}(2)$, then uses that numeral on $M$. Hence

$$
G_2(n)=F^{[n/2]}(2)\quad(n\text{ even},\ n\ge2),\qquad p=G_2(A_6).
$$

In fact $G_2(2)=F(2)=A_6$. The row $d_{2,1}(x)=2^{2^x}$ gives $d_{2,2}(2)=A_5$. All $F$ outputs are powers of two with even exponent, so they are even and congruent to 1 modulo 3. In particular $3\mid p-1$.

## A hierarchy of reusable operators

For $j\ge2$ and even $n\ge2$ put

$$
G_{j+1}(n)=G_j^{[n]}(2).
$$

Then **$W_j C_n\to^* C_{G_j(n)}$** for every such $j,n$. At $j=2$, $W_2 C_n\to^*H^{[n]}M$, and the even count permits pairing. At a successor $W_{j+1} C_n\to^*W_j^{[n]}M$. Every intermediate result is an even numeral. Each induction step therefore supplies both the value and termination for all finite indices, including indices produced during execution.

All $G_j$ are strictly increasing on even inputs, have values congruent to 1 modulo 3, and satisfy $G_j(n)\ge2^n$. For the exponential bound, $d_{2,n}(2)\ge n+2$ by strict row growth. Start with $G_2(2)=A_6$ and use $G_2(n+2)=F(G_2(n))$ and $2^n\ge n+2$. At higher levels the $n-1$ iterations before the last reach at least $n$ since every application increases the even argument by at least two. Also

$$
G_{j+1}(2)=G_j(G_j(2))>G_j(2),\qquad G_3(2)=G_2(A_6)=p.
$$

### Reversing which side contains the tick

The new 53-bit source moves $T$ into the left abstraction. Let $V_{j+1}$ apply $j+1$ copies of its input with right association. Then $V_{j+1} T\to^* W_j$ and

$$
U V_{j+1}\to^* W_j^{[j-1]}(W_j W_j).
$$

For $j\ge1$ we have $W_j W_j\to^*W_{j-1} W_{j-1} M M$. After $j$ repetitions we have $H$ followed by $2j$ copies of $M$. The first two give $H M M\to^*C_{d_{2,2}(2)}=C_{A_5}$ and each additional $M$ raises the tower by one. Thus $W_j W_j\to^*C_{A_{2j+3}}$. Right3 gives $G_2(A_7)$, Right4 gives $G_3^{[2]}(A_9)$.

## The three-application cycle

Let $Z_k=\lambda z.T^{[k]}z$. A numeral first becomes a function that prepends ticks, then a tick tower, then a larger numeral. For $x\ge2$,

$$
U C_x\to^* Z_{x^2},\qquad
U Z_k\to^*W_{2k},\qquad
U W_j\to^* C_{G_{j+1}(2)}\quad(j\ge2).
$$

The first calculation is $C_x(C_x T)$, iterating the operation $T^{[x]}$ exactly $x$ times beneath a binder. The second is $Z_k(Z_k T)$. For the third, $U W_j=W_j(W_j T)$ reduces to

$$
(W_j T) W_{j-1} M
\ \to^*\ M W_{j-1} M W_{j-1} M.
$$

This is also a reduct of $W_j(W_j M)$. More directly, reduce $M W_{j-1} M$ to $C_{G_j(2)}$ using the proof for $W_j C_2$. Applying that to $W_{j-1}$ and $M$ gives $C_{G_j(G_j(2))}$, as required. Therefore

$$
U^{[3]} C_x\to^* C_{K(x)},\qquad K(x)=G_{2x^2+1}(2).
$$

Left becomes $C_p U U\to^* U^{[p]}U\to^* U^{[p-1]} C_p$, completing precisely $r$ cycles. Double instead gives

$$
U(C_p U)\ \to^*\ (C_p U)((C_p U)T)
\ \to^*\ U^{[2p]}T.
$$

Now $U T\to^*W_2$ and $U W_2\to^*C_{G_3(2)}=C_p$. The same starting numeral appears after two steps, leaving $2p-2=6r$ applications. A single change of parentheses buys **another $r$ whole cycles**.

Delay becomes $U^{[p]}(\lambda v.U)$. The first call strips the unused binder and the next gives $C_p$. We have $p-2=3(r-1)+2$ calls left, ending on $W_{2x^2}$ with $x=K^{[r-1]}(p)$. Its fully normalized size is $29+48x^2$, since $W_0$ costs 29 and $W_{j+1}$ has normal form $\lambda y.y\,\operatorname{nf}(W_j)\,M$, adding 24 bits.

## Checking all the inequalities

Tree becomes $C_p U$. Its normal form is $\lambda z.B_p$ with $B_0=z$, $B_{i+1}=B_i(B_i T)$. These terms have variable head and normal arguments. The body lengths start at 2 and satisfy $b_{i+1}=2b_i+33$, giving the displayed size. Power reduces to $C_p C_p$. Since $p\ge A_6$, we have

$$
5p+6 <35\cdot2^p-31 <5p^p+6 <5G_2(A_7)+6.
$$

Indeed $A_7\ge A_6+4$ gives two extra calls of $F$, and $2^{2^p}>p^p$ by $p^2\le2^p$.

For Diagonal, $L L$ reduces in 91 literal head contractions to a spine of 33 copies of $M$. Put $q=A_{33}$. Then $L L L L\to^*L^{[q-1]}C_q$ and each $L C_n$ gives $D(n)=d_{n,n}(n)$. For even $n\ge4$,

$$
F(n)\le D(n)\le F(F(n)).
$$

For the lower bound use $D(n)\ge d_{2,n}(3)=d_{2,n-1}(d_{2,n}(2))$ and $d_{2,n-1}(z)\ge2^z$. For the upper bound, $x^n\le d_{2,n+1}(x)$ for all $x\ge2$. To see this, the right side dominates both $d_{2,1}(x)$ and $d_{2,1}(n)$, the latter by evaluating row $n+1$ at 2 and using $d_{2,n}(2)\ge n$. For $z=\max(x,n)\ge4$ we have $z^z\le2^{z^2}\le 2^{2^z}$. Lifting this base comparison through $n$ row updates gives

$$
D(n)\le d_{2,2n+1}(n)\le d_{2,2n+2}(2)\le F(F(n)),
$$

using $F(n)\ge 2n+2$. Every output of $D$ on even inputs is even, so these inequalities iterate. As $q-1>A_7/2$ and $F^{[q]}(2)\ge q$,

$$
G_2(A_7)<D^{[q-1]}(q)<G_2(6q).
$$

Just 35 of the $A_6/2$ iterations in $p$ reach at least $A_{36}$, so $p>6q$. Right4 beats $G_4(2)=G_3(p)=G_2^{[p]}(2)>G_2(6q)$, since $A_9>2$. Conversely $G_5(2)=G_3^{[G_4(2)]}(2)$ exceeds Right4, because $G_3(2)=p>A_9$ and more than two calls remain. Already $K(p)>G_5(2)$.

Finally $G_j(2)\ge2^j$ by induction, so $K(x)\ge2^{2x^2+1}>48x^2+29$ for $x\ge4$. Each cycle strictly increases its input. Since $r\ge2$, Delay beats Right4 even after accounting for the five bits per numeral iteration, Left beats Delay, and Double beats Left. All comparisons are of finite normal forms, with no assumption that a larger ordinal notation means a larger value.

## Reproduction and limits

~~~sh
python3 -BO melo_search.py
~~~

The [search and replay](../melo_search.py) uses the BLC parser and closed head step from [verify_61.py](../verify_61.py). It screens both $T$ and the [61-bit witness's tick](383-triple.md) $\lambda g f y.y\,g\,f\,M$ through 60 bits.

* One abstraction applied to the tick, with all binary trees of $k\ge1$ variable leaves.
* Two abstractions, each with a nonempty binary application tree of its variables. Insert the tick as one extra leaf on either side, with all orders, associations and positive splits. The cost is $|T|+4+4k$ for $k$ variable leaves in total. Also try placing one unused binder around a variable, charging three extra bits.

The bounded probe keeps the first head spine with at least three consecutive copies of $M$, stopping at 100 macro steps or a stack over 70. Of 8,196 distinct sources, 705 reached this shape, all with the two-argument tick. Among openings with the precise remaining arguments $(T T), M$, 53 bits was the first size to raise the starting height above six. The independent literal replay checks the nine selected prefixes and two small readout recurrences. The unbounded reasoning above is handwritten.

These are selected witnesses. The screen says nothing about optimality, other tick designs or terms outside the grammar. In particular a trivial unused outer binder can increase a normal-form bit count by two. Right3 improves the **numeral itself**. The strongest 57-bit source here also fits an at-most-60-bit budget. The exact-60 Delay term illustrates the difference between stopping after a whole cycle and stopping two applications into one.
