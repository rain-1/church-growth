# 395. The four biggest answers in a family of 3,276 programs

Take Melo's outer self-application. Give the inner function **any number of operands**, built in any way from its previous state. What wins at exactly 49 bits?

~~~text
W(B) = (λu.u u) (λx.x (x B))
B    = λg y.y A₁ … Aₖ
~~~

Here B is closed, has 29 bits, and y appears just once, as the head. Each operand may refer to g repeatedly or ignore it, introduce more binders, use self-application and contain arbitrary β-redexes. We require no literal numeral. Evaluation uses full β-normalization without η and the unshared BLC bit count. The following are the **four largest distinct lengths**, in decreasing order. Exactly two sources tie at third.

| Place | B, up to the reductions below | Description |
|---:|---|---|
| 1 | $\lambda g y.y\,g\,M$ | [Melo](385-melo.md) |
| 2 | $\lambda g y.y\,M\,g$ | [Flipped](391-flip.md) |
| 3 | $\lambda g y.y\,(\lambda r.g\,r\,g)$ | A duplicator with an exponential number of copies |
| 4 | $\lambda g y.y\,(g\,M)$ | A Church numeral |

$M=C_2$ with $C_n=\lambda f x.f^{[n]}x$. Brackets denote iteration. We give the individual comparisons first. The uniqueness and coverage statements also depend on finite programs, including several [Lambweh](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) deciders.

## A general identity when there is one operand

Let $B\,g\,y=y\,F(g)$ for any expression F. This is a template for substitution, so F need not itself cost a lambda. Write $H=B B$ and $Z=F(H)$. Then

$$
 \boxed{W(B)\to^* Z\,F(Z).}
$$

Indeed putting $V=B H$ gives $W(B)\to^*V(V B)\to^*(V B)Z\to^*B Z Z$. Also $H b\to^*b F(B)$. It is enough to understand the action of F on a very small set of operands.

For fourth place, $F(g)=g M$. Then $F(B)=B M$ sends t to $t C_4$, since $M M\to^*C_4$. Consequently $Z=H M$ sends t to $t C_4 C_4$. The whole term gives $M C_4 C_4 C_4 C_4$, a numeral of index

$$
 k=4^{4^{2^{32}}}
$$

by $C_a C_b\to^* C_{b^a}$ for positive indices. This easily clears the largest ordinary answer of 13,062,566 bits.

## Twice as many copies in one step

The two third-place sources are

~~~text
0100011010000110011000000110000100010110110101110
0100011010000110011000000110010000010111010110110
~~~

Both kernels reduce to $B=\lambda g y.y\,(\lambda r.g\,r\,g)$. Now $F(g)=\lambda r.g\,r\,g$ and $A_i=F^{[i]}(B)$. For every i,

$$
 A_i\,u\to^*\lambda y.y\,(F^{[2^i]}(u)).
$$

At zero this is B. At the next step $A_{i+1}u$ gives $A_i u A_i$, hence $A_i(F^{[2^i]}(u))$. This doubles the count. In particular $A_i A_j$ is β-convertible to $B A_{j+2^i-1}$, since both give the same one-binder expression. This use of conversion needs no η step.

Since $Z b=H b H\to^* b A_1 H$, the identity yields the following β-conversions. We retain all the trailing arguments to show when the height becomes an input.

$$
\begin{aligned}
 Z\,F(Z)&=A_1 A_1 H Z H=B A_2 H Z H\\
 &=A_3 A_1 Z H=B A_8 Z H\\
 &=A_9 A_1 H H=B A_{512} H H\\
 &=A_{513} A_1 H=B A_{2^{513}} H\\
 &=A_{2^{513}+1} A_1=B A_j,\qquad j=2^{2^{513}+1}.
\end{aligned}
$$

To read this back put $t=2^{j+1}$. The final normal form is

$$
 \lambda y.y\,(\lambda r s.s\,P_t(r)),
 \qquad P_0(r)=r,\quad
 P_i(r)=\lambda u.r\,u\,P_0(r)\cdots P_{i-1}(r)\quad(i>0).
$$

Indeed $F^{[i]}(r)$ on a fresh variable passes all its earlier iterates as successive operands of r. Each displayed tree is already normal. Counting application, variable and lambda nodes gives $|P_1|=6$ and $|P_{i+1}|=2|P_i|+1$ for positive i. Thus the length exceeds $2^t$, larger than $5k+6$ since $k=2^{2^{2^{33}+1}}<j$. On the other hand a closed tree with s nodes costs at most $s(s+1)$ bits. The length here is below $2^{2t+10}$. Writing $a_1=2,\ a_{i+1}=2^{a_i}$, we have $2^{513}+1<a_5$, $j<a_6$, $t<a_8$, so even $a_{10}$ exceeds that bound.

In the notation of [391](391-flip.md), $f_1(x)=2^{2^x}$ and $f_3(2)=f_2(a_5)=a_{2a_5+1}$. Hence the swapped program's index above $f_6(2)$ wins by a wide margin. The same note places it below Melo.

## Finite coverage

The [replay](../linear49.py) starts at the 29-bit grammar for closed terms. At depth d the indices 1 through d cost 2 through $d+1$. A lambda consumes two bits and increases depth. An application spends two bits and divides the remainder between its two children. Structural induction gives all 156,360 closed kernels. We filter the two leading binders, count every occurrence of the second variable under intervening binders, and decompose the application spine. Each operand costs at least three bits before its application node, since it cannot simply be y. This allows at most four. Each source undergoes a distinctness and closed parsing check.

| Operands | Ordinary | Shared trees | Guarded weight | Flow | Flow after one step | Cyclic calls | Symbolic | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1,872 | 4 | 178 | 316 | 1 | 2 | 3 | 2,376 |
| 2 | 582 | 0 | 17 | 148 | 1 | 0 | 2 | 750 |
| 3 | 95 | 0 | 2 | 41 | 0 | 0 | 0 | 138 |
| 4 | 5 | 0 | 0 | 7 | 0 | 0 | 0 | 12 |

These are first successes. In total **2,563 normalize and 713 have no full normal form**. Here are the checks and assumptions.

* For the 2,554 ordinary returns we compare full syntax trees from the [closure evaluator](../tick_census.py) and [substitution evaluator](https://github.com/rain-1/lambweh/blob/02892ad/normal_size.py). No output exceeds 3,625 bits. Four more are sized by the latter evaluator with maximal sharing. Sizes count repeated paths separately.
* [Guarded weight](https://github.com/rain-1/lambweh/blob/02892ad/weight.py) excludes weak head by a nonincreasing upper bound on initial binders. [Flow](https://github.com/rain-1/lambweh/blob/02892ad/nf_flow.py) excludes full normalization by a finite overapproximation of possible values and successful readbacks. In two cases we contract the first redex before analysis.
* [Cyclic calls](https://github.com/rain-1/lambweh/blob/02892ad/call_table.py) detects a return to a live application during eager evaluation and quotation. The rule here requires nonerasing syntax, where weak normalization implies strong normalization. See [Lambweh note 100](https://github.com/rain-1/lambweh/blob/02892ad/reports/100-call-table.md).
* All five symbolic cases are covered above. A timeout is never a verdict. The counts concern only this wrapper with a closed kernel and one occurrence of y. A kernel capturing x, copying y, or inspecting it by a different expression is outside this calculation.

Run `python3 -BO linear49.py ../lambweh` with Lambweh at the linked revision. The script prints the exceptional literals, checks the partition and rejects unrecognized cases. The mathematical arguments in this report are handwritten.
