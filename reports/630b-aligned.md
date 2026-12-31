# 630b. Align the two towers

~~~text
37.17237758  0001011000011000000101101100110111010
             λm.m (λa.a (λb c.c b (c a))) m
~~~

**Theorem.** On every input $C_s=\lambda f x.f^{[s]}x$ with $s\ge4$ the program has no full β-normal form. The maximum literal Church index through cutoff N, starting at $-1$, is therefore eventually constant. Use full normal-order β including under binders without η. No assertion about weak heads is needed. The seed and each clock in a nonempty nest of clocks around the update may independently be application trees on the input. All their indices are positive powers of s, since $C_i C_j=C_{j^i}$ by reduction.

## The alignment identity

Assume a full normal form. All binders are used for positive inputs, so [strong normalization follows](224-relay.md#why-an-eager-execution-can-refute-full-normalization). We may demand any product inside any reduct. To prove failure it suffices to revisit the same class of demanded products after positive reduction, indefinitely.

Let M be the numeral seed. Write $[x]_p=\lambda z.x^{[p]}z$ and define

$$
G(a)b c=c\,b\,(c\,a),\qquad A=G(M),\quad U=[A]_m,\quad B=G(U)
$$

where m is the seed index. Write $S_i(x)=A^{[i]}x$, $Y_i=S_i(M)$, $V_i=S_i(U)$, $E_i=S_i(B)$, $E=E_m$. The update $x\mapsto x\,G(x)$ gives U, E, then $E\,G(E)$. This last contains $E_{m-1} M$ in a reduct, by taking the subcall $(G(E) M) E_{m-1}$. Every subsequent update retains a copy of the preceding state.

For any positive i we have

$$
S_i(x)y=y\,S_{i-1}(x)\,(y M),\qquad
S_i(x)C_t=S_{i-1}(x)^{[t]}(C_t M).
$$

The trick is to expand **two** applications at once. For positive i,j,

$$
S_i(x) S_j(z) =
(S_{i-1}(x) S_{j-1}(z))\,(S_{i-1}(x)M)\,(S_j(z)M).
$$

In particular $S_1(x)[A]_p=S_p(x)Y_p$ and $(B x)[A]_p=S_p(x)V_p$. Each of these reduces the product of two huge towers to an initial value $x M$ or $x U$, then p steps appending the two operands on the right. The first appended operand at step i is always $Q_{i-1}=S_{i-1}(x)M$.

## Ordinary products

Use N for any numeral and P for any $[A]_p$. **Allow independent bases** $L\in N$ and $K=[A]_q\in P$ in the two towers

$$Y_i(L)=S_i(L),\qquad V_i(K)=S_i(K).$$

The original towers use $L=M,K=U$. Below we suppress the bases in class calculations. Y means $Y_i(L)$ with $i>0$, R means $[Y_i(L)]_p$ with $i\ge2$. All numerical indices and power counts here are positive powers of s. This is preserved by numeral application and flattening powers, which multiply counts. Heights of towers need no such restriction except where indicated. Letters in products denote classes of closed values and can change indices and bases. The operator A still captures the fixed M.

* $Y_i N=N$ by height induction. $Y_i Y_j=N$ by alignment. The bottom is N or a power of Y if the left tower runs out first. Either gives N after appending N and N. Thus $Y_i P=N$ by aligning $S_p(Y_{i-1})Y_p$.
* $V_1(K) C_t=K^{[t]}(C_t M)=Y_{qt}(C_t M)$, and $V_i Y=N$ by alignment. If the left tower runs out, $K Y$ or $K L$ is Y. Otherwise the bottom is $V_k(K)L$, either Y or N. The appended operands are Y or N, then N, giving N. This is simultaneous induction on i. Indeed $V_i N$ for $i\ge2$ iterates $V_{i-1}$ on a numeral t times. For even s the first level alternates N and Y, returning N after even iterations, and every higher level preserves N. For odd s each level sends N to Y of height at least two by odd alternation.
* $R N=R P=R Y=N$ by the Y rules. Also $Y_i R=N$ since $R Y_{i-1}$ and $R M$ are N, so $R R=N$.

## A closure calculation

In the rest of the proof Y in an output class or in $\mathcal D$ means height at least two. The Y column still accepts every positive height. Every Y output below comes from a power count, an even higher tower, or $V_i N$, so this restriction is preserved.

Let $\mathcal D=\{N,P,Y,R\}$. Suppose x sends N,P into $\mathcal D$, Y into N or Y, and R into N. Then so does $S_1(x)$ and hence every $S_i(x)$.

The following table gives $a\,b\,N$ with **independent** row a and column b in $\mathcal D$.

| a / b | N | P | Y | R |
|---|---|---|---|---|
| N | N | Y | N | N |
| P | N | N if even, Y if odd | N | N |
| Y | N | N | N | N |
| R | N | N | N | N |

For the P row, $[A]_p N$ and $[A]_p Y$ are Y, and $[A]_p K=V_p(K)$, so the parity law applies since $p\ge4$. For the last entry $[A]_p R=S_p(R)$ preserves numerals by height induction from $R N=N$ and the numeral identity. The other rows follow directly from the ordinary products.

For the Y column, $S_1(x)Y_j(L)=(xY_{j-1}(L))(x M)N$. At one the first two factors $x L,x M$ may be different members of $\mathcal D$. The table covers them all. For $j>1$ the first operand is N or Y so the same table applies. For R, $Y_j(L)x=xY_{j-1}(L)(x M)$ lies in $\mathcal D$ for $j\ge2$. Two further applications of $Y_j(L)$ give N, hence $R x=N$ and $S_1(x)R=N$. The N column now follows by iterating x. For P align $S_p(x)Y_p(M)$. The first step gives $(x M)(x M)N$, and the subsequent steps preserve N or Y by the table because each appended pair has classes $\mathcal D$, N.

More explicitly to avoid a dependence on higher heights in the P column, reason by induction on the maximal reduction length of a demanded product. Each use of a closure assertion at any height for a subproduct in these calculations follows a contraction of the parent. Thus the closure assertion for all heights follows whenever the stated base rules for x hold on strongly normalizing calls.

In the special case where x exchanges N and P and s is even, all positive $S_i(x)$ send N and P to N. The N column follows by even iteration. For P the first aligned result is $P P N=N$ at height one, and all later operands are N. At higher heights all operands are N from the start.

## The B tower

Write $W_h=B^{[h]}N_0$ with arbitrary numeral base $N_0$. For $h\ge1$ put $x=W_{h-1}$. We claim

| s | $W_h N$ | $W_h P$ | $W_h B$ |
|---|---|---|---|
| even | P | N | N |
| odd | in $\mathcal D$ | R | R for $h\ge2$ |

For odd s use induction in h with the closure calculation. The numeral base sends Y to a power of Y and R to R, so handle $h=1$ separately. In all cases $W_h C_t=x^{[t]}P$ since $C_t U$ is P. This proves the first column by the preceding height, using even swaps for even s. Also $W_h Y_j=(xY_{j-1})(x M)N$, so the same Y argument works, including the numeral base since any power of Y sends N to N. Likewise $W_h R=R x(R U)=N$, with $R x=N$ immediate for the numeral base.

For the second column align $S_p(x)V_p$. At $h=1$, the initial value is P, every Q is N, so step one gives $P N Y=N$. Step two gives N for even s and R for odd s. These persist since $R N Y=R$. For later h with even s the initial N becomes $N P Y=Y$, then $Y N N=N$ and remains N by the special closure calculation. For odd s the initial R stays R since $R\,d\,Y=R$ for every $d\in\mathcal D$, with the appended Y of height at least two.

Finally $W_h B=(x U)(x U)D$ where $D=(B U)U=V_m V_m$. Aligning D starts at $U U=V_m$, giving $V_m Y Y=R$ at step one. The later steps give N for even s and R for odd s, since Q is N or Y. Thus for even s $W_h B$ is either $P P N=N$ or $N N N=N$. For odd s at $h\ge2$ it is $R R R=R$.

## The unavoidable return

From $E_{m-1} M$ descend to $E_3 M$ by the numeral identity. Now $E_1 C_t=W_t$ with numerical base $C_t M$. Also $E_1 W_t=(W_t B)(W_t M)$.

* For even s this last product is $N P=P$. Inside $E_2 N$ the first three of at least four applications of $E_1$ therefore reach $E_1 P$.
* For odd s the product is $R\,d=N$. Hence $E_2 N$ alternates under $E_1$ and ends at a W tower after an odd count. The second application of $E_2$ inside $E_3 M$ reaches $E_2 W_t=W_t E_1(W_t M)$, containing $E_1 U$ by expansion of $W_t=B W_{t-1}$.

In either case $E_1 P=S_p(B)Y_p$ contains $E_{p-1} M$ by alignment and hence another $E_3 M$. This strictly descends the supposed finite reduction budget, a contradiction.

[Replay](../aligned630.py) with `python3 -B aligned630.py` checks the source, recognizer and elementary class calculations. The unbounded inductions are handwritten.
