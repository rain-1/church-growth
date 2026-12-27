# 297. One extra bit makes the reset total

These programs collect numerical answers at **exactly the same inputs**. They differ in one de Bruijn index. In the first the innermost application uses the state x. In the second it reaches past x to the original input m.

```text
000101100001100000010110110111010     D m = m (λx.x (λa b.b a x)) m
0001011000011000000101101101111010    B m = m (λx.x (λa b.b a m)) m
```

Use full β-normalization without η on $M=C_n=\lambda f x.f^{[n]}x$. A hit means a literal $C_k$ and scores k. $R_B(N)$ is the largest hit through N, starting at $-1$. [D](278-reset.md) diverges at weak head on every odd n from three. **B normalizes everywhere.** Both score exactly at multiples of six, including zero.

Write $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md), so $L(x)=F_{\omega+x}(x)$ and $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$. Then

$$
\boxed{L^{[\lfloor N/6\rfloor]}(N)<R_B(N)<F_{\omega\cdot2+1}(N)}\qquad (N\ge6).
$$

This places B above every fixed number of iterations of L, including on the five inputs between hits. Yet [D clears even $F_{\omega^2+\omega}$](283-minimum.md). See [the census](293-total.md) for what this means for other programs in the same budget.

## Why nothing diverges

Fix $n\ge2$ and let $A a b=b\,a\,M$. A step takes X to $X A$. Use the [fixed-argument calculation](142-fixed.md) with $H_i=A^{[i]} M$, $G_i=A^{[i]} A$. Write V for a numeral $C_p$ of index at least n and of the same parity. This class is closed under application. Starting at V, the next three states are

$$
A^{[p]},\qquad G_p,\qquad G_p A= A\,G_{p-1}\,M=G_p M.
$$

Every $H_j V$ is numerical in the same class. The base is $M V$ and $H_{j+1}V=H_j^{[p]}M$. For $j,k\ge1$ use

$$
G_1 V=H_p,\qquad G_j H_k=G_{j-1} H_{k-1} M M,\qquad
G_{j+1} V=G_j^{[p]}M .
$$

Induct on j. The middle product always gives a numeral. For $j=1$ it is $H_k M M$, and for $k=1$ one applies $G_{j-1}M$ to M twice. In the latter calculation either a numeral or a positive H gives a numeral with those extra operands. All other cases follow from the preceding row. The last identity now shows that $G_j V$ for $j\ge2$ is numerical at even n and a positive H at odd n. Indeed $G_1$ alternates numeral and H. Each subsequent row is either numerical on numerals or continues this alternation, with the parity of p deciding the last state.

Thus the third step resets on even inputs. On odd inputs the third gives $H_k$ with $k>0$ and the fourth resets since $H_k A=H_k M$. Each intermediate state normalizes. The powers expand to $\lambda z b.b\,(A^{[p-1]}z)\,M$ with a finite expansion inside. The head b has two arguments so this misses. Positive G and H have one binder before a rigid variable head, with finite normalizable payloads. Of the n steps, an even n finishes a block exactly when divisible by three, and an odd n can never finish a block of four. At zero the result is $C_0$ and at one the result is A, a miss.

## Two hierarchies with the same successor rule

Fix an even input $n\ge6$. Numerical arguments below are at least n. Write $h_j(x)$ for the index of $H_j C_x$, and $g_j(x)$ for that of $G_j C_x$ for $j\ge2$ and even x. The exact recursions are

$$
\begin{aligned}
 h_0(x)&=x^n, & h_{j+1}(x)&=h_j^{[x]}(n),\\
 \ell(x)&=n^{h_x(n)}, & g_2(x)&=\ell^{[x/2]}(n),\\
 && g_{j+1}(x)&=g_j^{[x]}(n)\quad(j\ge2).
\end{aligned}
$$

Indeed $G_1^{[2]} C_x=H_x M M$. The reset from $C_p$ consequently has index $g_p(n)$. **The row is chosen by the last answer, but every iteration restarts at n.** This is the cost of using the outer binder.

Here is a useful estimate for that restart. If increasing maps $u_i$ at least double their argument and $u_{i+1}(x)=u_i^{[x]}(n)$ then

$$
u_{i+1}(x)\ge u_i^{[2]}(x),\qquad
u_{i+2}(x)\ge u_i^{[x]}(x).
$$

For the first spend $x-2$ doublings to reach x. For the second use the first estimate in each of x steps, then spend the first x of the resulting $2x$ steps to reach x. The argument works on even numbers if all values are even. The functions here increase and double by induction, beginning with $h_0$, and for $g_2$ using $\ell(y)>2y+1$ and $n2^{x/2}\ge 2x$. The inequality for $\ell$ follows already by iterating the first estimate on h at n.

Starting with $h_0\ge F_0$ gives $h_{2i}\ge F_i$. In particular $h_{2x}(n)\ge F_x(n)\ge x$ since the finite rows at n at least double with each rise from row one. Therefore
$$
h_{2x+1}(n)\ge h_{2x}^{[2]}(n)\ge F_x(x)=F_\omega(x).
$$
So $\ell(\ell(x))>F_\omega(x)$. In $g_2(x)$ the iterations before the last two reach x, because $6\cdot 2^{x/2-2}\ge x$ for even $x\ge6$. This gives $g_2(x)>F_\omega(x)$. Apply the restart estimate again to get $g_{2+2i}(x)\ge F_{\omega+i}(x)$ at even x. All comparison rows from $F_1$ onward here preserve evenness, by their definitions.

## Paying for five missed inputs

Suppose $p\ge n$ is the present even index and let $z=g_p(n)$. Since $g_{i+1}(n)\ge 2g_i(n)$,
$$
z\ge 2^{p-2}n>2+2(p+5)+1.
$$
Set $t=p+5$, $j=2+2t$. Now $g_j(n)>t$ by the same doubling. One further rise gives
$$
g_z(n)\ge g_{j+1}(n)\ge g_j(g_j(n))>F_{\omega+t}(t)=L(t).
$$
This avoids applying the even-domain estimate at odd t. Two resets, or six source steps, therefore advance by more than L even after allowing five extra input units. At cutoff N use the hit $n=6\lfloor N/6\rfloor$, so $n+5\ge N$. The first pair clears $L(N)$ and each further pair clears one more iterate. No monotonicity assumption on the sequence of hits is necessary.

For the other direction $h_0(x)\le F_3(x)$ since $n\le x$ and $F_2(y)=2^y y$. Induction gives $h_i(x)\le F_{i+3}(x)$. Thus $\ell(x)\le F_{x+4}(x)<F_\omega^{[2]}(x)$, using $n^y\le F_3(y)$ for $y\ge n$ and the room in one successor row. Hence $g_2(x)\le F_{\omega+1}(x)$ and in particular $g_i(x)\le F_{\omega+i}(x)$ for all $i\ge2$. One reset costs at most $F_{\omega+p}(p)=L(p)$. Every positive hit by cutoff N uses at most $\lfloor N/3\rfloor$ resets starting at most at N. This is strictly below $L^{[N]}(N)$.

## Replay

Run `python3 -m unittest test_partial34`. [The recognizer](../fixed34.py) distinguishes the two binder indices. The tests check small reductions, the phase calculation and numerical inequalities used to bridge the gaps. The hierarchy proof is by hand. It does not evaluate the first positive hit by brute force.
