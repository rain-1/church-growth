# 511. One safe argument clears the stack

Three 38-bit programs all score at precisely the same positive inputs, the multiples of six. They are **strictly ordered by their running records**. The first increases the initial value, the second squares the number of rounds and the third raises it to its own power. They illustrate a more general theorem about normalizing arbitrary finite application trees.

Use full normal-order β reduction without η. Write $M=C_n=\lambda f x.f^{[n]}x$, with square brackets denoting iteration. Score only the literal normal forms $C_k$. Let $R_P(N)$ be the largest score through input N, including $-1$ as a default. In the following programs $T=\lambda b c.c\,b\,M$ and $A=\lambda a.a\,T$. All applications associate to the left.

| Rank | BLC | Body after supplying M | Seed index | Rounds |
|---:|---|---|---:|---:|
| [34-bit B](297-fixed.md) | `0001011000011000000101101101111010` | $M\,A\,M$ | $n$ | $n$ |
| 28874027, S | `00010110000110000001011011011110011010` | $M\,A\,(M\,M)$ | $n^n$ | $n$ |
| 32201996, D | `00010110011000011000000101101101111010` | $M\,(M\,A)\,M$ | $n$ | $n^2$ |
| 32451316, E | `00010101101000011000000101101101111010` | $M\,M\,A\,M$ | $n$ | $n^n$ |

The seed and round columns apply for $n>0$. In the third program each call performs n appends. In the fourth, applying the numeral to itself changes the numeral **before** the appends start. In all four the M inside T stays fixed.

## A normalization theorem with no fixed bound on the counter

Write $R(w)=\lambda x.x\,w_1\ldots w_s$ for a finite list of closed trees, possibly empty. In particular $R([])=I$. Write $K(h)=\lambda x.h$. Work up to β equivalence.

* A **pure** tree H is a positive numeral, $K(h)$ with pure h, or $R(w)$ with pure children.
* A **mixed** tree U may be any pure tree, a frame $R(w)$ where w is a concatenation of blocks H or U H, or a power $Q_r=\lambda x.\theta^{[r]}(x)$ for any positive r. Each U in a two-letter block must be followed by its own pure argument.
* A template $\theta$ is built from a parameter, closed pure constants and frames. At every frame, each child containing the parameter must immediately precede a parameter-free child. This includes $x\mapsto R(x,M)$, the action of T, and $x\mapsto R(x,M,x,M)$. Templates can nest.

A template applied to any pure tree constructs another pure tree. With a mixed input it constructs a mixed tree. This follows by syntax alone. Its action can therefore be repeated any finite number of times, including on a mixed tree of much greater size than the original. Each $Q_r$ itself normalizes by expanding the template on a fresh variable. All trees normalize by induction on the constructors.

**Claim.** An application with both sides in U belongs to U. If the argument is pure, the result is pure. Thus even a self-application with a counter duplicating the argument can normalize for a structural reason.

First pure trees are closed under application. Reduce a word of pure trees at its first two entries. A frame forwards its children after the next entry, and a constant replaces the pair by its payload. A numerical head acts by

$$
 C_p C_q=C_{q^p},\qquad C_p K(h)=K(h),\qquad C_p R(w)=R(w^p).
$$

Here $w^p$ repeats the list p times. At each move count top-level entries by tree height, from largest to smallest. The vector decreases lexicographically. A repeated list is inside a single frame of unchanged height, and the numerical head has disappeared. Thus a single pure tree remains.

Next prove together, for mixed X and pure h and k,

$$
 X h\in H,\qquad h X k\in H.
$$

Induct on X, considering a power an atomic constructor. Pure X is settled. A power sends h to a pure tree by construction. In the second product a numerical h combines the counts, $C_p Q_r=Q_{pr}$ for the same template, and a constant h discards X. A pure frame h gives X a nonempty list of pure arguments, including k.

For $X=R(w)$ we have $X h=h\,w$. Read one block at a time. A singleton uses pure closure and a pair uses the second assertion for a strict child of X. For the other assertion a numerical h gives $k\,w^p$, handled by exactly the same blocks. A constant discards X. If h is a frame, use the just-proved first assertion on the first pure argument of X, possibly k itself.

Now prove $X Y h\in H$ for mixed X,Y and pure h by induction on the sum of their constructor sizes. Pure X is settled. For a power X its action constructs a mixed tree, so the first assertion above suffices. For $X=R(w)$ read $Y\,w\,h$. With an empty list this is $Y h$. A pure first block clears Y immediately. A first pair Z k gives $Y Z k\in H$ by smaller sum, since Z is a strict child of X. The remaining blocks now preserve purity. In particular when w is nonempty we obtained $R(w)Y\in H$ **before** using h.

This proves the claim. For an empty frame the binary result is just Y, for a power it is the template construction, and for a pure numerical operator the remaining cases are list repetition and counter multiplication. A pure constant discards its operand.
## What the automatic prover discovers

[clear511.py](../clear511.py) works at $n\ge4$. For an abstraction it tries a constant, an ordinary frame, then a template with the parameter at its actual binding depth. A list is checked by one bit remembering whether a pure argument is owed. Pure constant subexpressions must be closed. An unexamined parameter can appear inside a constructed frame, with **no** appeal to the application theorem being proved. Testing an arbitrary expression on an abstract U in place of this constructor test would circularly accept $\lambda x.x x$.

For an application the checker tries closure, β contraction and a separate induction principle. Recognize numerical application trees and nested powers, as in D and E. Every such count is at least n. After zero to three explicit steps, find a class containing the current seed and check one application of the step to a fresh representative of the **entire class**. A result in that class suffices for every remaining step. This works even if the step itself is outside U. For example $a\mapsto a\,a\,T$ preserves U by two applications of the theorem. A finite derivation gives a normalizing construction even when the counted loop is nested in another proof. Resource exhaustion gives no judgment.

A success proves tail normalization, hence a computable bound on all numerical hits by absorbing the finite prefix in a constant. The following sharper comparison is by hand. The prover does not need to guess an ordinal.

## Why extra rounds beat a larger seed

Use the [hierarchy convention](167-landmarks.md) and put $L=F_{\omega\cdot2}$ and $J(x)=L^{[x]}(x)=F_{\omega\cdot2+1}(x)$. For every $N\ge12$ we have

$$
\boxed{R_B(N)<R_S(N)<J(N)<R_D(N)<R_E(N)<J(J(N)).}
$$

All four programs normalize everywhere. At zero B and D give $C_0$ while S and E give I. At one they give T. For larger inputs the [reset calculation](297-fixed.md) starts at **any** numeral of index $p\ge n$ of the same parity as n. Thus it applies also to the seed $n^n$. Each complete block of three appends at even n or four at odd n gives a new numeral of that class. All intermediate states are normalizing misses. Each count in the table is odd at odd n and divisible by three exactly when n is. This proves the claimed positive scoring domain.

Here are the exact numerical instructions at a hit. For the chosen even input $n\ge6$ use

$$
\begin{aligned}
 h_0(x)&=x^n,& h_{i+1}(x)&=h_i^{[x]}(n),\\
 \ell(x)&=n^{h_x(n)},&g_2(x)&=\ell^{[x/2]}(n),\\
 g_{i+1}(x)&=g_i^{[x]}(n)\quad(i\ge2),&Z_n(p)&=g_p(n).
\end{aligned}
$$

Start p at the seed index. Replace p by $Z_n(p)$ once per **three** rounds. The final p is the score. The estimates proved in [297](297-fixed.md) are

$$
 Z_n(p)\le L(p),\qquad Z_n(Z_n(p))>L(p+5).
$$

Also $g_{i+1}(n)\ge2g_i(n)$, so $Z_n$ strictly increases with its input. At a positive hit attaining B's record, S strictly improves it. For either seed the initial index is below $L(N)$, since $L(N)>N^N$ by the finite rows. Hence $R_S(N)\le L^{[1+\lfloor N/3\rfloor]}(N)<J(N)$.

For the other comparisons take $n=6\lfloor N/6\rfloor$. Two resets bridge the gap from n to N, and each further pair gives more than another L. Consequently

$$
 L^{[n^2/6]}(N)<R_D(N)\le L^{[\lfloor N^2/3\rfloor]}(N),
 \qquad
 L^{[n^n/6]}(N)<R_E(N)\le L^{[\lfloor N^N/3\rfloor]}(N).
$$

Since $n\ge12$ and $N\le n+5$, we have $n^2/6>N$ and $n^n/6>N^2/3$. Finally $J(N)>N^N$, so even E's upper bound lies below $J(J(N))$. No monotonicity of the successive record-setting inputs was assumed.

## A sharp warning and a check

Moving a pure argument to the **other side** is dangerous. The superficially similar $T'=\lambda b c.c\,M\,b$ would require the unprotected list $[M,b]$. With that replacement the original B diverges in weak head from input six by [303](303-odd.md). [Report 512](512-strip.md) follows this behavior through larger contexts.

Run `python3 -B -m unittest test_clear511`. [The tests](../test_clear511.py) check the sources and early inputs, β identities with small counters, the phase calculation and numerical inequalities, nested and duplicating templates, and rejection of the swapped and universal controls. The inequalities involving the hierarchy are mathematical arguments. The tests never materialize an enormous positive hit.
