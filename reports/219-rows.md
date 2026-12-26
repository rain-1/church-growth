# 171 bits to let the input choose a Veblen row

The [81-bit construction](183-copy.md) builds a tower of ω's whose height is $n^n$. We can go much further by changing **what a single iteration builds**. Starting from ordinal exponentiation, one step reaches the epsilon numbers. The next reaches the fixed points of the epsilon enumeration. The program can take **n such steps**.

Write $C_n=\lambda f x.f^{[n]}x$, starting at zero. Apply a closed program to this literal input and take the full β-normal form with no η. Charge just the program. All four programs below are **strictly numerical**. For every $n\ge2$ their output indices exceed the indicated functions at that same n.

| BLC bits | Program | Strict lower bound on output index |
|---:|---|---|
| 131 | Flat | $F_{\varepsilon_{\omega^\omega}}(n)$ |
| 168 | Stack | $F_{\varepsilon_{\varepsilon_0}}(n)$ |
| 168 | Nest | $F_{\zeta_0}(n)$ |
| 171 | Row | $F_{\varphi_\omega(0)}(n)$ |

These are handwritten lower bounds with computer checks of finite components. They give upper bounds on program lengths. We have no global minimality result, matching upper bounds or pairwise race between these four new programs. The bounds **do** settle a race against the earlier 81-bit program, including running maxima.

## The 171-bit program

~~~text
I  = λu.u
f  = λd.d I
d₀ = λs y.s y y
G  = λc d.c (λs a.d (λh.s h a)) (d I)
P  = λs a k d.d (λh.h (d (λy.s (y y) a k d)))
R  = λg c.c P g f

Row = λn.n R G f d₀ n

000101010101100000010101100000000001100001100111000010101011111110011010111110111101110110000110001000000101110000001111000010111101011001100010000110001000000101110101010
~~~

Expand every abbreviation in place, including the two occurrences of f. G and the rule for inserting an argument come from the [earlier study of Tromp's E0](182-epsilon.md). The change in P lets it retrieve a fresh clock from the last input, even when the intervening argument list has arbitrary length. R makes the previous row g an **argument** of the computation. The program on input three uses $R(R(R\,G))$.

Use [these fundamental sequences](217-descent.md). In brief, $F_0$ is successor, $F_{a+1}(x)$ makes x calls of $F_a$ starting at x, and $F_\lambda(x)=F_{\lambda[x]}(x)$. The Veblen rows begin with $\varphi_0(b)=\omega^b$. Each next row enumerates the fixed points of the previous row, starting at index zero. Thus $\varphi_1(0)=\varepsilon_0$, $\varphi_2(0)=\zeta_0$, and $\varphi_\omega(0)[n]=\varphi_n(0)$.

By the [row advancement theorem](218-lift.md), starting at f and applying $R^{[n]}G$ gives the label $\varphi_n(0)+1$ for every positive n. Reading it out at $d_0,C_n$ proves that for $n\ge2$ the output index h satisfies

$$
 h(n)\ \ge\ F_{\varphi_n(0)+1}(n)
 = F_{\varphi_n(0)}^{[n]}(n)
 > F_{\varphi_n(0)}(n)
 = F_{\varphi_\omega(0)}(n).
$$

For instance on **two** the guaranteed output already exceeds $F_{\zeta_0}(2)$, and on **three** it exceeds $F_{\varphi_3(0)}(3)$. We obtain these comparisons without materializing either numeral.

The proof has two parts worth separating. [Note 217](217-descent.md) shows why comparisons inside a fixed point require care and gives rules for moving them through nested expressions. [Note 218](218-lift.md) uses a descending family of tests. One use of R consumes one test stage. At a limit we recover the same guaranteed behavior on the whole intersection by proving it for arbitrarily large earlier stages. A budget of $\omega^\omega$ covers every finite row. **The ordinal paying for the proof is different from the ordinal measuring the output.**

## Three steps along the way

~~~text
Δ = λd.d d
G' = λc d.c (λs a.d (λh.s h a)) (d d)
L = λa k d.d (λh.h (d (λy.y a k d)))

Flat  = λn.n n L G' Δ d₀ n
Stack = (λg n.n g f P g Δ d₀ n) G
Nest  = λn.n n (λc.c P G f) f d₀ n
~~~

Only Stack uses the displayed shared binder. All other names are expanded, without further β optimizations. [The CSV](../results/veblen.csv) gives every bit string. In the following arguments let q denote the initial iteration count, either n for a single n or $n^n$ for $n\,n$ on the positive tail. Use $T_0=1$, $T_{i+1}=\omega^{T_i}$.

**Nest.** Its iterated function is exactly $R\,G$. The theorem gives label $B_1^{[q]}(0)$, where $B_1(0)=\varepsilon_0+1$ and $B_1(b)=\varepsilon_{\omega^{\omega^b}}+1$ for positive b. In the [restart proof](218-lift.md) the first step from this final label drops the successor. The remaining path reaches $\varphi_1^{[q-1]}(1)$ and then $\varphi_1^{[n]}(1)=\zeta_0[n]$ when $q\ge n+1$. The dropped successor makes the comparison strict. Even with $q=n\ge2$ we reach at least $\varphi_1(1)$ after dropping that successor, enough to beat $F_{\varepsilon_0}(n)$ on the tail.

**Stack.** At the base tests $\Delta$ is a code for zero since $d_i d_i$ realizes at least $M_i$ by [the copying calculation](183-copy.md). Unrolling $G^{[q]}f$ at P produces

$$ U_{q+1}\,U_q\cdots U_1,\qquad U_i=P_i I. $$

At test stage zero each $U_i$ has label zero at its type. Thus the first application gives 1 and every further ordinary application exponentiates the label once. The result at type one has label $T_{q-1}$. The special G and zero-seed arguments exponentiate twice more, giving a base code for $\varepsilon_{T_{q+1}}+1$. For $q\ge n$ a tower peel inside the epsilon subscript brings us down to $\varepsilon_{T_n}=\varepsilon_{\varepsilon_0}[n]$. Dropping the outer successor is strict.

**Flat.** This cheaper version uses only the bottom tests. Its inner clock is y, so the first iteration can be one short. We account for the delay explicitly. Put $A_k=L^{[k]}G'$ and $c(\rho)=\varepsilon_\rho+1$. Use the following three facts about base codes.

1. $G'$ acts by $b\mapsto\omega^b$ just as G does, using $d_i d_i$ in place of $d_i I$. Thus $A_1$ sends label 0 to at least 1, label 1 to $c(0)$, and $c(\rho)$ to $c(\rho+1)$. Indeed L selects the branch after z calls at the actual final $C_z$, then takes a successor. From label zero every branch realizes at least label zero by ordinary descent. From 1 or $c(\rho)$ those z calls give exactly the tower labels of the respective fundamental sequences at z. For $z\ge x$ use sequence coherence and the base diagonal rule.
2. By induction $A_k$ sends $c(\rho)$ to $c(\rho+\omega^{k-1})$ when aligned. In the induction step z calls append $\omega^{k-1}z$. Drop copies to x and use the epsilon limit rule, then restore the successor as in note 218.
3. For $k\ge2$, $A_k$ sends zero to at least $c(0)$. For $k\ge3$ it gives at least $c(\omega^{k-2})$. For $A_2$ the first two $A_1$ calls suffice. In the induction step the first $A_k$ call supplies $c(0)$ and the rest supply $c(\omega^{k-1}(z-1))$. At every final $x\ge2$ these branches dominate $c(\omega^{k-1})$ by dropping the successor and surplus copies inside the subscript. The outer successor restores the one dropped. This also supplies $c(0)$ for the next induction step, since a positive power here descends to 1 and $\varepsilon_1$ descends through $\varepsilon_0+1$.

Consequently $q\ge n^2$ gives the label $\varepsilon_{\omega^{q-2}}+1$ or better. Since $q-2\ge n$ for $n\ge2$, descend in the exponent to get $\varepsilon_{\omega^n}=\varepsilon_{\omega^\omega}[n]$ after a strict predecessor step. Even $q=n$ suffices for a strict win over $F_{\varepsilon_0}(n)$ from three onward.

## Beating the old running record

The old program S of [note 183](183-copy.md) satisfies $s(n)<F_{\varepsilon_0}(n^n)$ for $n\ge6$. Each of the four displayed lower bounds dominates $F_{\varepsilon_0+1}(n)$ there. To see the comparisons by actual descent, the two epsilon subscripts at input n descend safely to 1 by the tower and coefficient rules. For $\zeta_0$ peel to $\varphi_1(1)$, and for higher rows first descend to $\varphi_2(0)$. In each case $\varepsilon_1$ descends through $\varepsilon_0+1$. Now $F_{\varepsilon_0}(n)>n^n$ since its tower label descends to 3 and $F_3$ already suffices. So two calls of $F_{\varepsilon_0}$ beat $F_{\varepsilon_0}(n^n)$.

The upper bound for S increases and eventually exceeds its finite prefix. Thus **each new program eventually beats S even in running maximum**. This inference requires no monotonicity of the new program. The same proof works against any fixed product of the old application-tree clocks in the copying family. Their counts are eventually bounded by $F_4(n)$ by [note 173](173-quadratic.md), still below $F_{\varepsilon_0}(n)$.

## Finite checks and scope of the search

[veblen.py](../veblen.py) recognizes the complete templates. It allows a nonempty product of application trees of the input in place of the outer clock. The product is written as nested iteration of the same operator. On positive inputs an application with indices a and b has index $b^a$, and the outer factors multiply their iteration counts. Thus one leaf gives n and two or more give at least $n^2$. Longer clocks work for Row too, since $\varphi_q(0)$ descends to $\varphi_n(0)$ for $q\ge n$.

The recognizer uses exact β observation at zero and one and returns no verdict on unsupported shapes or exhausted budgets. We searched all clocks through five leaves in each template. The finite counts are

| Template | Tested | Strict | Returns I at zero |
|---|---:|---:|---:|
| Flat | 64 | 64 | 0 |
| Stack | 64 | 64 | 0 |
| Nest | 64 | 18 | 46 |
| Row | 64 | 64 | 0 |

All 256 return literal $C_1$ at one. The 210 strict programs return $C_0$ at zero. In Nest, zero iterations leave $f\,d_0\,C_0=C_0\,C_0=I$. A clock $n\,n$ instead gives I at zero **as the iterator**, retaining one copy of the operation and repairing the output. This is why the 164-bit Nest with clock n fails and the 168-bit example succeeds. The search is over these templates, far from exhaustive over all BLC at these sizes.

~~~sh
python3 veblen.py
python3 veblen.py --csv 5 | cmp - results/veblen.csv
python3 -m unittest test_veblen test_veblen_steps test_epsilon test_ait
~~~

The tests compare named terms with de Bruijn sources, independently normalize the 512 boundary calls, expose stacks through ten updates using a rigid continuation, check the selected branch at several arities, and exercise substitution and both restart cases for six starting rows. They neither expand giant outputs nor formally verify the inductions.
