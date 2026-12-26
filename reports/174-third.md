# One more argument reaches a third tower of ω

Put $U(x)=F_{\omega^{\omega^\omega}}(x)$ with the iteration and fundamental sequences of [note 167](167-landmarks.md), extended below. There are two strict **58-bit** programs on opposite sides of U. Write $p_-(n),p_+(n)$ for their output indices. For $n\ge6$,

$$
U(n-1)<p_-(n)<U(n)<p_+(n)<U(U(n)).
$$

The trick is to move **one extra copy of the input** from a seed to a clock. It changes the comparison with U while repairing the failure at zero in both places.

~~~text
K k h f y = y k h f y

P- n = n K n n (n n) n
0001010101011000000000010101011011110111011010101001101010

P+ n = (n n) K n n n n
0001010101010110100000000001010101101111011101101010101010
~~~

K here is the displayed four-argument term, obtained from Tromp's three-argument operator in [note 162](162-transformers.md) by adding one more binder and one more argument. Inputs start at $C_0$ with $C_i=\lambda f x.f^i x$. We require full β-normalization to a literal Church numeral, without η. The unshared BLC size of $C_i$ is $5i+6$. The increasing unbounded reference bounds also give the corresponding eventual comparisons for running maxima, since finite initial exceptions are eventually absorbed.

## The exact recursion and boundary inputs

Generalize to $P(n)=Q(n)\,K\,n\,n\,C(n)\,n$ with Q,C any nonempty application trees of the variable n. With a,b leaves respectively, the cost is $46+4(a+b)$ bits. K alone costs 32. Write $Z=C_0$ and $I=\lambda x.x$. At zero each tree gives Z or I since these are closed under application.

* If Q returns Z, then $P(0)=Z\,Z\,C(Z)\,Z=C(Z)\,Z$, giving Z exactly when C returns I.
* If Q returns I, then $P(0)=K\,Z\,Z\,C(Z)\,Z=Z\,Z\,Z\,C(Z)\,Z=Z$.

At one every tree gives $C_1$ and the whole term gives $C_1$ by β alone. In particular, the 54-bit choice with one leaf in each tree returns I at zero. Both minimum-cost repairs above are strict in this template. Global minimality remains open.

Fix $n\ge2$ and let $q,c$ be the indices of Q and C, computed by replacing a leaf by n and each application of indices a,b by $b^a$. We use $f^{[k]}$ for k-fold iteration and work throughout on arguments $x\ge n$. Define

$$
\begin{aligned}
 g(x)&=x^c, & (A f)(x)&=f^{[n]}(x),\\
 (W_0(B)f)(x)&=(B^{[n^x]}f)(x),\\
 (W_{j+1}(B)f)(x)&=((W_j^{[x]} B)f)(x).
\end{aligned}
$$

The exact output index is

$$p(n)=(W_{q-1}(A)g)(n).$$

Here an integer is represented by its Church numeral, a function by a closed term that sends every represented integer in the domain to the represented result, and so on recursively at each higher type, always up to β. There is no requirement that higher-type terms themselves have full normal forms. The numeral $C_n$ used as an operator represents A, and $C_c$ used as a function represents g. In $K\,C_n\,B\,f\,C_x=C_x\,C_n\,B\,f\,C_x$ the leading pair gives $C_{n^x}$ and thus the $W_0$ rule. In $K\,W_j\,B\,f\,C_x$ the same position now iterates $W_j$ on B exactly x times. This gives the next rule. Since $C_q$ iterates K on $C_n$ exactly q times, one iteration is used to get $W_0$ and the remaining $q-1$ increase the subscript. All iterations are finite over previously established operations. The interpretation ends in a literal numeral up to β, proving normalizability by confluence.

## Why these operators describe a third tower

Use $F_0=s$ with $s(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. Split off one final copy in Cantor normal form and take

$$
(\gamma+\omega^{\delta+1})[x]=\gamma+\omega^\delta\cdot x,\qquad
(\gamma+\omega^\lambda)[x]=\gamma+\omega^{\lambda[x]}
$$

for a nonzero limit $\lambda$. This agrees with note 167. In particular the subscript at U descends to $\omega^{\omega^x}$.

Extend the earlier D operators to transfinite subscripts by

$$
(D_0 f)(x)=f^{[x]}(x),\quad
(D_{\beta+1}f)(x)=(D_\beta^{[x]} f)(x),\quad
(D_\lambda f)(x)=(D_{\lambda[x]}f)(x).
$$

For $\alpha=0$ or $\alpha$ with last exponent at least $\beta$ we have

$$D_\beta F_\alpha=F_{\alpha+\omega^\beta}.$$

At zero this is the successor rule. At a successor the x transformations append x copies of the previous power. At a limit the last exponent takes its own fundamental sequence. These are precisely the two displayed fundamental sequences. The restriction on the last exponent keeps the prefix intact.

Now let $E_j$ be $W_j$ with the clock $n^x$ replaced by x at level zero. Thus

$$
(E_0(B)f)(x)=(B^{[x]}f)(x),\qquad
(E_{j+1}(B)f)(x)=((E_j^{[x]}B)f)(x).
$$

For $\beta=0$ or $\beta$ with last exponent at least j,

$$E_j(D_\beta)=D_{\beta+\omega^j}.$$

At $j=0$ the two sides are $D_{\beta+1}$. At the next j, x iterations append x copies of $\omega^j$ to $\beta$, giving the fundamental sequence at $\beta+\omega^{j+1}$. Consequently

$$E_j(D_0)s=F_{\omega^{\omega^j}},\qquad U(x)=(E_x(D_0)s)(x).$$

The first ladder appends powers to the ordinal index. The second appends powers to its exponent.

## Comparing the two clocks

Take the strictly increasing functions $f\ge s$ on $[n,\infty)$. Write $f\le_t g$ for pointwise comparison on the tail from $t\ge n$. Admit operators B on this function class satisfying $Bf\ge f$ and preserving each $\le_t$. Both A and $D_0$ qualify, with $A\le D_0$. Write $B\le_t C$ if $Bf\le_t Cf$ for every f.

Both $W_j$ and $E_j$ send admitted operators to admitted operators, increase them weakly, and preserve each $\le_t$. For the base case, increasing the argument increases the clock and each further application of B weakly increases the function. At a fixed argument any comparison on its tail persists under all the iterations. The same proof applies at the next j, now iterating the operation on operators. This also proves $W_j\ge E_j$, $W_{j+1}\ge W_j$ and $E_{j+1}\ge E_j$. On $B\ge D_0$ each $E_j(B)$ strictly improves B since $E_j(B)f\ge B(Bf)\ge D_0(Bf)>Bf$. In particular U is increasing.

**Lower estimate.** We have $(W_0(A)f)(x)=f^{[n^{n^x}]}(x)$, so $W_j(A)\ge D_0$ for every j. In $W_{q-1}(A)$ at argument n, spend the first of n applications of $W_{q-2}$ to reach $D_0$ or higher. Since $g>s$, the following weak estimate suffices.

$$p(n)\ge ((E_{q-2}^{[n-1]}D_0)s)(n).$$

For $q=n$ the expression at $n-1$ would be exactly $U(n-1)$. The right side at n is strictly larger since these E operators on $D_0,s$ extend to the common domain $[2,\infty)$ and yield increasing functions. For $q=n^n$ we have $q-2>n$ and already the first remaining application beats $U(n)$.

**Upper estimate.** The large inner clock costs only two copies of the corresponding operation on operators. For $B\le_t C$ and $C\ge D_0$ we claim

$$W_j(B)\le_t E_j^{[2]}(C).$$

At zero let $x\ge t$, $h=E_0(C)f$ and $z=h(x)$. Since $h\ge E_0(D_0)s=F_\omega$, on $n\ge6$ we have $z>n^x$. Therefore

$$
(W_0(B)f)(x)\le(C^{[n^x]}f)(x)
< (C^{[z]}f)(z)=h(z).
$$

Two applications of $E_0(C)$ to f dominate two calls of h at x because $E_0(C)\ge D_0$. The expression $(E_0(E_0(C))f)(x)$ allows x such applications, completing the base case.

For the step, x applications of $W_j$ are bounded on this tail by $2x$ applications of $E_j$ by repeated use of the induction hypothesis. For the upper operand, at **every argument at least x** we have

$$E_j^{[x]} C\le_x E_{j+1}(C).$$

Apply $E_j$ another x times, preserving this tail comparison, then evaluate on f at x. This gives

$$
((E_j^{[2x]} C)f)(x)
\le ((E_j^{[x]}(E_{j+1}(C)))f)(x)
=(E_{j+1}^{[2]}(C)f)(x).
$$

It is important that the tail comparison holds on every future input of a routine, not only at x.

To absorb the seed let $B=E_{q-1}^{[2]}(D_0)$. For either witness $g(x)\le x^{x^x}<F_\omega(x)\le (Bs)(x)$ on $x\ge n\ge6$. For example two calls of $F_2(t)=t2^t$ already beat $t^t$ and four beat $t^{t^t}$. Hence

$$
p(n)\le (Bg)(n)\le(B(Bs))(n)
\le(E_{q-1}^{[3]}(D_0)s)(n)
<(E_q(D_0)s)(n).
$$

The last step uses $n>3$ and strict improvement. This is $U(n)$ at $q=n$. At $q=n^n$, $U(n)>q$ and advancing both the argument and the operator subscript gives the upper bound $U(U(n))$. No assumption of unrestricted pointwise monotonicity in arbitrary ordinal indices was used.

## A family test

The estimates hold eventually for every Q,C above. Once n exceeds the two fixed leaf counts, the elementary tree estimate of [note 167](167-landmarks.md) bounds q and the function g by $F_4$ at the corresponding argument. A one-leaf Q has $q=n$. Every other Q has $q\ge n^n$. Thus the number of Q leaves decides which side wins on the tail. The [general recognizer](../omega_ladder.py) handles these two examples and the two-tree extension. [The next note](175-towers.md) extends the comparison to all finite heights.

## Reproducible checks and limits

The following checks the BLC sizes, source expressions and boundary cases with the repository's full leftmost outermost β reducer.

~~~python
import blc
from atlas import numeral
from last_loss import contract

k = (((0, 3), 2), 1), 0
for _ in range(4):
    k = (k,)
for q, c in [(0, 0), (0, (0, 0)), ((0, 0), 0)]:
    p = ((((((q, k), 0), 0), c), 0),)
    print(len(blc.encode(p)), blc.encode(p))
    for n in (0, 1):
        t = p, numeral(n)
        for steps in range(100):
            u = contract(t)
            if u is None:
                break
            t = u
        expected = (0,) if q == c == n == 0 else numeral(n)
        assert t == expected
        print(n, steps, blc.encode(t))
~~~

At zero and one the raw 54-bit term takes 6 and 15 contractions. The two 58-bit terms take 7 and 17, then 11 and 17. These small reductions check the syntax and the exception at zero. The unbounded inequalities are mathematical proofs. This is an upper bound on the minimum program size, with no exclusion outside the displayed template.
