# How large is the last answer before the loop?

[Rows 338 and 342](271-clock.md) have the same values at zero, one and two. Then they diverge on every input. At two both return $C_U$. Here is an exact recurrence, a narrow comparison on the fast-growing scale, and an independently reproducible fragment of U.

Use [our convention](167-landmarks.md), $F_0(x)=x+1$, $F_{k+1}(x)=F_k^{[x]}(x)$. Bracketed exponents count iterations. Then
$$
\boxed{F_6(2)=F_5^{[2]}(2)<U<F_5^{[3]}(2)<F_7(2).}
$$

The **last 120 decimal digits of U** are

```text
356706277752829691217842361207486039931710586506488430912475344642295704490037638669854745453088632426309364328469364736
```

The unshared BLC size of the full β-normal form is $5U+6$ bits. The digits above are of the index. The sources measure 42 bits each, excluding the input. This is a fixed-input result about two partial functions, with no Busy Beaver optimality claim.

## Derive the number from the application table

Use full β reduction without η. Write $N_x=C_x=\lambda f z.f^{[x]}z$, $M=N_2$, $G a b=b\,a\,b\,a$. Begin at M and apply G four times, naming the results A, B, C, D in that order. We want $D M M$. Use even $x\ge2$ for the numerical arguments. Here $T^{[p]}$ denotes the unary composition power as a lambda value when no argument follows.

### One level

$$
A N_x=N_x M N_x M=N_{f(x)},\qquad f(x)=2^{x^{2^x}},\qquad f(2)=65536.
$$
Since $A A=A M A M=A^{[65536]}M$, for any $p\ge1$ put
$$
a(p)=f^{[p+65535]}(2),\qquad A^{[p]} A=N_{a(p)}.
$$

### Two levels

$$
q(x)=f^{[x]}(x),\qquad \beta(p)=a(p\,a(p)),\qquad g(x)=\beta(q(x)).
$$

Indeed $B N_x=A^{[x]}N_x\,A=A^{[q(x)]}$. For a power of A,
$$
B(A^{[p]})=(A^{[p]}A)\,A^{[p]}A
=A^{[p\,a(p)]}A=N_{\beta(p)}.
$$
Thus $B^{[2]}N_x=N_{g(x)}$. The self-application matters too. Write
$$
e=\beta(1),\qquad R=q\left(g^{[e/2-1]}(e)\right).
$$
Then $B A=N_e$ and $B B=B A B A=B^{[e]}A=A^{[R]}$. The first application gives $N_e$, the next $e/2-1$ pairs apply g, and the final B makes a power of A. Consequently for even $p\ge2$,
$$
B^{[p]}B=N_{b(p)},\qquad b(p)=g^{[p/2-1]}(\beta(R)).
$$

### Three and four levels

Define
$$
v(x)=g^{[x/2]}(x),\qquad w(x)=b\big(v(x)\,b(v(x))\big).
$$
Then $C N_x=B^{[x]}N_x\,B=B^{[v(x)]}$ and $C(B^{[p]})=B^{[p\,b(p)]}B$ for even p. Thus two copies of C apply w to a numerical index. Finally
$$
D M=C^{[2]}M\,C=C^{[w(2)]},\qquad
\boxed{U=w^{[w(2)/2]}(2)}.
$$

Each division by two counts completed pairs on an even branch. No numerical approximation of an exponent has been used.

## Why the window is so narrow

All comparisons below are on integers at least two, restricted to even arguments where needed. The finite hierarchy is increasing in the argument and strictly increasing in the row on this range. We have $F_1(x)=2x$, $F_2(x)=x2^x$ and $F_3(2)=2048$.

**First estimate.** $F_3^{[2]}(x)<g(x)<F_3^{[7]}(x)$.

* $F_2(x)< f(x)<F_2^{[3]}(x)$. For the upper bound compare $\log_2 f(x)=2^{2^x\log_2 x}$ with $F_2^{[2]}(x)$. Hence $F_3(x)<q(x)<F_3^{[2]}(x)$, since the right side allows $x+F_3(x)>3x$ calls of $F_2$.
* For $t\ge65536$ similarly $a(t)<F_3^{[2]}(t)$ since $t+F_3(t)>3(t+65535)$. As $t\,a(t)<F_3(a(t))$ we get $\beta(t)<F_3^{[3]}(a(t))<F_3^{[5]}(t)$. Apply this at $t=q(x)>65536$.
* For the lower bound $g(x)=f^{[q(x)a(q(x))+65535]}(2)$. There are more than $2x+F_3(x)$ steps. Allow x to reach at least x, then $x+F_3(x)$ more to exceed $F_3^{[2]}(x)$.

**Second estimate.** $F_4(x)<w(x)<F_4^{[20]}(x)$.

The first estimate gives $F_4(x)<v(x)<F_4^{[2]}(x)$, since $x+F_4(x)>7x/2$. Also $e<g(2)<F_4^{[2]}(2)$. Applying the bounds for v and q gives
$$
R<F_3^{[2]}(F_4^{[2]}(e))<F_4^{[3]}(e)<F_4^{[5]}(2).
$$
In particular $\beta(R)<F_4^{[6]}(2)$ by the preceding estimate for $\beta$. For even p, $p<b(p)$ since $\beta(R)>2$ and each g step gains more than two. At the other end
$$
b(p)< F_4^{[2]}\big(\max(p,\beta(R))\big)\le F_4^{[8]}(p).
$$
Put $z=v(x)$. Then $w(x)>z$ and $z\,b(z)<F_4(b(z))$. Hence
$$
w(x)<F_4^{[9]}(b(z))<F_4^{[17]}(z)<F_4^{[19]}(x).
$$

**The starting value is already high.** $a(1)=f^{[65536]}(2)>F_4(2)$, since $F_4(2)=F_2^{[2050]}(2)$. Thus $e=a(a(1))>F_4(2)+4$. In $g^{[e/2-1]}(e)$ the lower estimate pays for more than $F_4(2)$ calls of $F_3$ from above $F_4(2)$. This exceeds $F_5(2)$. Applying q gives $R>2F_5(2)+4$, and $w(2)\ge\beta(R)>R$.

Therefore $U$ exceeds $F_4$ iterated $2+F_5(2)$ times from two, exactly $F_6(2)$. Conversely $20w(2)<F_6(2)$ by the second estimate, since $F_4(y)>20y$ for $y\ge2$ and $2+F_5(2)>21$. The total number of $F_4$ iterations needed for the upper bound on U is at most $20w(2)/2$, hence less than $F_6(2)$. Starting instead at $F_6(2)$ gives the upper bound $F_5(F_6(2))=F_5^{[3]}(2)$.

## How to read digits of an index we cannot write

The [program](../tower_digits.py) has three routes.

1. **Direct application.** Work with levels and powers. On one copy of a level execute $(b\,a)\,b\,a$ literally. Apply powers by iteration. Keep small counts exactly and larger counts by their residue modulo $10^{\max(d,2)}$ for d requested digits. The cutoff $4d+64$ exceeds both prime-power exponents. Modulo each prime power, a nonunit vanishes at large exponents, and a unit has period dividing the chosen modulus. This makes integer multiplication and positive exponentiation exact in the quotient. A repeated state permits jumping to the end of an orbit only after checking that every represented count covers the transient and agrees modulo the period.
2. **Arithmetic recurrence.** Use the same quotient on the formulas above. For a count divided by two the original modulus must be divisible by twice the period, and the transient check uses the reduced count including any offset. A failed check gives no digit claim.
3. **Stabilization.** Every w output is a value $f^{[k]}(2)$ with $k\ge65536$, by tracing the last operation back through b, g and $\beta$. Along that orbit, after the first step, inputs are multiples of four coprime to five. If two such inputs agree modulo $5^j$, their f values agree modulo $5^{j+1}$. Indeed the exponents $2^x$ agree modulo $4\cdot5^j$ by the order bound for 2 and divisibility by four. Thus $x^{2^x}$ agrees modulo $5^j$ by the unit power rule, and also modulo four. Exponentiating 2 again proves the claim. Starting at $f(2)$, d further steps therefore give the common residue of every later iterate modulo $5^d$. Those iterates all vanish modulo $2^d$ since each step at least doubles the power of two as a number. Combine the two residues. This argument alone gives any requested suffix through 65,535 digits, with no claim about the practical cost at that limit.

```sh
python3 tower_digits.py 120
python3 -m unittest test_power_demand.Power.test_readouts
```

The command prints the suffix only on agreement of all three methods. It concerns a single successful input. No step count or practical full expansion follows from it.
