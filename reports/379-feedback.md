# 379. A strict bound pays for the odd call

**The 83-bit program beats the [82-bit BBλ entry](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) in Lean.** Write $N_b$ for the unshared normal-form length in bits of the particular b-bit program displayed below. The gap satisfies

$$
\boxed{N_{83}>2^{2^{N_{82}}}}.
$$

The [submission theorem](../Church/Feedback.lean#L368-L382) checks both BLC literals, closure, exact budgets, reductions to closed normal Church numerals, a standalone lower bound and both strict inequalities. It uses only the core Lean project. [The confluence corollary](../OrdinalBridge/Bridge/Submissions.lean#L10-L16) applies the comparison to any pair of reachable full normal forms. The [four-program theorem](../OrdinalBridge/Bridge/Submissions.lean#L32-L41) also gives $N_{82}<N_{83}<N_{87}$ and $N_{90}<N_{87}$.

The key is the difference between $m\le x$ and $m<x$. At one step in the proof we must fit m applications into two batches, each of capacity $\lfloor x/2\rfloor$. For $m=x=7$ this fails. If $m<x$, then at $x=7$ we need at most six calls. And at $x=8$ even seven calls fit, split as three and four. Keeping a strict bound on **every** numerical argument lets us do this at arbitrary nesting depth.

[Proof source](../Church/Feedback.lean) · [Printed statements](audit379/core.txt#L103-L142) · [Joint comparison](audit379/bridge.txt#L247-L267) · [Review package](../SUBMISSIONS.md)

## Two programs

Use full β-reduction including under binders, without η. Write $C_n=\lambda f x.f^{[n]}x$, where $F^{[i]}V$ denotes i nested applications to V. Application associates left. Expand the definitions before counting bits.

~~~text
K = λg a b y.y g   a b y
H = λg a b y.y g g a b y
P = λn.n K n n n n

82   (λm.m P m) C₂
83   (λm.m m H m m m m) C₂
~~~

The first program reduces to $P(P(C_2))$. The second sets $M=C_2$, $X_0=M$, $X_{j+1}=H X_j$ and reduces to $X_4 M M M$, since $M M$ gives $C_4$. Each $C_p$ costs $5p+6$ bits. These are closed programs with the seeds counted in the source.

Our earlier [hand calculation](350-audit.md#comparing-the-actual-82-bit-entry) used monotonicity of the one-copy computation and a comparison with a different seed. Here we prove a direct upper bound for P. It also proves normalization. The numerical inequality uses only finite iteration over natural numbers.

## A common numerical scale

Use [the functions from 375](../Church/Flat.lean#L14-L29). Lowercase f maps naturals to naturals. Uppercase B acts on such functions. Put $s(x)=x+1$ and define

$$
\begin{aligned}
 (D f)(x) &= f^{[x]}(x),\\
 (E_0(B)f)(x) &= (B^{[x]}f)(x),\\
 (E_{j+1}(B)f)(x) &= ((E_j^{[x]}B)f)(x),\\
 U(x)&=(E_x(D)s)(x),\qquad L=U^{[16383]}(6).
\end{aligned}
$$

The [earlier lower bound](375-flat.md) gives the 83-bit answer $C_{2^{2^k}}$ with $k\ge L$. The new task is to put the entire bit length of the 82-bit answer below L. This avoids inferring the order of finite values from a comparison of ordinal names.

The general [upper theorem](../Church/Feedback.lean#L271-L291) is

$$
 x\ge4,\quad 2\le n<x
 \quad\Longrightarrow\quad
 P C_n\to_\beta^* C_m\quad\text{for some }2\le m<U(x).
$$

It compares **different inputs** n and x. In particular it works from the actual input two. The strict result of one call supplies the strict hypothesis of the next.

## The arithmetic behind the proof

In this section x is at least four. A function f is good if $f(x)>x$ throughout this range. An operator B is strong if $B f(x)\ge D f(x)$ there for every good f.

* A strong B takes good functions to good functions. It satisfies $B f(x)\ge f(x)$ since the orbit of f advances. Thus increasing the number of applications of B to f can only increase the value at x.
* Each $E_j$ takes strong operators to strong operators and satisfies $E_j(B)f(x)\ge B f(x)$. For $j=0$ this follows by taking x iterations of B. For the successor, take x iterations of the preceding transformation. Taking just the first gives $E_{j+1}(B)f(x)\ge E_j(B)f(x)$.

Only iteration counts have been increased in those arguments. In particular we never require an arbitrary good function to be monotone in its input.

A useful [uniform estimate](../Church/Feedback.lean#L90-L120) is $E_0(B)f(x)\ge x^x$. Indeed $B f(t)\ge2t$ since each of t iterations adds at least one. Iterating this function t times gives $B(B f)(t)\ge t2^t\ge t^2$. Iterating $B(B f)$ from x for x steps multiplies by at least x at each step. So three applications of B suffice, and $E_0$ provides x.

## What an upper bound means for a λ-term

The [logical relations](../Church/Feedback.lean#L125-L169) start at a threshold $t\ge4$.

* **Below** $x$ means a directed reduction to some $C_m$ with $2\le m<x$.
* **Acts** at t relates a term v to a function f. For every $x\ge t$ and $2\le m<x$, the term $v C_m$ is below $f(x)$.
* **Maps** at t relates a term a to an operator B. At **every** threshold $r\ge t$, whenever w acts by a good f, the application $a w$ acts by $B f$.
* **Lifts** at level j relates a term v to two applications of $E_j$. For every $r\ge t$ and a term a mapping a strong B there, the term $v a$ maps $E_j(E_j(B))$ there.

The relations let a calculation move to a higher threshold and continue there. For example, if v acts by f and a term w is below x, first reduce w to a numeral inside $v w$, then apply the bound for v. Induction repeats this reasoning for any finite number of applications. Intermediate operators need only behave correctly on their designated arguments.

## Paying for the large clock once

Fix $2\le n<t$. Use $Y_0=C_n$ and $Y_{j+1}=K Y_j$. We will show that $Y_{j+1}$ lifts at level j. For the [base case](../Church/Feedback.lean#L176-L201) suppose a maps a strong B, w acts by a good f, and $2\le m<x$ at a current threshold at least t. Then

$$
 Y_1\,a\,w\,C_m\to_\beta^*
 C_m\,C_n\,a\,w\,C_m\to_\beta^*
 (a^{[n^m]}w)C_m.
$$

Put $g=E_0(B)f$ and $z=g(x)$. The estimate above gives $n^m\le x^x\le z$. We can evaluate the **same** argument $C_m$ against the larger bound z since $m<x<z$. The index of the result is strictly below

$$
 (B^{[n^m]}f)(z)\ \le\ (B^{[z]}f)(z)
 =g(z)=g(g(x)).
$$

Now $E_0(B)$ is strong. Therefore $(E_0(B)g)(x)$ covers x iterations of g at x, including the first two. Also $E_0(E_0(B))f$ at x allows x applications of $E_0(B)$ to f, including the first two. This gives the promised bound using just two copies of $E_0$.

## Paying for every higher clock

Let $v=Y_{j+1}$ lift at level j. After i applications of v to a, the resulting term maps $E_j^{[2i]} B$. If $2i\le x$, then for **every** $z\ge x$ and every good f,

$$
 ((E_j^{[2i]} B)f)(z)\le ((E_j^{[z]}B)f)(z)=(E_{j+1}(B)f)(z).
$$

So at threshold x we can replace the whole batch by one $E_{j+1}$. The quantifier over future inputs matters here. It allows the batch itself to become an argument to the next computation.

The next exact expansion is

$$
 Y_{j+2}\,a\,w\,C_m\to_\beta^* (v^{[m]}a)w C_m .
$$

Since $m<x$, split m into $\lfloor m/2\rfloor$ inner and $\lceil m/2\rceil$ outer calls. **Twice either count is at most x.** Apply the batch lemma to the inside, then to the outside with the new strong operator $E_{j+1}(B)$. This proves [the induction step](../Church/Feedback.lean#L203-L238) with exactly two applications of $E_{j+1}$. The cost stays two however deeply the clocks nest.

## Supplying the seeds

Set $t=x$, $j=n-1$ and $B=E_j(E_j(D))$. The computation $P C_n$ reduces to $Y_n C_n C_n C_n$.

1. In the first slot $C_n$ maps D. It repeats its function n times, and at every later input y the bound allows y repetitions.
2. Thus $Y_n C_n$ maps B. In the second slot $C_n$ acts by $B s$, since for $2\le m<y$ its output index is $m^n<y^y\le (B s)(y)$.
3. In the last slot $C_n$ is below x. The output index is therefore strictly below $B(Bs)(x)$.

Finally

$$
 B(Bs)(x)\le(E_0(B)s)(x)
 \le(E_j(B)s)(x)
 \le(E_{j+1}(D)s)(x)\le U(x).
$$

The third step uses three of the x available applications of $E_j$ to D. The last uses $j+1=n\le x$. [This closes the upper theorem](../Church/Feedback.lean#L240-L281).

## From two calls to 16,382

For $2\le n<6$ and any i, induction gives a literal numeral for $P^{[i]} C_n$ with index $q<U^{[i]}(6)$. Write $z=U^{[i]}(6)\ge6$. A further diagonal call absorbs the BLC length because

$$
 5q+6 < 5z+6 \le z^2 \le z^z \le U(z).
$$

Thus for $0\le i\le16382$ the whole normal form fits strictly below L in bits. [The family theorem](../Church/Feedback.lean#L327-L346) puts the **index** of the 83-bit answer above two exponentiations of this bit length. In particular the wiki source uses $i=n=2$. Converting the winning index to its own bit length only increases the margin.

The number 16,382 is a sufficient range obtained from the existing lower bound. It is not claimed to be a cutoff. The iterated programs in this corollary need not fit in 82 bits. We make no claim of BBλ optimality or priority.

## Replay

~~~sh
python3 -BO check_submissions.py
lake build
lake env lean Audit.lean
lake env leanchecker Church
~~~

The [core transcript](audit379/core.txt) includes the statement of the comparison and the independent Nanoda replay. The [bridge transcript](audit379/bridge.txt) includes the all-path and four-program theorems. See [the review package](../SUBMISSIONS.md) for the pinned revision and the full replay commands. The comparison does not depend on the handwritten parts of the earlier census.
