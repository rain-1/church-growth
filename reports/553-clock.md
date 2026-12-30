# 553. The threshold where self-application beats feedback

Take the two instructions

~~~text
Self     h f y = y y h f y
Feedback h f y = f y h f y
~~~

Which creates the faster hierarchy? The first iterates h exactly $y^y$ times. The second uses $f(y)$ as the iteration count. Even if Self gets a head start, the first transformation can give Feedback vastly larger budgets for every subsequent step.

**The answer depends only on the first budget.** Take $y\ge n\ge6$ and a strictly increasing seed $f(t)\ge t^2$ throughout the tail $t\ge n$. At every level $j\ge1$, Self wins exactly when $y^y>f(y)$. Feedback wins all ties. The functions can cross at unboundedly many points. We give strict Church programs whose **running maxima** exchange places at every sufficiently large input.

## Four 45-bit programs

Read the closed source $\lambda m.m\,T\,m\,m\,m$ at $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction without η. The score is the index of the literal output numeral. A strict source scores at every natural input. Compare maximum scores through input n.

Here are four rows from the [review queue](../results/wild/review.csv). Each T has three binders h, f, y followed by the displayed body.

| Rank | T | Body | Source |
|---:|---|---|---|
|2578384218|Start|`y h f (y y)`|`000101010110000000010101101110110011010101010`|
|2578386926|Square|`y (y h) f y`|`000101010110000000010101100110111011010101010`|
|2578386949|Self|`y y h f y`|`000101010110000000010101011010111011010101010`|
|2578387054|Post|`y h f y y`|`000101010110000000010101011011101101010101010`|

All four are strict. Put them alongside the [41-bit R](162-transformers.md), [Live](493-swap.md), [Readout and Feedback](494-feedback.md). For $n\ge6$ the records satisfy

$$
F_{\omega^{n-1}}(n)<R<
\{\mathrm{Live,Readout,Start,Post}\}<
\mathrm{Square}<\mathrm{Self}<\mathrm{Feedback}<
F_{\omega^{n-1}}^{[6]}(n).
$$

Braces bound each member separately. The outside inequalities are from [494](494-feedback.md). These are fast variable-degree programs. The [45-bit quadratic outer clock](173-quadratic.md) still beats all four.

## The exact calculation

Freeze $n\ge2$. A seed computes a numerical function $g$ on the tail $y\ge n$. Initially the seed $C_c$ with $c\ge2$ gives $g(y)=y^c$ by $C_c C_y\to^* C_{y^c}$. Allow any strictly increasing seed at least squaring. The operation $T_j f$ on numerical functions is what $T^{[j+1]}C_n$ does to f. Define a function E with T, j, f implicit,

$$
E_0(b)=f^{[n^b]},\qquad E_{j+1}(b)=T_j^{[b]}f.
$$

For each row use that row's own E. Brackets mean ordinary iteration at the type of the operand.

| T | Body | $(T_j f)(y)$ |
|---|---|---|
| R | `y h f y` | $E_j(y)(y)$ |
| Readout | `y h f (f y)` | $E_j(y)(f(y))$ |
| Start | `y h f (y y)` | $E_j(y)(y^y)$ |
| Post | `y h f y y` | $y^{E_j(y)(y)}$ |
| Square | `y (y h) f y` | $E_j(y^2)(y)$ |
| Self | `y y h f y` | $E_j(y^y)(y)$ |
| Feedback | `f y h f y` | $E_j(f(y))(y)$ |

For Live, `y h (y f) y`, use $U_0 f(y)= f^{[yn^y]}(y)$ and $U_{j+1}f(y)=(U_j^{[y]}(f^{[y]}))(y)$. Juxtaposed function applications in the formulas associate to the left.

Indeed at zero level $C_b C_n$ gives $n^b$ calls of f. At later levels $C_b$ repeats the previous transformer b times. Square repeats a y-fold iteration y times. Post applies the resulting numeral to $C_y$. This proves the equations by finite β reductions and induction, including that the functions produced take numeral arguments to literal numerals. Starting with $C_n$ as seed, read the answer at $(T_{n-1}g)(n)$. Zero and one reduce directly to $C_0,C_1$.

All transformations preserve pointwise order and strict increase in y. They increase their operand and are nondecreasing in level and base n, by induction in the equations. In particular every $(T_jf)(y)\ge f^{[n^y]}(y)>y^y$. For the comparisons below take $n\ge6$. These estimates hold on every smaller domain obtained by raising the left endpoint of the tail. All evaluations stay on that tail. In the displayed sources the base, seed, level and argument increase together, so the scores on the positive tail are their running maxima.

## Proving the threshold

Write Q for Self and W for Feedback. Fix an increasing g at least squaring. Unlike comparing two ordinary powers, comparing the iteration counts alone would ignore the fact that the subsequent operations differ. We need two simulation bounds.

**Feedback costs at most two calls of Self.** If $p\le r^{[2]}$ on a tail then

$$W_j p < (Q_j r)^{[2]}.$$

At level zero let $z=Q_0r(y)\ge r^{[2]}(y)\ge p(y)$. The second call makes $n^{z^z}>2n^{p(y)}$ iterations of r from z, enough to simulate all calls of p from y.

At a successor level apply the inductive bound $p(y)$ times to obtain
$W_{j+1}p(y)\le u^{[2]}(y)$ where $u=Q_j^{[p(y)]}r$. The first call $z=Q_{j+1}r(y)$ again covers $p(y)$. Now $z^z>p(y)+1$, so $Q_{j+1}r(z)\ge Q_j u(z)>u^{[2]}(y)$.

In particular when $g(y)<y^y$, the **first** call $Q_{j+1}g(y)$ already has room for the $g(y)$ paired transformations and one extra, so it wins strictly.

**Two applications of the Feedback transformer beat two applications of Self.** First observe that if $p\le r$ and $r(t)>t^t$ on the entire tail then $Q_jp<W_jr$. Compare counts directly at level zero. At each subsequent level the same inequality pairs all transformations by induction, since the right side remains above $t^t$.

Now prove simultaneously for arbitrary g,

$$
Q_jg < (W_jg)^{[2]},\qquad
Q_j^{[a]}g < W_j^{[a]}g\quad(a\ge2).
$$

The first square means calling a numerical function twice. The second assertion concerns iterating a transformer.

* For the first assertion set $t=W_jg(y)>y^y$. At level zero the second call wins by $g(t)>y^y$. At positive level the second call uses $g(t)>y^y$ transformations of the preceding level from g, and its argument is larger. Apply the preceding level's second assertion with $a=y^y$.
* For the second assertion take $p=Q_jg$, $r=W_jg$. We just proved $p\le r^{[2]}$. Also $r(y)>y^y+2$ by the squaring bound. At zero $n^{r(y)}>2n^{y^y}$, hence $W_0r(y)>Q_0p(y)$. At positive level spend one of the $r(y)$ transformations making $W_{j-1}r>r^{[2]}\ge p$. This new function is everywhere above $t^t$. Pair the next $y^y$ transformations by the observation above. This proves the case $a=2$. The same observation extends it to every larger a.

Thus whenever $g(y)\ge y^y$ the second assertion at $a=y^y$ gives $W_{j+1}g(y)>Q_{j+1}g(y)$. This proves the claimed dichotomy. At level zero equal counts give equal answers instead.

## The intervening programs

The inequalities from R to each middle program follow directly by induction. Square beats both Start and Readout at zero since $f^{[y]}(y)>y^y$ and $n^{y^2}>n^y+y$. At the next level its first y transformations dominate the corresponding ones and one extra pays for the greater argument. Against Live use $n^{y^2}>yn^y$ at zero. At a successor the first Square transformation dominates $f^{[y]}$ on the tail from y. Then pair y transformations.

For Post write P and B for Post and Square. If $p\le r^{[2]}$ then $P_jp<(B_jr)^{[2]}$. At zero $z=B_0r(y)\ge p^{[n^y]}(y)$ by $n^{y^2}>2n^y$, and $B_0r(z)>z^z$. At a successor pair y transformations using induction, giving $P_j^{[y]}p\le u^{[2]}$ for $u=B_j^{[y]}r$. Spend two more transformations. Set $v=B_j u>u^{[2]}$. Then

$$
B_{j+1}r(y)\ge B_jv(y)\ge v(v(y))>v(y)^{v(y)}\ge y^{u^{[2]}(y)}\ge P_{j+1}p(y).
$$

Thus already one call wins at every positive level. Finally both Self and Feedback beat Square by induction on the counts since $y^y>y^2$ and the original $g_n(y)>y^2$.

## Reversals and replay

With $g(y)=y^n$ the only winning argument for Feedback on the entire tail is $y=n$. Replace the last m in both sources by `((m m) m)`. Now $y=n^{n^n}$ and 53-bit Self beats 54-bit Feedback. Both remain strict.

More strikingly, replace the **seed** (the penultimate m) in both by the same G, keeping $y=n$.

~~~text
True = λu v.u
Neg  = λb u v.b v u
Pred = λn f x.n (λg h.h (g f)) (λu.x) (λu.u)
G    = λy.y Neg True (Pred y) y y
source = λm.m T m G m
~~~

For positive y the exponent is $y-1$ on even y and y on odd y, by Boolean toggling and Church predecessor. It never decreases. Thus $g(y)$ is increasing and at least squaring from 3. At 2 we have $g(2)=2$. Each transformation preserves this fixed point, so both answers are $C_2$. Finite iteration still proves numericality. Zero ignores the seed and $G(C_1)$ reduces to $C_1$. These strict 134- and 135-bit programs have increasing unbounded tails, hence their running records eventually agree with the point values. **Self wins every sufficiently large even input and Feedback every sufficiently large odd one.**

Run `python3 clock553.py` from the repository root. The [checker](../clock553.py) verifies the four archived sources, small rigid-variable reductions, 216 zero and one cases, the two reversals and sample G outputs. The inequalities are mathematical proofs above. The checker does not run astronomical outputs.

Its `compare` also supports common outer counts given by nested numeral trees `Q1 (... (Qk T))`, with seed and final argument separate numeral trees over m. At positive inputs the counts multiply, so read level product minus one. Tree indices are compared by the existing [tree arithmetic](../diagonals.py). At zero each tree becomes either $Z=C_0$ or $I=\lambda z.z$. Application on these two is Boolean implication with I true. All outer trees must give I for the bracket to retain T, otherwise it becomes I. This decides strictness separately from the eventual comparison. Unsupported comparisons return `None`. The alternating seed is a separate example outside the tree recognizer.

## Any prescribed pattern, even above the 41-bit function

The parity example can carry arbitrary information. Let D be a primitive recursive predicate. Use the same two sources and the same closed seed in both, now computing on positive t

$$
g(t)=t^{e(t)},\qquad e(t)=
\begin{cases}
 t-1 & t\ge 3\ \text{and}\ D(t),\\
 t & \text{otherwise}.
\end{cases}
$$

To construct the seed, use the conjunction $t\ge3 \land D(t)$ in place of `y Neg True` above. A primitive recursive description compiles effectively on Church numerals. Use zero, successor and projections, substitute programs for composition, and for recursion use the numeral to iterate a pair carrying the current index and value. The initial pair is $(0,b)$ for the base result b. Each successor updates $(i,v)$ to $(i+1,h(i,v))$ with any remaining parameters fixed. Project the value and turn zero or one into a Boolean by the standard zero test `λn.n (λu.False) True` with branches arranged according to the chosen encoding. This gives a finite β computation on every numeral by induction.

For every positive t, $e(t+1)\ge t\ge e(t)$. These inequalities guarantee strict increase of g on the positive integers regardless of D. The two sources are strict and

$$
\text{Self record at }n > \text{Feedback record at }n
\quad\Longleftrightarrow\quad D(n)
\qquad (n\text{ sufficiently large}).
$$

Both still beat R. On the tail from $n\ge6$ we have $g^{[2]}(t)\ge t^{(n-1)^2}\ge g_n(t)$ where $g_n(t)=t^n$. If $p\le r^{[2]}$ then $R_0p<B_0r$ by $2n^t<n^{t^2}$. The same implication holds at every successor by pairing t transformations (each pair restores the hypothesis) and increasing the count to $t^2$. Apply this to $p=g_n,r=g$. Each of Self and Feedback beats Square with seed g because $g(t)>t^2$ throughout this tail.

**Corollary.** On primitive recursive descriptions D as inputs, deciding whether Self eventually beats Feedback on running records is $\Sigma^0_2$-complete. Membership follows from $\exists N\,\forall t\ge N\,D(t)$. To make the final test primitive recursive uniformly in the description, quantify universally also over time bounds and forbid a rejecting computation by that time. Every valid predicate description terminates. For hardness take any predicate $\exists a\,\forall b\,L(i,a,b)$ with primitive recursive L. At stage t let $a_t$ be the least $a\le t$ passing all tests $b\le t$, or $t+1$ if none passes. Set $D_i(t)$ to $a_t=a_{t+1}$, a primitive recursive test by bounded search. A least true witness eventually stays selected because every smaller candidate eventually fails. Conversely, if the selection stabilizes, its eventual value passes every test. Thus $D_i$ is eventually true exactly for the given predicate.

This is a complexity result about an infinite, effectively parameterized class. The seed can be long. It says nothing about the decidability cost of the finite 45-bit table. It explains why taking maxima alone cannot yield a linear order, even among these everywhere numerical fast functions.
