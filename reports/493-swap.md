# 493. Two consecutive ranks, two different kinds of growth

The [exhaustive screen](489-wild.md) selected these **consecutive** 45-bit programs. Both are strict. Both passed the same test for iteration of a transformation acting on functions. One interchange inside that iteration changes the growth class completely.

~~~text
2578386727   000101010110000000010101101110011011010101010
2578386728   000101010110000000010101101110011101010101010

Live   h f y = y h (y f) y
Frozen h f y = y h (f y) y

P m = m Live   m m m
Q m = m Frozen m m m
~~~

Give each program the free input $C_n=\lambda f x.f^{[n]}x$, where brackets denote iteration. Use full normal-order β reduction without η. Write p and q for the literal output indices. They exist at every input and increase on a tail.

* **Frozen** has an exact tower height estimate. Write $\tau_d(n)$ for a right-associated tower of d copies of n. For $n\ge3$ let $d=2+1+n+\cdots+n^{n-1}$. Then
$$
\tau_d(n) < q(n) < \tau_{d+1}(n).
$$
This is primitive recursive. Nevertheless $q(2)=2^{2^{262144}}$.
* **Live** eventually beats every fixed polynomial row in ω and even beats [the 41-bit R](162-transformers.md). With $L_j=F_{\omega^j}$ in [our convention](167-landmarks.md), at $n\ge6$,
$$
L_{n-1}(n)<r(n)<p(n)<L_{n-1}^{[6]}(n)<F_{\omega^\omega}(n).
$$

At input ten, the slower answer is already between towers of **1,111,111,113** and **1,111,111,114** tens. There is little hope of discovering this distinction by printing initial outputs.

## What the exchange does

Fix $n\ge2$ and let g be a routine on numeral indices at least n. Give it $C_y$.

* $C_y\,g$ still accepts an argument z. It runs g **y times** from z.
* $g\,C_y$ has already chosen the value g(y). As a routine on a fresh numeral z, the result acts as $z\mapsto z^{g(y)}$.

The second expression still typechecks as a numerical function. But the only information about g that survives is one integer.

Both sources start with $g_n(y)=y^n$. The first transformation in each source takes $h=C_n$, so $C_y\,h$ supplies $n^y$ iterations. Each subsequent transformation repeats the previous transformation y times. After $n-1$ such subsequent stages apply the result to $g_n$ and read at n. These are finite iterations on the declared domains. At zero the initial iterator discards the step and gives $C_0$ after the remaining arguments. At one both bodies give $C_1$ by β.

## Frozen becomes a word in two operations

At fixed y let $E(v)=y^v$ and $B(v)=y^{v^{n^y}}$. The first stage on g gives $B(g(y))$, since $n^y$ successive raisings to power $g(y)$ multiply the exponents. If stage j acts pointwise by $\phi_j$, then the next stage begins with the function $z\mapsto z^{g(y)}$. At y its value is $E(g(y))$. Hence
$$
\phi_0=B,\qquad \phi_{j+1}=\phi_j^{[y]}\circ E,\qquad
q(n)=\phi_{n-1}(n^n)\quad(y=n).
$$
The crucial fact is that all recursive queries are at the **same y**. Expanding one more level prepends one E to the execution order and repeats the previous word y times. Thus the word at the final level has length $l=1+n+\cdots+n^{n-1}$. At two it performs E, B, B on four, producing sixteen, $2^{65536}$ and the stated answer.

Each letter costs at least one E, strictly more for B. To show that the extra costs together fit into **one** further E, put $k=n^n$ and $D(v)=2k v^k$. For $v\ge n\ge3$,
$$
D(E(v))\le D(B(v))=2k\,n^{k v^k}<n^{2k v^k}=E(D(v)).
$$
The first operation is E, on $n^n$, so it gives $w=E^{[2]}(n)$. Now
$$
\log_n D(w)=\log_n(2k)+k^2<n^{3n}<n^{n^n}=w.
$$
Thus $D(w)<E^{[3]}(n)$. Charge the remaining $l-1$ letters one E each on this enlarged argument. From below the answer exceeds $E^{[l+1]}(n)$ and from above it is less than $E^{[l+2]}(n)$. These towers have heights $l+2$ and $l+3$ respectively. This proves the claimed adjacent window.

## Live keeps the function

For the other program put
$$
(U_0g)(x)=g^{[x n^x]}(x),\qquad
(U_{j+1}g)(x)=(U_j^{[x]}(g^{[x]}))(x).
$$
The extra x in the first equation comes from making x copies of g before the $n^x$ calls. In the second equation those copies are the **new function** supplied to the transformation. Thus $p(n)=(U_{n-1}g_n)(n)$. These operations preserve pointwise comparison on increasing functions above successor, increase their operand and are increasing in x. Compared with [R](162-transformers.md), the first stage makes strictly more calls, and at every later stage the starting function is strictly larger. This proves the lower estimate. Increasing n increases both the seed and the available stages in both programs, so the results also bound the eventual running records.

### A uniform upper estimate

Write $s(x)=x+1$, $D_0h(x)=h^{[x]}(x)$ and $D_{j+1}h(x)=(D_j^{[x]}h)(x)$. Thus $L_j=D_js$. Use the increasing operators and inequalities of [note 167](167-landmarks.md), in particular $D_j h\ge D_0 h$.

On any tail starting at $u\ge n\ge6$, if $g\le h^{[3]}$ and h is increasing above or equal to $F_5$, then
$$
U_j g < (D_j h)^{[3]}.
$$

At zero, two calls of $D_0 h$ from x buy $x+h^{[x]}(x)>3xn^x$ calls of h. For the successor, fix x, and work throughout on arguments $y\ge x$. The new seed $g^{[x]}$ costs at most $3x$ calls to h, covered by two calls of $D_j h$. Apply the inductive estimate x times to the pair of seeds $g^{[x]},D_j h$. The bound at x is $v^{[3]}(x)$ for $v=D_j^{[x+1]}h$.

Let $w=D_{j+1}h$. Its first call gives $z=w(x)>x+2$. Its second gives $w(z)>v(x)$ since z pays for more than $x+1$ transformations. At $t=w(z)$ the third call has enough transformations to give at least $(D_jv)(t)\ge v^{[t]}(t)>v^{[3]}(x)$. This proves the estimate uniformly in j. The extra seed cost has been absorbed without changing the level.

Finally $g_n\le F_5$ on this tail. For $j\ge2$ we have $D_j F_5<L_j^{[2]}$ there. Indeed $F_5\le D_{j-1}s$, so $D_j F_5(x)\le(D_{j-1}^{[x+1]}s)(x)$, and the second call of $L_j$ starts above $x+1$. The three-call bound now gives six calls of $L_j$. At $j=n-1$ even the second transformation in $D_{j+1}s(n)$ already buys n calls to $L_j$, with further transformations left. This proves the strict upper estimate.

## Automatic recognition

Replace the leading iterator by $Q_1(Q_2(\cdots(Q_d\,\mathrm{step})\cdots))$ applied to the same three copies of m, with each Q a nonempty application tree of m. The [recognizer](../wild_swap.py) returns the two cases for this entire grammar. On the positive tail the product a of the Q indices replaces n **only in the number of stages**. Thus replace $n-1$ by $a-1$ in the two proofs and use $l=(n^a-1)/(n-1)$. The upper comparison for Live now ends at $L_a(n)$. This still gives a primitive recursive versus variable-degree separation. At zero each Q gives $C_0$ or I. The bracket returns I or the step itself, and either one on three zeroes gives zero. At one the old calculation applies.

Run `python3 wild_swap.py`. It checks the source ranks, the zero and one boundaries, the first transformation with an opaque routine, and the tower length calculation. The proofs at arbitrary inputs are mathematical arguments. Neither being adjacent in the enumeration nor having a high inferred type predicts growth by itself. Neither source is claimed to be a global record.
