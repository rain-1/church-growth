# 494. When the result of the function becomes the repetition count

The [46-bit search](489-wild.md) found two ways of using $f(y)$ inside the same program. A call to a function can supply **the starting value** for a stronger calculation. Alternatively it can specify **how many times to strengthen the operation itself**.

~~~text
Readout  h f y = y h f (f y)
Feedback h f y = f y h f y

4832796108   λm.m Readout  m m m
0001010101100000000101011011101100111010101010

4832801613   λm.m Feedback m m m
0001010101100000000101010111010111011010101010
~~~

Both are strict. Give each closed source $C_n=\lambda f x.f^{[n]}x$, fully β-normalize without η and score the index of the resulting numeral. For $n\ge6$ the running records satisfy

$$
F_{\omega^{n-1}}(n)
< R(n)
< \mathrm{Live}(n)
< \mathrm{Readout}(n)
< \mathrm{Feedback}(n)
< F_{\omega^{n-1}}^{[6]}(n)
< F_{\omega^\omega}(n).
$$

Here R is [the 41-bit function](162-transformers.md), Live is [the faster of two adjacent ranks at 45](493-swap.md), and the program labels in the formula denote final indices. The 45-bit [quadratic clock](173-quadratic.md) beats the last displayed bound. These examples show different mechanisms inside the same scale.

## The exact calculation

Freeze $n\ge2$ and let $g_n(x)=x^n$. Use functions g on integers $x\ge n$ which are strictly increasing and at least squaring. For Readout, set
$$
(V_0g)(x)=g^{[n^x+1]}(x),\qquad
(V_{j+1}g)(x)=(V_j^{[x]}g)(g(x)).
$$
For Feedback use
$$
(W_0g)(x)=g^{[n^{g(x)}]}(x),\qquad
(W_{j+1}g)(x)=(W_j^{[g(x)]}g)(x).
$$
Read the answer at $(V_{n-1}g_n)(n)$ or $(W_{n-1}g_n)(n)$ respectively.

Indeed $C_y C_n=C_{n^y}$. With the initial $h=C_n$, Readout makes $n^x$ calls of g starting at $g(x)$. Feedback first computes $g(x)$, making $n^{g(x)}$ calls from x. When h has become a transformer, the leading numeral repeats that transformer on g instead. Its output is again a numerical function. Thus each stage is justified by finite iteration of already established functions on the stated domain. The cases zero and one reduce directly to $C_0$ and $C_1$.

All stages increase their operand and preserve order, by induction. Increasing x increases the argument and never decreases the iteration count. The intermediate functions remain above squaring. Increasing n increases the seed, the initial count and the stage index, so the positive tails are increasing. Zero and one plainly do not overtake them.

## A larger argument beats extra copies

At stage zero Live actually wins, since $x n^x>n^x+1$. **Every later stage reverses the inequality.** Write U for the Live transformation in [note 493](493-swap.md),
$$
(U_0p)(t)=p^{[t n^t]}(t),\qquad
(U_{j+1}p)(t)=(U_j^{[t]}(p^{[t]}))(t).
$$

Fix $x\ge n\ge6$ and a function E on the tail from x that is increasing and at least squaring. Say that p is simulated by r at cost k when
$$
E(p(t))\le r^{[k]}(E(t))\qquad(t\ge x).
$$
All routines here are increasing and at least squaring. The cost is **constant over the entire tail**. This lets us pay for a chain of b calls by kb calls, by induction.

**Lemma.** For $1\le k\le x$, each pair of transformations $U_j,V_j$ turns a simulation of cost k into a strict one of cost one,
$$
E((U_j p)(t))<(V_j r)(E(t)).
$$

At stage zero the left side costs at most $ktn^t$ calls of r from $E(t)$. The right makes $n^{E(t)}+1$ calls. This pays the bill since $n^{t^2-t}>t^2$.

For the successor step, fix t and restrict the simulation to the tail from t. The initial $p^{[t]}$ costs kt calls of r. At each $y\ge t$, **one** application of $V_j$ to r covers them all, since
$$
(V_j r)(E(y))\ge (V_0 r)(E(y))\ge r^{[kt]}(E(y)).
$$
The first inequality holds because the stages of V increase, the second because $kt\le y^2<n^{E(y)}$. So $p^{[t]}$ is simulated at cost one by $V_j r$. Apply the induction hypothesis t times, keeping the very same E. This bounds the left side strictly by
$$
(V_j^{[t+1]}r)(E(t))\le(V_j^{[E(t)]}r)(r(E(t)))=(V_{j+1}r)(E(t)).
$$
The larger argument funds the extra transformation at every depth.

Now choose $E=g$. At the outermost comparison $g^{[x]}$ is simulated by g at cost x, by commutation of powers of g. Apply the lemma x times. For **every** $j\ge0$,
$$
g((U_{j+1}g)(x))<(V_j^{[x]}g)(g(x))=(V_{j+1}g)(x).
$$
This last step uses exactly x transformations on each side. In particular with $x=n$ and $g(y)=y^n$, Readout beats even the **nth power** of Live. The same proof applies to any common stage count of at least two.

## Which feedback is stronger?

Readout beats R. The base has an extra call, and later stages finish at the greater argument $g(x)$. For the other comparisons fix a common g. Feedback beats both Readout and Live at stage zero since $n^{g(x)}>xn^x$ for $x\ge n\ge2$. Every $W_j g$ dominates more than two calls to g, and in fact dominates $g^{[x]}$ evaluated at x. This holds at zero and the later stages only increase it.

The budget $g(x)\ge x+1$ lets us spend one extra transformation on either side of the x transformations used by the rivals.

* To beat Live, spend it **first**. For every $y\ge x$, $(W_jg)(y)>g^{[x]}(y)$. The next x transformations therefore start with more than Live's seed and beat its x updates by induction on the restricted tail.
* To beat Readout, spend it **last**. Put $q=W_j^{[x]}g$. Then $(W_jq)(x)>q(q(x))\ge q(g(x))$. By induction the last term is at least $(V_j^{[x]}g)(g(x))$.

Any further transformations are improvements. Both comparisons hold on the entire tail and hence at the requested input and level.

## Why this still fits below the next degree

Use $D_0h(x)=h^{[x]}(x)$ and $D_{j+1}h(x)=(D_j^{[x]}h)(x)$. As in [the three-call proof](493-swap.md), suppose $g\le h^{[3]}$ on a tail starting at $u\ge n\ge6$, with h increasing and at least $F_5$. Then
$$
W_j g<(D_j h)^{[3]}.
$$

At zero let $t=h^{[3]}(x)$. Since $h(t)>3n^t$ and $x\ge6$, the second call of $D_0 h$ alone buys more than $3n^{g(x)}$ calls. At a successor let $w=D_{j+1}h$ and $v=D_j^{[g(x)]}h$. Iterating the inductive estimate $g(x)$ times gives the bound $v^{[3]}(x)$. The first call of w gives $z>g(x)+2$, since even $D_0h(x)>h^{[3]}(x)+2$. Thus the second call gives $w(z)>v(x)$ and the third has enough levels left to apply $D_j v$ at that larger argument. This pays for all three v calls by $D_j v\ge D_0v$.

Finally start at $h=F_5$ and remove the finite offset just as in [note 493](493-swap.md). This gives the six-call bound. In particular a repetition count chosen by the current function can make an enormous difference without adding a full degree to the hierarchy.

## Checks and scope

Run `python3 wild_swap.py`. The [checker](../wild_swap.py) tests source ranks and both boundary inputs. With the transformer held as a fresh variable and $f=C_2$, it checks that y copies are built and read at $y^2$ in one case, and $y^2$ copies built and read at y in the other. The growth comparisons are mathematical arguments, without a Lean verification. No ranking of all programs at either size follows.
