# 653. A one-binder answer doubles the Ackermann row

In [the numerical race](275-partial.md) two 29-bit programs P and H trade
first place forever. Now measure **every** full β-normal form in unshared
BLC bits, without η, pointwise at input $C_n=\lambda f z.f^{[n]}z$.
Write $s_A(n)=|\mathrm{NF}_\beta(A\,C_n)|$. At 29 bits the
[right-rank construction](19-ranks.md) I gives a larger answer than both
at every $n\ge24$. From input one on it has just one leading binder.
It missed the numerical race entirely on that tail.

Here is the quantitative result. Write brackets for iteration and use
[our hierarchy](167-landmarks.md), $F_0(x)=x+1$,
$F_{j+1}(x)=F_j^{[x]}(x)$, $F_\omega(x)=F_x(x)$. Suppress argument n
on all six **sizes** below. For every $n\ge24$,

$$
\begin{aligned}
F_\omega(n)&<s_Q<F_{n+1}(n)<s_D<s_H<F_\omega(n+1)\\
           &<s_L<s_P<F_{n+2}(n)<F_\omega(2n+1)\\
           &<s_I<F_{2n+2}(n)<F_\omega(2n+2).
\end{aligned}
$$

The distinction between $F_{n+1}(n)$ and $F_\omega(n+1)=F_{n+1}(n+1)$
matters. The two numerical diagonals D and H fit in that narrow interval.
The largest answer here effectively doubles the finite row index. Its
two interacting ranks **add**.

There is also a direct way to read this result without choosing any
external benchmark. Relative to the numerical leader H, for $n\ge25$,

$$
\begin{aligned}
s_H(n-1)&<s_Q(n)<s_D(n)<s_H(n),\\
s_H(n)&<s_L(n)<s_P(n)<s_D(n+1)<s_H(n+1),\\
s_H(2n)&<s_I(n)<s_D(2n+1)<s_H(2n+1).
\end{aligned}
$$

For instance H at $2n$ lies below $F_\omega(2n+1)$, while D at $2n+1$
lies above $F_{2n+2}(2n+1)$. The one-binder answer falls precisely
between those two inputs. In particular I stays below
$F_\omega^{[2]}(n)$ even as it beats either numerical diagonal at
**twice** the input.

Use $R\,x\,y=y\,x$, $G\,x\,y=y\,x\,y$, $V\,t\,a=a\,t\,a\,a$,
and associate applications to the left. All six normalize everywhere.

| Name | Program | BLC, 29 bits |
|---|---|---|
| I | $\lambda m.m\,(\lambda x.x\,(\lambda y.y\,x\,y))\,m$ | `00010110000110000101101101010` |
| P | $\lambda m.m\,(m\,R\,m)\,m$ | `00010110010110000001101101010` |
| L | $\lambda m.m\,(\lambda x.x\,x\,(\lambda y.y\,x))\,m$ | `00010110000101101000011011010` |
| H | $(\lambda b.b\,b)\,V$ | `01000110100000010101101101010` |
| D | $\lambda m.m\,G\,m\,m$ | `00010101100000010110110101010` |
| Q | $\lambda m.m\,R\,m\,m\,m$ | `00010101011000000110110101010` |

**Scope.** These are exactly the ones that eventually beat $F_\omega(n)$
among the last twelve special rows in [report 276](276-budget.md)
together with all the indirect three-leaf variants from
[report 281](281-six.md). This note proves that comparison, including the
sizes at nonnumerical outcomes. The `absent` column of the earlier
numerical audit does not give a size ceiling. The [separate census](652-size.md) proves these are the first six among **all** eligible sources.

## Reference rows

Freeze $n\ge24$ and set $M=C_n$. The exact numerical laws from
[281](281-six.md) and [277](277-feedback.md) are

$$
\begin{aligned}
g_0(x)=h_0(x)&=x^n,\\
g_{i+1}(x)&=g_i^{[x]}(x),&
h_{i+1}(x)&=x^{h_i^{[x]}(x)},\\
s_D(n)&=5g_n(n)+6,&
s_H(n)&=5h_n(n)+6.
\end{aligned}
$$

Indeed $C_x\,U\,C_x=U^{[x]}C_x$ and an extra application of the
resulting numeral to $C_x$ exponentiates x. Also $V\,V\,M=M\,V\,M\,M$.
This explains the two updates and why $s_H>s_D$. Both families increase
with argument and row on $x\ge n$, and $h_i\ge g_i\ge F_{i+1}$ there
by $x^n\ge2x$ and induction.

We will use two upper estimates on that interval,

$$
 h_i(x)\le F_{i+1}^{[6]}(x)\quad(i\ge1),\qquad
 F_{i+1}(8x)\ge8\,x^{h_i(x)}\quad(i\ge2).
$$

For the first, $h_1(x)=x^{x^{n^x}}$ is at most three iterations of
$u\mapsto u^u$ from x. Each costs at most two $F_2$ calls since
$F_2(u)=u\,2^u$. If the bound holds at i, then $6x+2$ calls of
$F_{i+1}$ cover $h_{i+1}(x)$, including its final exponentiation.
Two $F_{i+2}$ calls suffice. For the second estimate, $6x+2$ calls
of $F_i$ cover $h_i(x)$, two more cover the extra power, and one
more covers the factor eight. These fit in $8x$ calls.

Now $F_n^{[n+1]}(n)$ pays one call to get above $8n$ and n more
to simulate the n applications of $h_{n-1}$, retaining a factor eight.
On the final call the second estimate even pays the last exponent
with base at least n. Thus $s_H<8h_n(n)\le F_n^{[n+1]}(n)<F_\omega(n+1)$.

## I. Reading the rank proof as an exact algorithm

Set $U_0=M$, $B_u=\lambda y.y\,u\,y$, $U_{i+1}=U_i\,B_{U_i}$.
The answer is $U_n$. Let $(0,y)$ denote $C_y$ and $(a,y)$ for $a>0$
denote the composition power $B_{U_{a-1}}^{[y]}$, with $y>0$.
Write $U_i=(i,p_i)$ up to β-conversion.

The key is that applying one value to another keeps the **right**
rank and its underlying base. For a numeral on the left this follows
from exponentiation at rank zero and multiplication of multiplicities
at positive rank. For a single positive operator the calculation is

$$
 B_{U_{a-1}}\,Y=(Y\,U_{a-1})\,Y .
$$

If Y has rank b, both calls on the right involve rank sum $a+b-1$.
The inner result has rank $a-1$, the outer result rank b. Induct on
the sum, repeating the single action as often as needed. This is
[the normalization proof of 19](19-ranks.md). Every value has a
normal form since a single B preserves a neutral head and the embedded
argument is lower rank. In particular every positive power at positive
rank has **one** leading lambda. At zero the program returns $C_0$.

Keep the counts that the normalization proof discarded. Write
$A_{a,b}(y)$ for the resulting count when **one** $B_{U_{a-1}}$
acts on $(b,y)$. For $a\ge1$ the preceding calculation gives

$$
\begin{aligned}
 A_{1,0}(y)&=y^{n^y}=g_1(y),\\
 A_{a,0}(y)&=A_{a-1,0}^{[p_{a-1}y]}(y) &&(a>1),\\
 A_{1,b}(y)&=y\,A_{b,0}^{[y]}(n) &&(b>0),\\
 A_{a,b}(y)&=A_{a-1,b}^{[A_{b,a-1}^{[y]}(p_{a-1})]}(y)
                                      &&(a>1,\ b>0),\\
 p_0&=p_1=n,\qquad
 p_i=A_{i-1,i}^{[p_{i-1}]}(1) &&(i\ge2).
\end{aligned}
$$

For example, in the third line $Y\,M$ is a numeral. It scales the
multiplicity of Y by its index. In the fourth line the inner power
has positive rank. Its **new** multiplicity becomes the number of
outer calls. All parameters $p_{a-1}$ needed to compute $p_i$ are
already available since neither rank ever exceeds i.

For $S_i=|U_i|$ after normalization one gets exactly

$$
 S_0=5n+6,\qquad
 S_i=(S_{i-1}+6)2^{p_i}-S_{i-1}-2,\qquad s_I(n)=S_n .
$$

In fact at a fresh variable of size two under one binder, each step
replaces a neutral of size w by one of size $2w+S_{i-1}+4$. Finally
add two bits for the binder. This duplication accounts for a single
exponential in a count that is already enormous.

### Why the ranks add

On rank zero use $y\ge n$, on positive rank $y\ge1$. Each action
strictly increases its count on these domains. This follows immediately
by induction on the sum in the four equations, since the multiplier
in the third line is at least n. Thus $p_i>p_{i-1}$ for $i\ge2$.
Also $A_{a,0}(y)\ge g_a(y)$ by induction.

For $a,b\ge1$, $x\ge n$, and $y\ge2x$, we claim

$$
 A_{a,b}(y)\ge2g_{a+b}(x).
$$

At $a=1$, the first x of the y calls of $A_{b,0}$ from n reach at
least x. The next x reach $g_{b+1}(x)$, and the multiplier y pays for
the factor two. At larger a, the inner loop produces at least y as
the outer count. Use x of the outer calls with the preceding a-row
estimate. This proves the claim without any loss of levels.

The first call from 1 gives at least $A_{1,i}(1)=A_{i,0}(n)>4n+2$,
since the fourth line always takes at least one increasing step.
Consequently $p_2>4n+2$. For $i\ge3$, spend the first call from 1
and then $2n+1$ more calls. Start the estimate at $x=2n+1$. Thus

$$
 p_i\ge2 g_{2i-1}^{[2n+1]}(2n+1)=2 g_{2i}(2n+1).
$$

Since $S_n>p_n$ and $g_{2n}\ge F_{2n+1}$, this proves
$s_I>F_\omega(2n+1)$.

### An upper bound within one finite row

Fix i. For $a,b\le i$, $a>0$, any allowed $y\le z$ with
$z\ge p_{i-1}$, we have

$$
 A_{a,b}(y)\le g_{a+b}^{[4]}(z).
$$

To see this induct on $a+b$. The elementary budget used throughout
is that two $g_{r+1}$ calls from z cover $4z^2$ calls of $g_r$,
since $z+g_{r+1}(z)\ge4z^2$.

* At $(1,0)$ use equality with $g_1$. For larger a at $b=0$ at most
  $z^2$ actions of the preceding row suffice, each costing four calls.
* At $a=1$, positive b, the inner loop costs at most $4z$ calls of
  $g_b$. Two $g_{b+1}$ calls suffice, and one more covers multiplication
  by y.
* Otherwise put $r=a+b-1$. The inner loop starts at $p_{a-1}\le z$.
  It costs at most $4z$ calls of $g_r$. Bound its result by
  $u=g_{r+1}^{[2]}(z)$. The outer loop starts below u and costs
  at most $4u$ further calls of $g_r$ from u. Another two $g_{r+1}$
  calls suffice.

Taking $p_{i-1}$ calls with $(a,b)=(i-1,i)$ now costs at most
$4p_{i-1}$ calls of $g_{2i-1}$ from $p_{i-1}$.
It follows that $p_i\le g_{2i}^{[2]}(p_{i-1})\le g_{2i}^{[3]}(n)$
for $i\ge2$, by induction from $p_1=n$. In the second inequality
$g_{2i-2}^{[3]}(n)\le g_{2i}(n)$ absorbs the previous bound.
Likewise $S_i\le g_{2i}^{[4]}(n)$ for $i\ge1$. Indeed with
$u=g_{2i}^{[3]}(n)$ we have $S_{i-1}\le u$ by the same absorption,
including $S_0=5n+6$. So $S_i\le(u+6)2^u<g_{2i}(u)$.
Finally $g_{2n}^{[4]}(n)\le F_{2n+1}^{[24]}(n)\le F_{2n+2}(n)$
by the reference bound. This proves the claimed upper end.

## A comparison algorithm for arbitrarily large clocks

The proof for I also works when the number of steps differs from
the seed. Take any nonempty application tree T whose leaves are m.
Write $T(C_n)=C_{q(n)}$ for positive n, using the rule that combining
indices a and b gives $b^a$. Then $q(n)\ge n$. Define

$$
 I_T=\lambda m.T(m)\,(\lambda x.x\,(\lambda y.y\,x\,y))\,m.
$$

With r leaves it costs $25+4r$ bits. At zero the tree yields either
$C_0$ or identity, respectively giving $C_0$ or identity for the whole
program. For positive n it returns $U_{q(n)}$. In particular the
33-bit instance `000101011010000110000101101101010` uses $q(n)=n^n$.

For **any** $i\ge n\ge24$ the same argument gives

$$
 F_\omega(2i+1)<S_i<F_{2i+2}(n)<F_\omega(2i+2).
$$

For the lower bound note that $A_{1,i}(1)\ge F_{i+1}(n)>4i+2$.
Indeed each increase of finite row at least doubles the value at n.
Thus $p_{i-1}>4(i-1)+2$ by its own first call. Spend one call
to reach $2(2i+1)$ and another $2i+1$ to simulate the diagonal.
For the upper bound $S_i<g_{2i}^{[4]}(n)$ still fits within 24 calls
of $F_{2i+1}$. These intervals are disjoint for different i at fixed n.
Consequently eventual comparison of two such programs, including ties,
is exactly eventual comparison of their clocks. `compare_right` reuses
the [hereditary base comparison of report 42](42-tree-clocks.md).

There is an interesting equal-cost comparison. Report 42 uses the
same tree in $(\lambda x.x\,x)(\lambda t a.T(a)\,t\,a\,a)$. Its
numerical output on the positive tail has index $v_{q(n)}(n)$ for
$v_0(x)=x^n$ and $v_{i+1}(x)=x^{v_i^{[q(x)]}(x)}$. **Every** $I_T$
eventually beats its corresponding numerical construction in size.

In detail, for fixed T we have $q(x)\le F_2^{[c]}(x)$ with $c=2r$,
paying two calls per exponentiation. Thus
$v_1(x)=x^{x^{n^{q(x)}}}\le F_2^{[c+6]}(x)$ on $x\ge n$.
For all sufficiently large n and all such x,

$$
 (c+6)q(x)+2 \le F_3(x),
$$

since one additional $F_2$ call absorbs the constant factor and
$x\ge c+1$. Therefore $v_i(x)\le F_{i+1}^{[2]}(x)$ for all $i\ge2$.
Indeed in going from row $i-1$ to row i, the left side bounds the
number of $F_i$ calls needed, and two $F_{i+1}$ calls supply at
least that many. The output costs $5v_{q(n)}(n)+6<F_{q(n)+2}(n)$,
below the lower end of the interval for $I_T$. This family comparison
makes no optimality claim at larger budgets.

## P and Q. A missing numeral can still be huge

Write $X_0=M,\ X_{i+1}=R\,X_i$. Then $P\,M=X_n^{[n]}M$ and
$Q\,M=X_{n-1}^{[n]}M$. Here a state of height zero and weight w
represents $C_w$. At height $j>0$ it represents $X_j^{[w]}$.
The latter normalizes to a lambda supplying its variable w copies of
$X_{j-1}$. Each positive level adds six bits to $|X_j|$, starting
with $|M|=5n+6$. The exact state size is therefore

$$
 \sigma(0,w)=5w+6,\qquad
 \sigma(j,w)=4+w(5n+6j+2)\quad(j>0).
$$

In our range $w\ge n,\ j\le n$, these sizes lie between w and $12nw$.
For a single action with $i>0$ the equations from [280](280-exchange.md)
are

$$
\begin{aligned}
 X_1 C_w&=C_{n^w},\qquad X_i C_w=X_{i-1}^{[w]}\quad(i>1),\\
 X_i(X_j^{[w]})&=X_j^{[w-1]}(X_j X_{i-1})\quad(j>0).
\end{aligned}
$$

Cancel two reversals at a time in the final parenthesis. The result
has height $d=\max(i-1-j,j-i,0)$ and weight n if positive, $n^n$
at height zero. The [block induction](51-depth.md) gives termination
and keeps the result below the maximum of the two heights when
the operator is positive. In particular every outer action here acts
on a lower operand.

For the upper bound we use the lower-operand estimate of
[280](280-exchange.md), namely weight at most $h_i(w)$. Briefly,
simultaneously bound a general action of maximum height i by
$h_{i+1}(w)$. For $0<j<i$ with $d<j$, the $w-1$ remaining actions of row j
on lower states cost at most $w-1$ calls of $h_{i-1}$, with one extra
to cover $n^n$. If $d\ge j$, then $j\le d\le i-2$, so use the general
bound at $i-2$. In the opposite orientation the operand has height i.
Cancellation leaves a lower state and one uses the lower-operand bound
just proved for row i. Numerical operands follow directly.

The lower estimate we use from [280](280-exchange.md) is a pair of
consecutive actions starting at a numeral. Put $K=8n$. For
$2\le i\le n$, $x\ge n$, and $w\ge Kx$, the weight of $X_i^{[2]} C_w$
is at least $K h_i(x)$. The reason the pair is so effective is the
identity $X_i^{[2]} C_w=X_{i-1}^{[w-1]} C_{n^n}$. No single step
decreases weight and any step on a positive block reaches at least
$n^w$ from w. These quantitative lemmas use no hypothesis about the
final shape.

What changes from 280 is the return calculation. The
[checker](../exchange653.py) verifies the following **initial**
return times, at every $n\ge24$.

| n mod 6 | P, first five returns to height 0 | Q, first return |
|---|---|---:|
| 0 | 3, 6, 9, 12, 15 | 3 |
| 1, 3, 5 | 2, 4, 6, 8, 10 | 2 |
| 2 | 4, 8, 12, 16, 20 | 5 |
| 4 | 2, 4, 6, 8, 10 | 3 |

This is a finite induction check on twelve entire progressions
$n=n_0+12t$ for $24\le n_0<36$. It uses the
[moving-height equations](203-reversal.md) and
[six-append lemma](204-reset.md) exactly as in 280. Heights translate
in steps of three, or six for $n_0=32$. Counts below 12 are exact,
larger counts retain residue modulo 12. The special large count at
$n_0=32$ has the stronger bound in 204. All assertions used to predict
the displayed returns are unfolded and checked by `Reversals.verify`.
The proof only needs heights at most n. We infer no perpetual
periodicity from the displayed prefix.

After two actions weight is at least $n^n\ge Kn$. The next pair
starting at a numeral therefore proves $s_Q\ge K h_{n-1}(n)>F_n(n)$.
For P use all five disjoint pairs, ending by action 22. This gives
$s_P\ge K h_n^{[5]}(n)$. These statements hold **even when the last
state has positive height**.

For both programs the first action and the one immediately after
the first return leave weight unchanged. With $i=n$ for P and
$i=n-1$ for Q, weight w is at most $h_i^{[n-2]}(n)$. Of n calls of
$F_{i+1}$ from n, spend the first to reach $8n$, the next $n-2$ to
reach $8w$ by the reference estimate, and the last to exceed $12nw$.
Thus $s_Q<F_{n+1}(n)$ and $s_P<F_{n+2}(n)$.

## L. The lists fall between H and P

Take $Y_0=M,\ Y_{i+1}=Y_i\,Y_i\,(R\,Y_i)$. The program returns $Y_n$.
Write $Y_i Y_i=C_{k_i}$ and $C_z Y_i Y_i=C_{f_i(z)}$ for
$z\ge2$ of the same parity as n. The [list proof](276-budget.md)
gives the following exact recurrences, with $T(x)=n^x$,

$$
\begin{aligned}
 k_0&=n^n,& f_0(z)&=T^{[2]}(z),\\
 k_{i+1}&=f_i^{[k_i-1]}(k_i),&
 f_{i+1}(z)&=f_i^{[k_i(z+1)/2-1]}(k_i).
\end{aligned}
$$

Indeed $Y_{i+1}$ appends $k_i$ copies of $Y_i$ to its argument.
Its self-pair gives a left-associated chain of $2k_i$ copies of $Y_i$.
The first pair returns $C_{k_i}$ and each subsequent pair invokes
$f_i$. Another $z-1$ appender actions add $k_i(z-1)$ copies, always
even. The formulas preserve parity by induction. This also proves
normalization. A fresh variable simply accumulates arguments, so
the exact sizes are

$$
 b_0=5n+6,\qquad b_{i+1}=4+k_i(b_i+2),\qquad s_L=b_n .
$$

At zero the result is $C_0$ and at one the single step is an appender
of one copy of $C_1$.

For $i\ge1$ and admissible $z\ge n$ we claim $f_i(z)\ge h_{i+1}(z)$.
First $h_1(u)\le T^{[5]}(u)$ on $u\ge n$, because $u^u\le T^{[2]}(u)$,
one T call covers $n^u$ and two pairs cover the two further
exponentiations. Thus $h_2(z)\le T^{[5z+2]}(z)$. The formula for
$f_1(z)$ affords $k_0(z+1)-2$ T calls from $k_0$. Spend z to reach
at least z and then $5z+2$ more. For the inductive step, spend z
calls of $f_i$ to reach at least z, then z to reach at least
$u=h_{i+1}^{[z]}(z)$. One further call gives at least
$h_{i+1}(u)\ge u^u\ge z^u$. All $2z+1$ calls fit since $k_i\ge n$.
The actual arguments preserve the required parity. Comparison arguments
need no parity constraint. In particular with $k=k_{n-2}>n+2$,

$$
 s_L>k_{n-1}=f_{n-2}^{[k-1]}(k)
 \ge F_n^{[n+1]}(n+1)=F_\omega(n+1).
$$

For the upper estimate, $f_i(z)\le g_{i+1}^{[2]}(z)$ whenever z is
admissible and $z\ge k_i$. At zero use $n^{n^z}\le z^{n^z}=g_1(z)$.
At the next row $z\ge k_{i+1}\ge k_i$, so each iteration from $k_i$
can use this estimate. In total at most $k_i(z+1)$ calls of $g_{i+1}$
from z suffice, covered by two $g_{i+2}$ calls. Similarly
$k_{i+1}\le g_{i+2}^{[2]}(k_i)$, so $k_i\le g_{i+1}^{[3]}(n)$ by
induction. Here the previous three calls fit inside one call at the
next level. Also $b_i\le k_i$ by induction since
$f_i(k_i)\ge k_i^3>4+k_i(k_i+2)$, from the explicit base or the
lower bound. Hence

$$
 s_L\le4+k_{n-1}(k_{n-1}+2)
 <g_n^{[4]}(n)<s_P .
$$

## The remaining special cases

These details close a potential loophole. Failure to return a numeral
cannot by itself bound size.

* In the six direct three-leaf programs $m\,(\lambda x y.E)\,m\,m$,
  D is the update $(y\,x)\,y$. Three others have primitive recursive
  numerical laws by [281](281-six.md), hence size five times their
  index plus six. For $E=y\,(y\,x)$ and $(y\,y)\,x$ the answer at
  $n\ge2$ is a composition power of the preceding level $X_{n-1}$ of
  count $p=n^2$ or $n^n$, respectively. Here $X_0=M$ and
  $X_{i+1}=\lambda y.E[X_i/x]$. Thus $|X_i|=5n+6+10i$.
  Each repetition on a neutral of size w gives size
  $d(w)=2w+4+|X_{n-2}|$. The output size is $2+d^{[p]}(2)$.
* Among the indirect programs $m\,(\lambda x.x\,(\lambda y.E))\,m$,
  I was analyzed above. Four others have domain $\{0,1\}$ by
  [20](20-persistence.md). For $y\,(y\,x)$, [281](281-six.md)
  gives a primitive recursive restart
  $r(s)=(z\mapsto s^{z^2})^{[2s^3+3s-2]}(s)$. At $n\ge2$ put
  $s=r^{[\lfloor n/2\rfloor]}(n)$. On evens the size is $5s+6$,
  on odds $2+d^{[s]}(2)$ with $d(w)=2w+4+(5s+6)$. Indeed the
  last odd step is the power of $\lambda y.y\,(y\,C_s)$.
* For the probe `00011001011000000111001101010` the program returns
  $M\,X_n$ with $X_0=M$ and $X_{i+1}\,b=X_i\,(b\,b)$.
  Write $J\,b=b\,b$. On a fresh variable f, $X_n f$ is the power of
  the neutral $A_1=J^{[n]}f$ of count n. More generally, if
  $T_i=X_n^{[i]}f$ is the power of $A_i$ of count n, then
  $T_i T_i=A_i^{[n]} T_i$ is neutral. Consequently
  $A_{i+1}=J^{[n-1]}(A_i^{[n]} T_i)$ is neutral and $T_{i+1}$ is
  its power of count n. This works at $n\ge1$.
  Let $a_i(d),t_i(d)$ measure the two terms with d extra binders
  between f and the occurrence being normalized, and set
  $\delta(w)=2w+2$. Then

$$
\begin{aligned}
 a_1(d)&=\delta^{[n]}(d+2),\\
 t_i(d)&=4+n(2+a_i(d+1)),\\
 a_{i+1}(d)&=\delta^{[n-1]}(t_i(d)+n(2+a_i(d))),\\
 s_{\rm probe}(n)&=2+t_n(0).
\end{aligned}
$$

Only $0\le d\le n$ is needed. The shift by one is essential to
charge the correct de Bruijn indices. These are all primitive recursive
size laws, eventually below $F_\omega(n)$ by the finite-level
domination argument of [281](281-six.md).

## Replay and limits

~~~sh
python3 exchange653.py
python3 -m unittest test_exchange653
~~~

[The script](../exchange653.py) checks source trees and all moving
return proofs. It also computes exact low bits of the enormous size
of I by clipping counts at the requested bit width. This is safe
because the counted loops increase by at least one per iteration
until saturation, and $2^p$ vanishes modulo $2^k$ once $p\ge k$.
For example $s_I(2)$ ends in the 16-bit word for 65464. Its first
level has size 70 and $p_2\ge16$, so the second level ends in
$-70-2\bmod 65536$. The [tests](../test_exchange653.py) include
literal β-normalization of small instances and a rank-one collision
with a 1,441,774-bit output. The inequalities and recurrences above
are mathematical proofs with the indicated finite induction checks.
There is no Lean verification here.
