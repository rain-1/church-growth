# 232. Self-application can cancel a whole level

Rows refer to the [42-bit frontier](../results/42/frontier.csv).
[The prover](../diagonal42.py) asks whether application to **every**
$M=C_n=\lambda f x.f^{[n]}x$ has a literal Church numeral as full β-normal
form, up to renaming. Brackets mean iteration by composition. No η-rule
is used. A negative answer need only exhibit one bad input.

For positive results the checker first recognizes a theorem below on the
original expression or its β-simplification, then separately checks inputs
zero and one on the original program with `negative42.observe`. Both
must yield an actual numeral. For the rest assume $n\ge2$.
Write $I x=x$, $K x y=x$, $D x=x x$. A homogeneous application tree on
$M$ always gives a numeral of index at least two by $C_u C_v=C_{v^u}$.
Such trees also give iteration counts. Nesting iterators around a step
multiplies the counts, so multiset containment of factors proves the
inequalities used below. Write $N$ for a positive numeral.

## Row 34. A probe that changes its meaning on alternate levels

Set $t(b)=b(K b)$, $X_0=A$ a homogeneous numeral and
$X_{i+1}b=t(b)X_i$. Row 34 returns $D^{[n]} X_n$ with $A=M$.
Every positive level fixes numerical arguments since $t(N)=K N$.
For $Y=X_i^{[p]}$, $p\ge1$, observe

$$
t(Y)=X_i^{[2p-1]}X_{i-1}.
$$

Indeed $X_i(K Y)=Y X_{i-1}$. The key is to prove **two** classifications
together. For $i\ge1$, both $X_i(X_{i-1}^{[p]})$ and $t(X_i^{[p]})$ are

* numerals of index at least two for odd $i$,
* powers $X_{i-1}^{[q]}$ with $q\ge2$ for even $i$.

Once the first assertion holds for all $p$, the displayed identity proves
the second by repeated use of the first or numerical fixation. At level one
$X_0^{[p]}$ is itself numerical. At even levels the first expression is
$t(X_{i-1}^{[p]})X_{i-1}=N X_{i-1}$ by induction. At odd levels above one
it is $X_{i-2}^{[q]}X_{i-1}$. Already its innermost application
$X_{i-2}X_{i-1}=t(X_{i-1})X_{i-3}=X_{i-2}^{[r]}X_{i-3}$
is numerical by the assertion two levels lower. The rest fix it.

Now $X_i(X_i^{[p]})=t(X_i^{[p]})X_{i-1}$. At odd levels this gives
a power of the predecessor. At even levels it gives at least two copies
of the odd predecessor acting on itself. The first gives a power one
level lower, the second a numeral, and the rest fix it.
Consequently $D^{[2]}X_i$ is numerical. In the odd case a power of an
even level is paired with itself, so the first copy gives a numeral and
any others fix it (level zero is numerical anyway). Further self-pairs
preserve numericality. This also settles row 191, $(D X_n) N$, since a
predecessor power acts numerically on $N$, and row 234, $X_n D N$,
since $t(D)=D$.

## Even repetitions and two counterexamples

Let $Q_r a b=b^{[r]}a$ for even $r\ge2$,
$A_i=Q_r X_{i-1}$, $X_i=A_i^{[m]}$, $m\ge1$, with $X_0$ either
a homogeneous numeral or its constant wrapper $K A$. For all $p\ge1$

1. $A_i(X_{i-1}^{[p]})$ is numerical.
2. $A_i(A_i^{[p]})$ is a positive power of $X_{i-1}$.

Also $A_i N=N^{[r]}X_{i-1}$ is always a positive power of $X_{i-1}$.
For (1) compute $X_{i-1}^{[rp]}X_{i-1}$. At level one this is numerical
even with a constant seed. Higher up, $mrp$ copies of $A_{i-1}$ act on
a power of themselves. By (2) one level lower they first give a power
of $X_{i-2}$, then by (1) a numeral, then alternate. The count is even.
For (2) compute $A_i^{[rp]}X_{i-1}$. The first step is numerical by
(1) just proved, the second gives a predecessor power, and so on.
The expanded step $\lambda a b c.(b^{[r]}a)c$ works too. Each result
$U$ in these calculations converts to an abstraction, so $\lambda c.U c$
converts to it by β alone.

In row 36 take $m=1,r=2,X_0=M$. Then $(X_n Q_2)X_n=X_{n+1}X_n$
is numerical. In row 86 take $m=1,r=2,X_0=K M$ and $G a=a(a a)$.
Then $X_n G=G^{[2]}X_{n-1}$. The first $G$ gives a numeral by (2)
followed by (1), and $G$ preserves numerals.

At input three every homogeneous count is odd and at least three. In
$X_h^{[p]}N$ with $h\ge3$ and $mp$ odd, the same alternation leaves
a positive power of $X_{h-1}$. This cannot be a numeral. A positive
power of $A_j$ for $j>0$ has, under its first binder $b$, rigid head
$b$ for the plain step. The expanded step has two binders $b,c$ and head
$b$ with at least two operands. Each further copy substitutes an argument
for the previous $c$ and appends the new $c$, preserving the obstruction.
Row 154 uses the expanded step with $h=p=n,m=1$. Row 297 uses
$h=(n^n)^n,m=n,p=1$. Both have $r=2,X_0=M$.

## Row 98. A finite orbit certificate at ten

Here $r=3,m=1,X_0=K M$ and $X_n D=D^{[3]}X_{n-1}$. Represent a block
by $(i,p)$ for $X_i^{[p]}$ if $i>0$, $(0,1)$ for $K M$, or $(-1,p)$
for $C_p$. Numeral application raises the right numeral's index to the
left index, preserves a constant, or multiplies a positive level's count.
The constant returns $M$. A single $X_i$ acting on $b$ applies $b$
three times from $X_{i-1}$. These rules terminate. Induct on maximum
height $H>0$. First prove a height $H$ left block acting on a smaller
block gives height below $H$ by the lower-height rules, repeating for
each copy. Then any positive left block acting on height $H$ gives
height below $H$ by that first result, then the lower-height rules.

Keep counts below ten exact and otherwise keep $10+((p-10)\bmod60)$.
Products and numeral powers respect this equivalence. For powers use
moduli 3, 4 and 5, where unit periods divide 60 and nonunits vanish from
exponent two. Both numeral indices are at least two, so a large input
also gives a large result. To iterate a positive block with inexact count,
`trace` requires an actual repeat of the compressed state with preperiod
at most ten and period dividing 60. Otherwise it declines. Each single
transition works on all representatives by the same height induction,
so the skip is justified.

At ten the three self-pairs give

$$
(9,1)\to(7,40)\to(6,40)\to(5,40).
$$

The longest preperiod used was four and periods were 2, 3, 5 and 6.
The surviving positive height has the one-binder obstruction above.
Under that binder the first copy gives a neutral normal form headed by
the bound variable. Each subsequent copy uses this neutral term as
operator three times on a normalizable payload, preserving that property.

**Ten is the first failure** for `000101011000000110011001101100011000011010`.
Direct graph reduction gives zero and one at the first two inputs.
For inputs two through nine the same orbit calculation finishes at
height $-1$ with count tags $16,63,4,65,36,67,16,69$ respectively.
Only the height matters for the claim. A packed count tag generally
does not give the exact index.

## Zipping and peeling constants

* Row 51 uses $B a b=b b(K a)$, $X_i=B^{[i]}(K A)$,
  $Z=B^{[h]}$, $Y_i=B^{[i]}Z$. Then
  $X_h Z=Y_h(K X_{h-1})=X_{h-1}(K Y_{h-1})$ since
  $B a(K b)=b(K a)$. Alternating removes one layer from each stack
  until $X_0(K Y_0)=A$.
* Row 217 uses $X_i b=b(K X_{i-1})$, $X_0=N$.
  Then $D X_i=X_{i-1}$, so $X_h(D^{[l]})N$ is numerical for $l\ge h$.
* Row 233 uses $X_i b=b(b(K X_{i-1}))$, $X_0=N$.
  Since $X_i(K y)=y$ for $i>0$, $D X_i=X_i X_{i-1}$.
  This equals $D X_{i-1}$ for $i>1$ and $N(K N)=K N$ for $i=1$.
  Hence $X_h D N=(D^{[2]} X_{h-1})N$ is numerical.

## Bounding a suffix by the arguments still pending

A stack is $K^{[d]}N$, optionally allowing root $I$. Application has
depth at most $\max(d_{\rm left}-1,d_{\rm right})$ by direct reduction,
including $N(K z)=K z$ and $N I=I$. Numerical roots stay numerical
if no identity root enters. Recognize

$$
B a b=a(K^{[s]}b) E_1(b)\cdots E_t(b),\qquad 0\le s\le t,\quad t>0.
$$

Require $E_j$ to add at most $t-j$ levels above the depth of $b$.
`allowance` uses the application bound, adds one per constant wrapper,
and starts at zero for $M,C_1,b,\lambda c.b c$ (a stack is an abstraction).

For $B^{[k]}A b$ with $b$ of depth $h$, expand to $A(K^{[sk]}b)$
followed by $kt$ arguments. Each group at layer $u=k-1,\ldots,0$
contains $E_j(K^{[su]}b)$ of depth at most $h+ut+t-j$, precisely bounded
by $h$ plus the number still to come after it. Thus an initial depth
at most $h+kt$ ends at most $h$. Seeds may be numerical, identity
powers, self-pair powers, or $K^{[q]}$ with $q\le k$ when $s<t$.
For seed $K^{[2]}I$ and numerical $b$, two arguments expose $I$ and
the next supplies a numerical root since $k\ge2$.

Even a power of another such frame $U$ can serve as seed. Expand
$U^{[l]} V W$ where $V=K^{[sk]}b$ and $W$ is the first suffix argument.
This feeds $V$ the shifted $W$ followed by $lt'$ arguments of the inner
frame. Since $W$ had bound $h+kt-1$, all inserted arguments obey the
same remaining-count bound, and $V$ starts within it. This proves
`nested-suffix` without expanding either count.

Numerical $b$ gives a numeral. For $b=K N$ or $I$ require one additional
numeral operand to remove a possible wrapper or identity. Actions proved
on arbitrary numerical $b$ can themselves be iterated. Separately,
$T a b=a(K b)$ gives $T^{[k]}(D^{[q]})b=D^{[q]}(K^{[k]}b)$,
numerical if $q\ge k$ and $b$ numerical, or exactly zero for $q=k$
and $b=C_0$. With $J a b=a b b$, $J^{[k]}(K^{[k]}) C_0=C_0$
by consuming all $k$ repeated arguments. Neither zero rule assumes
zero can then act like a positive numeral.

## Check

Run `python3 -m unittest -v test_diagonal42`. On the 214 open rows of
the incoming 42-bit ledger these rules recognize 27 positive cases
and three negative ones. The tests pin their row numbers, replay the
orbit and probe small inputs. Finite probes alone do not prove totality.
The matcher is incomplete and these proofs give no general growth bound.
