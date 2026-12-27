# 280. Two 29-bit numerical records overtake one another forever

[Note 28](28-exchange.md) rejected two programs at input three because
their normal forms had only one binder. Both return to Church numerals
infinitely often. One of them repeatedly beats the 29-bit feedback
diagonal, even after taking running maxima.

Use full normal-order β-normalization without η. Write $M=C_n$ for
the Church input and use brackets for iterations. Let $R a b=b a$,
$X_0=M$, $X_{i+1}=R X_i$. The two programs are

```text
P m = m (m R m) m    00010110010110000001101101010
Q m = m R m m m      00010101011000000110110101010
```

Thus $P M=X_n^{[n]}M$, and for $n≥2$, $Q M=X_n M M=X_{n-1}^{[n]}M$.
We write $p(n),q(n)$ only when the corresponding normal form is literally
a Church numeral, and use its **index**. Both programs normalize everywhere.
Their numerical domains are

* **P** succeeds at 1 and every even input except $14,26,38,\ldots$.
* **Q** succeeds at all multiples of six and at $1,2,8$.

For comparison use $V t a=a\,t\,a\,a$ and $H_0=V V$, encoded with a
shared V as $(λb.b b)V$. This is the one-leaf version of
[the feedback family](160-feedback-ladder.md). It fails at zero with
identity, succeeds at one and is numerical throughout $n≥2$.
Write $H_0(n)$ for that numerical index. We prove

$$
\begin{aligned}
H_0(n)&<p(n)<H_0(n+1) && (n≥24\text{ in P's domain}),\\
q(n)&<H_0(n) && (n≥2\text{ in Q's domain}).
\end{aligned}
$$

The upper bound on p already holds from two. Hence for **every** $N≥24$
the running numerical maximum of P is above that of $H_0$ precisely
when P succeeds at N, and strictly below it otherwise. Taking running
records preserves these crossings. The comparison counts only numerical
answers, including when a different normal form exists.

## The domain calculation

Use the reversal blocks of [note 51](51-depth.md). A state of height zero
and weight w represents $C_w$. At height $j>0$ it represents $X_j^{[w]}$.
That power normalizes to one lambda whose bound variable is supplied w
copies of $X_{j-1}$. These payloads all normalize. A numeral on the left
preserves the right height. A positive block applied to any block returns
a state strictly below the maximum height. Indeed a single $X_i$ acting
on a lower state appends $X_{i-1}$, requiring only lower heights. Iterate
to get the entire row acting on lower states. Acting on a state of maximal
height now calls this very row on a lower operand. This inductive
calculation proves normalization and makes height zero exactly numerical.

The [domain checker](../exchange29.py) uses the simultaneous moving-height
induction of [note 203](203-reversal.md). It also checks the first return
to a numeral under iteration of $X_n$ from M on every even input from
24. These are the large-input results.

| $n≥24$ | Final height P | Final height Q | First return for P |
|---|---:|---:|---:|
| Odd | $n-1$ | $n-2$ | unused |
| $0,6$ mod 12 | 0 | 0 | 3 |
| $2$ mod 12 | $n-2$ | $n-2$ | 4 |
| $4,10$ mod 12 | 0 | $n-2$ | 2 |
| $8$ mod 12 | 0 | $n-2$ | 4 |

For clarity, the induction keeps exact counts below 12 and otherwise
their residues modulo 12 with a large-count flag. A repeated state can
skip a large loop only with tail length at most 12 and period dividing
12. The checker fixes $n=n_0+12t$ for each $24≤n_0≤35$. It predicts
constant or translated heights from two samples, then unfolds the
actual equations to check every required induction step. Each use of
a prediction is at a smaller sorted pair of heights. The height moves
in steps of three, with one refinement.

**The troublesome progression is $n_0=32$.** It had previously needed
only a [two-way alternative](204-reset.md) at the height of Q. A movement
of three mixes even and odd auxiliary heights. For this progression the
checker instead uses steps of **six**, still covering every increase
of 12 in the input. It uses six consecutive base heights, advances
each row by six and checks every instance before its chosen base.
The simultaneous six-append lemma of note 204 uses the same step for
its auxiliary families. The height bound $n^n$ there is ample since
actual calls here stay at or below n. All 130 rows of this induction
check. In particular Q ends at height $n-2$ throughout the progression.

The checker evaluates the finite cases 2 through 23 by the same block
arithmetic at fixed heights. At zero $P M=M$ and $Q M=M M M=M$.
At one $C_1 C_1=C_1$ and both return $C_1$. This gives the two domains.

## What one application costs in weight

The growth arguments use exact weights. Fix $n≥2$. We only need
states of weight at least n and heights at most n. The two rules for
a single action of $X_i$, $i≥1$, are

$$
X_i C_w=
\begin{cases}
C_{n^w} & i=1,\\
X_{i-1}^{[w]} & i>1,
\end{cases}
\qquad
X_i(X_j^{[w]})=X_j^{[w-1]}(X_j X_{i-1})\quad(j≥1).
$$

In the second formula cancel pairs of reversals in $X_j X_{i-1}$
by $X_a X_b=X_{a-1}X_{b-1}$ when both indices are positive. The
result has height

$$d=\max(i-1-j,\ j-i,\ 0).$$

At zero height it is $C_{n^n}$. At positive height it is $X_d^{[n]}$.
Thus every intermediate weight is at least n. All remaining calls
in the formula are single actions of $X_j$.

## Upper bound with exactly one row to spare

Fixing n, the numerical functions of the comparator are
$$
h_0(x)=x^n,\qquad h_{i+1}(x)=x^{h_i^{[x]}(x)},\qquad H_0(n)=h_n(n).
$$

Indeed $V V M=M V M M$ builds n levels starting from M and supplies M.
The rows increase with x, with the level and with the initial seed
parameter n. In particular $h_i(x)≥x^x$ for $i≥1$, $x≥n$.

We show simultaneously at height i that a single action of $X_i$ on
a **lower** state of weight w yields weight at most $h_i(w)$, and
any single positive action of maximum height at most i yields weight
at most $h_{i+1}(w)$. The numerical case follows from $n^w≤w^w$.
For the first bound on a positive operand $j<i$, use the second
formula above.

* If $d<j$, take $w-1$ actions of row j on lower states. They start
  at weight at most $n^n≤h_{i-1}(w)$. Thus the final weight is at
  most $h_{i-1}^{[w]}(w)$.
* If $d≥j$, then $j≤d≤i-2$. Every one of the $w-1$ actions starts
  within maximum height $i-2$, initially at weight n. The general
  bound at $i-2$ again pays for each action with $h_{i-1}$.

This proves the lower-operand bound. For the other orientation the
operand has height i and the operator has height at most i. The same
cancellation gives height below i. The $w-1$ actions of row i now
use the just-proved bound, starting at weight at most $h_i(w)$.
This establishes the general bound. The induction begins at one
with only numerical lower operands.

Every action of $X_n$ from M stays on lower operands. Therefore the
weight of P is at most $h_n^{[n]}(n)<h_{n+1}(n)<H_0(n+1)$.
For Q the weight is at most $h_{n-1}^{[n]}(n)<h_n(n)=H_0(n)$.

## A long count buys another level

For the rest take $n≥24$, put $T(x)=n^x$ and $K=8n$. We need two
facts about exact weights.

1. No single action decreases weight. On a positive operand of
   weight w it gives at least $T(w)$. To prove this use the same
   two-stage order as above. In $X_j^{[w-1]}(X_j X_{i-1})$ the
   starting state weighs at least n. By induction every two consecutive
   steps include at least one increase from z to at least $T(z)$.
   The only potentially unchanged step goes from a numeral to a
   positive state. The induction applies because for $j<i$ all these
   steps have smaller maximum, and for j maximal they use the already
   established row j on lower states. There are at least
   $\lfloor(w-1)/2\rfloor$ such increases. All but the last reach at
   least w, since $T(z)≥z+3$ and
   $n+3(\lfloor(w-1)/2\rfloor-1)≥w$ for $w≥n≥24$.
2. On a positive lower operand $0<j<i$ a single $X_i$ gives height
   **below j**. After cancellation the height is $d≤i-2$. Each action
   of $X_j$ lowers the height while it is at least j, and keeps it
   below j once there. There are $w-1≥n-1$ actions, enough even from
   the largest possible d. Thus in any $i+1$ actions of $X_i$ on
   lower states there is a consecutive pair starting at a numeral.
   There can be at most $i-1$ positive states before a numeral.

**Pair estimate.** Whenever $2≤i≤n$, $x≥n$ and $p≥Kx$, the weight of
$X_i^{[2]}C_p$ is at least $K h_i(x)$. The two actions give precisely
$$X_i^{[2]}C_p=X_{i-1}^{[p-1]}C_{n^n}.$$

At $i=2$ the weight is $T^{[p]}(n)$. For $y≥n$ we have
$y^y≤T^{[2]}(y)$ since $y\log_n y≤y^2≤n^y$.
Consequently $h_1(y)=y^{y^{n^y}}≤T^{[5]}(y)$ and
$h_2(x)≤T^{[5x+2]}(x)$. Spend x calls to reach x, then $5x+2$
to pay for $h_2(x)$, and one more for the factor K since
$T(z)≥Kz$ for $z≥n$. This fits into p.

For $i>2$ divide the $p-1$ actions on the right into disjoint
blocks of i actions. Each block contains a pair of $X_{i-1}$ calls
starting at a numeral. Thus it takes weight at least $Ky$ to weight
at least $K h_{i-1}(y)$ for $y≥n$, by induction and the two facts
above. The initial weight $n^n$ is at least $Kn$. At least $8x-1$
blocks fit. Spend x to reach $Kx$ by doubling, then x to reach
$Kz$ with $z=h_{i-1}^{[x]}(x)$. One further block supplies
$K h_{i-1}(z)≥K z^z≥K x^z=K h_i(x)$. This proves the estimate.

## The first return decides the race

At a successful $n≥24$ the checker gives a return to a numeral
within four steps. The first step reaches a positive state and the
second already raises the weight to at least $n^n≥Kn$. Two more
steps after the return therefore give weight at least $K h_n(n)$.
The remaining actions cannot reduce it. The final state is numerical
by the domain theorem, proving the strict lower bound.

$H_0$ increases from input two onward. If P misses at N, every earlier
numerical answer at $n≥2$ lies below $H_0(n+1)≤H_0(N)$, and the two
small answers are harmless. At a success the current answer alone
wins. The result is a pair of crossing records with a certified order
at **each** sufficiently large cutoff.

## Reproduction and limits

Run from the repository root

```sh
python3 exchange29.py
python3 reversal_table.py
```

The first command checks the syntax, exact numerical domains from two
and first returns on the even progressions. A tuple denotes a moving
height. The second replays the original 852 induction rows with the
default step of three. The quantitative comparison is a hand proof,
independent of the residue calculations except for the domain and
early returns. No conclusion about a global 29-bit winner follows
from this pairwise comparison alone.
