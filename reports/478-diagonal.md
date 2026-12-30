# 478. What does the 32-bit champion actually compute?

~~~text
R = λb c.c b
J = λm.m (λa.a R m) m
00010110000101100000011011011010
~~~

Give J a number n written as a Church numeral $C_n=\lambda f x.f^{[n]}(x)$. That numeral is a loop. Supply it with an update f and an initial value x and it runs the update n times. We will write $f^{[3]}(x)=f(f(f(x)))$, reserving ordinary superscripts for powers.

J says **start at n, then n times take the current value and apply it to R and to the original n**. The phrase “current value” matters. It can be a number, a stack of reversals, or a program waiting for an argument. An answer can become the instruction that builds the next answer.

We use full normal-order β reduction without η. Write $j(n)=z$ when the answer is literally $C_z$. Other normal forms have no index. Every input normalizes, and the [Lean domain theorem][domains] says exactly which answers have an index.

| Input | What comes out |
|---|---|
| 0 | Zero |
| 1 | $\lambda t.t\,C_1$ |
| 2 | $\lambda t.t\,C_2\,C_2$ |
| 3 | A number consisting of a power tower of **28 threes** |
| 4, 5 | Other normal forms |
| 6 | A number strictly between $A(A(6))$ and $A(A(7))$ |
| 7 through 11 | Other normal forms |
| 12 | A number strictly between $A^{[4]}(12)$ and $A^{[4]}(13)$ |
| Thereafter | One numerical answer every six inputs |

The bounds in this table are new. Below we explain the A, derive the **exact** function using only arithmetic, and extract actual digits of the otherwise inaccessible answer at six.

## Why call it a diagonal?

Start with a row of numbers indexed by x. To make the next row, start at x and use the previous row as an update x times.

$$
F_0(x)=x+1,\qquad F_{i+1}(x)=F_i^{[x]}(x).
$$

The first rows add one, double, multiply by $2^x$, and repeat that last operation x times. For example $F_3(2)=F_2(F_2(2))=F_2(8)=2048$.

| Row | Column 2 | Column 3 | Column 4 |
|---|---:|---:|---:|
| $F_0$ | 3 | 4 | 5 |
| $F_1$ | 4 | 6 | 8 |
| $F_2$ | **8** | 24 | 64 |
| $F_3$ | 2048 | **$F_2^{[3]}(3)$** | $F_2^{[4]}(4)$ |
| $F_4$ | $F_3^{[2]}(2)$ | $F_3^{[3]}(3)$ | **$F_3^{[4]}(4)$** |

Read the bold cells. **Use the input twice, once to select the row and once as the argument.** This is the Ackermann diagonal in [Church Growth's convention](167-landmarks.md),

$$A(x)=F_x(x)=F_\omega(x).$$

Every fixed finite row is primitive recursive. The diagonal eventually beats every fixed row, and [the finite-row domination argument][scale] shows that it eventually beats every primitive recursive function. Different conventions for Ackermann give different integers. We specify the rows because here even a shift by one matters.

If $u=A(6)$, then $A(A(6))=F_u(u)$. We have gone from the sixth row to the **u-th row**. Repeating row six u times would still use only row six. That distinction is what makes this program interesting.

## Three updates make one new number

Fix $n=6,12,18,\ldots$ and use $M=C_n$. Define

$$
L(a)=a\,R\,M,\qquad X_0=M,\qquad X_{i+1}=R\,X_i.
$$

One reversal turns a waiting argument into a caller, $X_{i+1}y=y\,X_i$. Starting at a numeral $C_p$ the three updates are

$$
C_p\quad\longmapsto\quad
X_p\quad\longmapsto\quad
\big(\lambda t.X_{p-1}^{[n]}t\big)
\quad\longmapsto\quad C_{T_n(p)}.
$$

The first update uses p to build a reversal stack of height p. The second uses the fixed n to make n copies of the action one level down. The third brings us back to a numeral, by the calculation below. Every returned index is again divisible by six.

**The exact answer** is

$$
\boxed{j(n)=T_n^{[n/3]}(n).}
$$

The base n stays fixed. The row address p changes. At six there are two rounds. If $p=T_6(6)$ then the second round begins by building a stack of height p. At twelve there are four rounds. At eighteen there are six. All of this is done by the same 32 bits.

## A calculator made entirely of integers

Here is a definition of $T_n$ with no lambda terms and no unspecified operations. Throughout this section n is fixed and $B=n^n$, $E(z)=n^z$. All the numerical inputs z to the rows are positive multiples of six. Let $r(d)=\min(d,3)$.

Set

$$
H_1(z)=E(z),\qquad H_2(z)=E^{[z]}(n).
$$

Then construct the rows in order. To make row d, first compute an auxiliary count $P_d$.

$$
\begin{aligned}
P_3(z)&=H_2^{[z/2-1]}(B),\\
P_{d+1}(z)&=P_d\!\left(H_d^{[z/3-1]}(B)\right) &&(d\ge3),\\
H_d(z)&=E^{[P_d(z)-2]}
  \left(H_{d-2}^{[n/r(d-2)]}(n)\right) &&(d\ge3).
\end{aligned}
$$

Finally, for $p\ge n$ a multiple of six,

$$
\boxed{q=H_{p-1}^{[n/3-1]}(B),\qquad
T_n(p)=H_{p-2}^{[q/3]}(n).}
$$

For instance at **six**, using only the rows with base six,

$$
q_1=H_5(46656),\quad p=H_4^{[q_1/3]}(6),\qquad
q_2=H_{p-1}(46656),\quad j(6)=H_{p-2}^{[q_2/3]}(6).
$$

The two occurrences of 46656 are intentional. The second pair of row numbers depends on the result of the first pair.

### Why these formulas compute J

$H_d(z)$ is the index after $r(d)$ calls of $X_d$ on $C_z$. At height one a call gives $C_z M=C_{n^z}$. At any positive height $X_i X_i=M M=C_B$ by cancelling reversals in pairs. Thus for $d\ge2$,

$$X_d^{[2]} C_z=X_{d-1}^{[z-1]} C_B.$$

At two this gives $H_2$. At three, pair off all but the last of the $z-1$ calls. The last call produces a composition power of $X_1$ with count $P_3(z)$. At higher rows group all but the last **two** into triples. This gives the recurrence for P. In each case the third call supplies $X_{d-1}$ to that composition power. Acting by $X_1$ just appends M. The first two appends give

$$X_{d-1} M M=X_{d-2}^{[n]}M.$$

Since $r(d-2)$ divides n, that is already a numeral. The remaining $P_d(z)-2$ appends each apply E to the index. This proves the arithmetic readout, including the boundary $d=3$. The indices and counts $P_d$ are at least n and divisible by six by induction.

For the third outer update, $X_{p-1}R=X_{p-1}$. The second copy gives $C_B$. That leaves $n-2$ calls, a whole number of triples followed by one call. The triples give $C_q$ and the remaining call makes a composition power of $X_{p-2}$ of count q. Supplying M finishes $q/3$ triples. This proves the formula for $T_n$.

At the exceptional input three do the first two updates directly. The third gives $(X_2 C_{27}) M=X_1^{[27]} M$. Its index is $E^{[27]}(3)$ with $E(x)=3^x$, hence 28 threes including the initial one.

## What comes out when the answer is not a number?

There is an exact description for these inputs too. For $n\ge2$ keep a pair $(i,w)$. At $i=0$ it represents $C_w$. At $i>0$ its normal form is **one lambda** followed by its bound variable applied to w copies of the fully normalized $X_{i-1}$. These payloads are explicit, since $X_0=M$ and $X_{j+1}$ normalizes to $\lambda y.y\,X_j$ with the payload normalized recursively.

Here is an arithmetic interpreter for the pair. Let $A_i$ denote one action of $X_i$ on a pair, for $i>0$. This subscripted action is unrelated to the Ackermann benchmark A.

* On $(0,w)$ return $(0,n^w)$ for $i=1$ and $(i-1,w)$ otherwise.
* On $(j,w)$ for $j>0$, set $h=\max(i-1-j,j-i,0)$. Start at $(0,B)$ if $h=0$ and at $(h,n)$ otherwise. Apply $A_j$ exactly $w-1$ times. Indeed $X_i$ supplies $X_{i-1}$ to the block. The innermost application $X_j X_{i-1}$ cancels to that starting pair. The [two-stage induction][descent] on the larger height proves this recursion terminates.

Appending M to a pair is another operation. Send $(0,w)$ to $(0,n^w)$. Send $(j,w)$ for positive j to $A_j^{[w]}(0,n)$, with the exponent denoting iteration on pairs.

Start J at $(0,n)$ and perform exactly n updates.

1. From $(0,p)$ go to $(p,1)$.
2. From $(i,1)$ for positive i apply $A_i$ to $(0,n)$, since $X_i R=X_i$.
3. From $(i,w)$ for positive i and $w\ge2$, take $A_i^{[w-2]}(0,B)$ and append M by the rule above. The first two calls on R have already made $X_i X_i=C_B$.

This describes every full output, including the enormous one-binder expressions between hits. It is an exact definition with no promise of feasible running time.

## How close is one round to Ackermann?

Here is a sharper result than a growth class. Put $a=n/3$. For every multiple $p\ge n$ of six,

$$
\boxed{12F_p^{[a]}(B/12)\ \le\ T_n(p)\ <\ F_p^{[a]}(B).}
$$

The row and the number of calls are identical in the two bounds. Only the starting value and a constant factor differ. In particular

$$
A(p)<T_n(p)<A(p+1).
$$

Thus it is accurate to say that one round advances about one Ackermann diagonal. The recurrence using T tells us which integer we actually get. The proof follows. Readers interested in the values can skip to [the record](#what-the-old-diagonal-measured) or [the digits](#reading-digits-of-the-answer).

### The lower estimate

All $H_d(z)$ are at least $6z$ for $z\ge n$, and $H_d(z)\ge P_d(z)\ge6z$ at $d\ge3$. Indeed $E(y)\ge6y$ and $E^{[v-2]}(n)\ge v$ for $v\ge n$. In $P_3$ and in the argument passed to $P_d$ use $6^{z/3-1}B\ge6z$ to induct. These estimates also give $H_d(z)\ge E(z)$.

For $d\ge2$ and $z\ge\max(n,12u)$ with $u\ge2$ we claim

$$H_d(z)\ge12F_{d+1}(u).$$

For $H_2$, spend u exponentiations to reach $12u$ from n. Then u more simulate $F_3(u)$ with factor twelve since $E(y)\ge F_2(y)$ for $y\ge n$ and $F_2(12x)\ge12F_2(x)$. For $P_3$ use the same split on its $z/2-1\ge2u$ calls of $H_2$, starting at B. For $P_{d+1}$ the inner $z/3-1\ge2u$ calls of $H_d$ suffice. Use u to reach $12u$ and the next u to apply the induction hypothesis u times. The final $P_d$ and the readout cannot decrease the bound. The factor twelve is preserved at every step.

Now $12\mid B$. Apply the claim to the $a-1$ calls making q. This gives $q\ge12v$ where $v=F_p^{[a-1]}(B/12)$. In $T_n(p)$ there are at least $4v$ calls of $H_{p-2}$. The first v reach at least $12v$ from n. The next v give at least $12F_{p-1}^{[v]}(v)=12F_p(v)$ as required.

### The upper estimate

We prove $H_d(z)<F_{d+1}(z)$ for $d\ge3$ and $z\ge n$ in our domain. All finite comparison rows increase in both argument and row on integers at least two by their definitions. For $y\ge n$,

$$
E(y)\le y^y<F_2^{[2]}(y),\qquad 2E(y)<F_2^{[2]}(2y).
$$

Indeed $F_2(y)=y2^y>y\log_2 y$. Thus $H_2(z)<F_3^{[2]}(z)$, since two calls of $F_3$ provide more than $2z$ calls of $F_2$. We need the slightly different estimate $2H_2(z)<F_3(2z)$ as well. This follows by the second inequality, starting at $2z\ge2n$.

For $P_3$ we obtain
$$2P_3(z)\le F_3^{[z/2-1]}(2B)\le F_3^{[z/2]}(z),$$
using $2B<F_3(z)$, which follows from $2z^z<F_2^{[2]}(z)$ for $z\ge6$. This bound also covers $2H_2(n)$ since $F_3(2n)\le F_3^{[2]}(z)$. Put $m=\max(P_3(z),H_2(n))$. The readout starts at $H_1^{[n]}(n)=H_2(n)$ and uses at most m exponentiations. These cost at most $2m$ calls of $F_2$ from $2m$. Consequently
$$H_3(z)\le F_3(2m)\le F_3^{[z/2+1]}(z)<F_4(z).$$

Assume the result through $d\ge3$. By $P_d\le H_d$,
$$P_{d+1}(z)\le H_d^{[z/3]}(B)\le F_{d+1}^{[1+z/3]}(z).$$
The readout seed $H_{d-1}^{[n/r(d-1)]}(n)$ is at most $F_{d+1}^{[2]}(z)$, because even for $d-1=2$ each call costs at most two $F_d$ calls and there are at most z calls. From the larger of this seed and $P_{d+1}(z)$, say m, the readout costs at most $F_3^{[2]}(m)$ by the same exponentiation estimate. Hence
$$H_{d+1}(z)\le F_{d+1}^{[3+z/3]}(z)<F_{d+2}(z)$$
since $3+z/3<z$ for $z\ge6$. This closes the induction.

Thus $q<F_p^{[a-1]}(B)$, and the last $q/3$ calls cost less than $F_{p-1}^{[q]}(q)=F_p(q)$. This proves the box.

### How many whole calls fit?

$F_p(2)>p$ by induction and $a\ge2$. The lower estimate therefore exceeds $F_p^{[a-1]}(p)$. Since $B<F_p(p)$, the upper estimate is below $F_p^{[a+1]}(p)$. In fact we can distinguish the first round and every subsequent round.

| Starting index p | Complete iterations of $F_p$ from p below $T_n(p)$ | Reason |
|---|---:|---|
| $p=n$ | $a$ | $B/12>n$ |
| Later, $p\ge B$ | $a-1$ | $B\le p$ |

The first result already exceeds B. At every round $A(p)=F_p(p)<T_n(p)$ and $T_n(p)+1<A(p+1)$ since $a+1<p+1$ and the bounds are integers. Iterate these strict comparisons, retaining the spare unit on the upper side. We obtain

$$
\boxed{A^{[a]}(n)<j(n)<A^{[a]}(n+1).}
$$

## What the old diagonal measured

Write $R_J(N)$ for the greatest numerical index from input zero through N. A different normal form adds nothing. Each multiple $n=6k>0$ sets a record, so $R_J(N)=j(n)$ throughout $n\le N\le n+5$. This follows from the [previous result][champ] or by comparing consecutive new bounds above. For the first interval, iterating $F_2$ 27 times from 6 exceeds the tower at three, and $F_4(6)$ provides more than that many iterations.

For any increasing reference function f above the identity, the depth at cutoff N means the largest r such that $f^{[r]}(N)\le R_J(N)$. This counts how many whole applications of f fit beneath the record. It says nothing about the number of β steps.

[Lambweh][scale] previously used $G_0(x)=x^2$, $G_{i+1}(x)=G_i^{[x]}(2)$ and $\Delta(x)=G_x(x)$. For example, $G_1(x)=2^{2^x}$. Both the bottom row and the starting point of each iteration differ from the F convention. The two diagonals give the same test for eventually beating every fixed number of diagonal calls, but exact counts depend on the choice.

| Cutoff N | Winning input | Depth using $A$ | Depth using $\Delta$ |
|---|---:|---:|---:|
| 6 | 6 | 2 | 1 |
| 7–11 | 6 | 1 | 1 |
| 12 | 12 | 4 | 3 |
| 13–17 | 12 | 3 | 3 |
| $6k$, $k\ge1$ | $6k$ | $2k$ | $2k-1$ |
| $6k+1$ through $6k+5$ | $6k$ | $2k-1$ | $2k-1$ |

The last column is [Lambweh 278][champ]. For A, at $N=n$ the upper bound $A^{[a]}(n+1)$ is below $A^{[a+1]}(n)$. At every later cutoff through $n+5$ the same upper bound is at most $A^{[a]}(N)$. Meanwhile $T_n(n)>n+5$ leaves $a-1$ rounds, giving $j(n)>A^{[a-1]}(n+5)$. **The record never fell. The measuring stick grew.**

## Reading digits of the answer

Every positive hit is a power tower of the input. All H readouts start from n or a tower and add more layers of E, by induction. Even $H_d(z)\ge E(z)$ already implies that the final $q/3$ calls give height at least $1+q/3\ge 1+B/3$. The discrete tower values strictly increase with height.

Here are the last **80 decimal digits of the index**, as opposed to the $5j(n)+6$ bits in the unshared numeral.

~~~text
 3   61332023844168889108373211120173806600241641792292290439059104575627262464195387
 6   95758144434105807618736420464074406497310819685060571069123767965593227447238656
12   14630928051457675352659769758401249332877791752396359135848584931714421454012416
~~~

For even n, let $a_1=n$ and $a_{h+1}=n^{a_h}$. For any $d\ge1$, the final d digits stabilize by height $d+2$. Modulo $2^d$ the powers vanish by then. If five divides n the same holds modulo $5^d$. Otherwise use the period divisor $4\cdot5^{d-1}$ for powers modulo $5^d$. At $d=1$ all exponents from height two on are multiples of four. For the induction step the exponents agree modulo $5^{d-1}$ by the preceding case and are still multiples of four. This proves stabilization.

The [reader](../reversal32.py) checks $B\ge3(d+2)$ for the simple height guarantee. It starts at the second layer and computes d more layers modulo $m=10^{\max(2,d)}$. Replacing a large exponent by its residue plus m preserves the required period and keeps the non-coprime powers zero on their prime-power factors. At three it instead computes exactly 27 modular powers. Three is coprime to m and the period divides m.

~~~sh
python3 reversal32.py 3 6 8 12 --digits 80
python3 -m unittest test_reversal32
~~~

The tests use a second computation with decreasing moduli. Neither method constructs the full numeral. The [Lean reduction][lean] and [exact domains][domains] are earlier results. The new comparison with A and the decimal extraction above are hand proofs with executable checks. The [championship][champ] concerns the running numerical index with the input supplied for free. It relies on the earlier census. Closed BBλ charges for the whole term and measures the size of its normal form.

[domains]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/formal/period/Domains.lean
[champ]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
[lean]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/formal/period/Reversal.lean
[scale]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/275-hierarchy.md
[descent]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/276-reversal.md#totality-and-the-cost-of-a-return
