# 486. A second copy makes the moving reset total

In the [33-bit reset](278-reset.md), a number can build a new number that selects a deeper hierarchy on the next round. The computation diverges at every odd input from three. What if we supply the moving argument **twice**?

~~~text
T_X a b = b a X X
S X     = X T_X
P m     = m S m
000101100001100000010101101101110111010
~~~

This is a **39-bit** program at zero-based rank 59,346,955. Give it $C_n=\lambda f x.f^{[n]}x$, using brackets for iteration. Use full normal-order β-normalization without η. Only a literal Church numeral counts, scored by its index. Write $R_P(N)$ for the maximum through input N, initially $-1$.

**P normalizes on every input. Its numerical inputs are exactly the multiples of three, including zero.** In particular it scores on every odd multiple of three. More precisely, for $n=3\lfloor N/3\rfloor$ and $r=n/3$, on a tail

$$
\boxed{F_{\omega\cdot4}^{[r]}(n+1)<R_P(N)<F_{\omega\cdot4}^{[r]}(n+2).}
$$

Thus P beats every fixed number of iterations of $F_{\omega\cdot4}$ and falls below $F_{\omega\cdot4+1}$. In [the polynomial table](483-polynomials.md), for $\omega\cdot2<\alpha\le\omega\cdot4$, this brings the upper bound for **total** programs down to 39 bits. The [34-bit total winner](297-fixed.md) cannot cross even the first successor in that interval.

The shorter partial reset still wins eventually. The duplicate turns its two-way swap into **two separate one-way calculations**. That prevents the odd-input loop. It also limits the growth to linear polynomials in ω. We give both bounds because a single lower bound could hide an entire new diagonal.

## A round always returns

Fix a starting numeral $M=C_s$, $s\ge2$. The value of s will change on each new round. Set

$$
A=T_M,\quad U=A^{[s]},\quad B=T_U,\quad E_t=A^{[t]} B,\quad D_j=B^{[j]}M .
$$

Composition powers such as U await an operand. The first three updates from M give

$$
U,\qquad E_s,\qquad E_s T_{E_s}= M E_{s-1} E_s E_s M .
$$

Indeed $E_t b=b\,E_{t-1}\,M\,M$ for $t\ge1$. The first two results normalize but cannot be numerals. U starts with $\lambda z b.b\,(A^{[s-1]}z)\,M\,M$, and $E_s$ with $\lambda b.b\,E_{s-1}\,M\,M$. Their finitely nested payloads normalize under the binders.

We now compute the third result using only integers. For $x\ge s$, $t\ge1$, put

$$
N_x=C_x,\qquad R_x=A^{[x]},\qquad W_t=A^{[t]}U,\qquad e(x)=s^x.
$$

Here is the key table. Subscripts on the right are new weights.

| Operator | On $N_x$ | On $R_x$ | On $W_t$ |
|---|---|---|---|
| $D_j$ for $j\ge1$ | $W_{q_j(x)}$ | $R_{d_j(x)}$ | $W_{a_j(t)}$ |

The old single-copy reset swapped two classes. Here a repetition on the middle class stays there. A repetition on the last class also stays there. Neither calculation needs a parity assumption.

### The integer recursions

For a numerical map f write $\Phi(f)(x)=e(f^{[x]}(s))$. This is the action of A because $(A f)N_x=N_x f M M$. Define

$$
(A^{[t]}D_j)N_x=N_{h_{j,t}(x)},\qquad W_t N_x=N_{w_t(x)} .
$$

Use $t\ge1$ for both, and allow $t=0$ on the left when $j=0$. Starting with $D_0=M$ gives

$$
h_{0,0}(x)=x^s,\qquad h_{j,t+1}=\Phi(h_{j,t}),\qquad
w_1(x)=h_{0,sx}(s),\qquad w_{t+1}=\Phi(w_t).
$$

For the formula at one, $W_1N_x=U^{[x]} M M=(A^{[sx]}M) M$.

The table is built one row at a time. Write $c_j=q_j(s)$. The complete recursions are

$$
\begin{aligned}
d_{j+1}(x)&=s\,e(h_{j,x+s-1}(s)) &&(j\ge0),\\
q_1(x)&=s^{x+1},& a_1(t)&=s\,w_t(s),\\
q_{j+1}(x)&=d_j^{[x]}(s) &&(j\ge1),\\
a_{j+1}(1)&=s\,h_{0,d_j(s)}(s) &&(j\ge1),\\
a_{j+1}(t)&=s\,e(w_{a_j(t-1)}(s)) &&(j\ge1,\ t\ge2),\\
h_{j,1}(x)&=w_{a_j^{[x-1]}(c_j)}(s) &&(j\ge1).
\end{aligned}
$$

Here is the β calculation behind each line.

* $D_{j+1}R_x=(A^{[x]}D_j)U U=(A^{[x+s-1]}D_j)M M U$. The final numeral on U multiplies its composition count by s.
* $D_1 N_x=N_x M U U=W_{s^{x+1}}$ by multiplying composition counts. Likewise $D_1 W_t=W_t M U U=W_{s w_t(s)}$.
* $D_{j+1}N_x=D_j^{[x]}U U$. The x iterations start at $U=R_s$ and stay among R powers. The final U turns the resulting power into W.
* $D_{j+1}W_t=D_j W_{t-1} M M U U$, interpreting $W_0=U$. At one, $D_j U=R_{d_j(s)}$ so the two M operands first create $A^{[d_j(s)]} M$ and then its numerical value on M. Above one, the preceding W column gives $W_{a_j(t-1)}$, which the two M operands evaluate and then exponentiate.
* $(A D_j)N_x=D_j^{[x]}M M$. The first call produces $W_{c_j}$, the remaining $x-1$ calls update its subscript, and M reads it out.

These inductions define each new row using only previous rows and finite iterations. All weights used as numerical inputs or R subscripts remain at least s. The W column admits every positive subscript.

### Finishing the round

Write $E_t N_x=N_{u_t(x)}$ for $t\ge1$. Then

$$
u_1(x)=w_{c_x}(s),\qquad u_{t+1}=\Phi(u_t),
$$

since $E_1 N_x=D_x M M=W_{c_x} M$. The complete index after three updates is

$$
\begin{aligned}
v&=u_1^{[s-1]}(e(u_s(s))),\\
y&=e^{[4s-7]}(h_{0,sv}(s)),\\
z&=u_{s-1}^{[s-1]}(y),\\
b(s)&=u_s^{[z]}(s).
\end{aligned}
$$

To see why, let $[M]_k$ denote k successive operands. Each descent from $E_i E_{i+1}$ to $E_{i-1} E_i$ contributes four trailing M operands. Hence

$$
E_{s-1} E_s=B E_1[M]_{4s-4}=E_1^{[s]} U U[M]_{4s-5}.
$$

Now $E_1 U=E_s M M$, so $E_1^{[s]}U=N_v$. The next U gives $R_{sv}$. Two M operands produce $N_{h_{0,sv}(s)}$, and $4s-7$ more give $N_y$. This works even at $s=2$, with one such operand left. The other $s-1$ calls of $E_{s-1}$ in $M E_{s-1} E_s$ yield $N_z$. Supplying $E_s$ and M gives $N_{b(s)}$.

Start the next round at this new numeral. The source supplies n updates in total, so a positive multiple of three returns index $b^{[n/3]}(n)$. The other inputs from two end at a normalizable intermediate value. Zero gives zero, and one gives $T_{C_1}$, a miss.

## Why four successive diagonals appear

Use [the hierarchy of note 167](167-landmarks.md). Write

$$
\mathcal I f(x)=f^{[x]}(x),\qquad P_0(x)=x+1,\qquad
P_{i+1}(x)=(\mathcal I^{[x]}P_i)(x).
$$

Thus $P_i=F_{\omega\cdot i}$, with $P_1$ the ordinary Ackermann diagonal. Let $g_i=\mathcal I^{[i]} P_3$. The reference functions are strictly increasing, and the functions from $F_1$ upward at least double on arguments at least two. Work at $s\ge8$ throughout the estimates.

The source performs the following four operations.

1. Choose the height of the $h_{0,t}$ ladder from the argument to $W_1$.
2. Choose the height of the W ladder from a weight in the last column of the table.
3. Choose the height of the $h_{j,t}$ ladder from a weight in the middle column.
4. Choose the height of the $u_t$ ladder from the current seed s.

The index j of the table contributes many iterations of the third operation. The upper bound will show why this is still only four diagonals.

### Lower bound

A useful elementary rule concerns ladders $f_{i+1}=\Phi(f_i)$ on $x\ge s$. If $f_i$ doubles and bounds an increasing reference f from below, then $f_{i+1}$ doubles and $f_{i+2}\ge\mathcal I f$. Indeed the first $x-2$ doublings from s reach x, so $f_{i+1}(x)\ge f^{[2]}(x)$. In the x calls of $f_{i+1}$ from s, the first half of the resulting $2x$ calls of f can reach x if f doubles. For $f=P_0$ the same conclusion follows because x successor steps suffice. Thus

$$
f_{i+2k}(x)\ge(\mathcal I^{[k]} f)(x).
$$

An extra step suffices to read this height at s even when $x>s$. In $f_{i+2x+1}(s)$ the first call reaches at least $(\mathcal I^{[x]} f)(s)\ge x$, and the second can start from there. Consequently $f_{i+t}(s)\ge P_{j+1}(x)$ if $f=P_j$ and $t\ge2x+1$. The argument uses monotonicity of the reference functions. The actual calls can only increase the running argument.

Apply this to $h_{0,0}$ with $f=P_0$. Since $sx\ge2x+1$, we obtain $w_1(x)\ge P_1(x)$. Applying it again gives

$$
w_t(s)\ge P_2(x)\qquad(t\ge2x+2).
$$

Each w row doubles, and $w_t(s)\ge 2^t s$ by induction from its recursion. Therefore $a_j(t)\ge st$ for $t\ge j$. The base follows from $a_1(t)=s w_t(s)$, and for $t\ge j+1$ the recursion uses $a_j(t-1)\ge s(t-1)\ge t$.

For every j we have $c_j\ge\max(j,s)$, $h_{j,1}(x)\ge P_2(x)$ for $j\ge1$ and

$$
d_{j+1}(r)\ge 2P_3(x)+2\qquad(r\ge 2x+2,\ j\ge1).
$$

Here is the simultaneous induction in detail. Start with $c_1=s^{s+1}$ and $c_2=d_1^{[s]}(s)\ge s$, since $h_{0,t}(s)\ge 2^{t+1}s$ and $d_1$ doubles. Given $c_j$, the subscript $a_j^{[x-1]}(c_j)$ is at least $s^{x-1} c_j\ge2x+2$. This gives the $P_2$ estimate for $h_{j,1}$ and proves doubling there. The ladder starting at this row proves the $P_3$ estimate for $d_{j+1}$, with the factor and margin supplied by the last exponential. Also $d_{j+1}(s)\ge 2c_j+2$ since $h_{j,1}(s)\ge c_j$ and a ladder increases at s. Thus in

$$
c_{j+2}=d_{j+1}^{[s]}(s)
$$

the first application supplies the margin and each of the remaining $s-1$ applications pays for a call of $P_3$ while preserving the margin. This proves $c_{j+2}\ge P_3^{[s-1]}(c_j)$ and in particular the required lower bound at $j+2$.

Now $c_x\ge P_3^{[(s-1)\lfloor(x-1)/2\rfloor]}(s)$, with at least $2x+1$ applications for $x\ge s\ge8$. Spend x reaching x, another x on $g_1(x)$ and one more doubling. This proves $u_1(x)\ge2g_1(x)$. All the u rows double. We claim

$$
u_t(y)\ge 2g_t(x)\qquad(y\ge2x,\ x\ge s,\ t\ge1).
$$

In the successor step use the first x calls to reach $2x$ and the next x to simulate the reference calls with the same factor two. Hence $z\ge2(s+1)$ by the displayed round formulas and doubling, so

$$
b(s)=u_s^{[z]}(s)\ge 2g_{s+1}(s+1)=2P_4(s+1).
$$

### Upper bound

Keep $F_i=\mathcal I^{[i]}P_0$ for finite i. On $x\ge s\ge8$ the elementary operations $x^s$, $s\,s^x$, $sx$ and $s^x$ each fit in one $F_3$ call. If a row is bounded by an increasing function f at least $F_3$, one application of $\Phi$ costs at most $\mathcal I^{[2]} f$. Indeed $x+1$ calls to f suffice and $\mathcal I^{[2]} f$ supplies at least that many. The same proof works with a **running bound** $Y\ge x$ when a fixed threshold must be respected. Start the bound at Y, use at most Y iterations, and keep each new bound above the threshold.

It follows that $h_{0,t}(x)\le F_{3+2t}(x)$ and $w_1(x)\le P_1^{[2]}(x)$, since $P_1(x)>3+2sx$. Thus $w_t(x)\le (\mathcal I^{[2t]}P_1)(x)$. For $s,t\le Y$ we obtain

$$
w_t(s)\le P_2^{[2]}(Y),
$$

since the second $P_2$ starts above $2Y$. For $j\le t\le Y$ and $Y\ge s$ the table recursion now gives $a_j(t)\le P_2^{[3j]}(Y)$. A recursive call decreases both t and j. Only the branch starting from $a_1$ is used. Each return costs two $P_2$ calls for the w row and one for the arithmetic. **The exceptional line $a_{j+1}(1)$ is never needed here.**

Take $Y\ge\max(x,c_j,s)$ for $j\ge1$. Since $c_j\ge j$, every successive argument in $a_j^{[x-1]}(c_j)$ lies in the preceding range, updating Y as necessary. This gives
$$
h_{j,1}(x)\le P_2^{[3Y^2+2]}(Y)\le(\mathcal I^{[2]} P_2)(Y).
$$
Two calls of $\mathcal I P_2$ already cover the polynomial repetition count. Therefore $h_{j,t}(x)\le(\mathcal I^{[2t]}P_2)(Y)$ for $t\ge1$. Taking $Y\ge\max(r,c_j,s)$,

$$
d_{j+1}(r)\le P_3^{[2]}(Y).
$$

Indeed $2(r+s-1)\le4Y$, and the last elementary operation costs at most one more successor row. The second $P_3$ starts above $4Y+1$. The same bound for $d_1$ needs only $Y\ge\max(r,s)$ by the finite $h_{0,t}$ estimate.

Starting at $c_1$ and $c_2$, the recurrence for $c_{j+2}$ consequently gives $c_x\le P_3^{[2sx]}(x)$ for $x\ge s$. Each increase of two in j costs at most $2s$ calls of $P_3$ on a bound that already covers $c_j$. Hence $u_1(x)\le P_3^{[2sx+1]}(x)$.

Here we change the scale once, using $f(x)=16x^2$. For every $t\ge1$,

$$
f(u_t(x))\le g_t(f(x)).
$$

At one the $f(x)$ calls of $P_3$ easily cover $2sx+1$ calls and one more for the factor and square. At a successor, simulate the x iterations on this same scale. The final exponential fits in one more call since $f(s^y)\le P_3(f(y))$ for $y\ge s$. There are at least $x+1$ calls available. In particular we need only **one** successor row for each new u row.

To bound the finite readout put $p=g_s(f(s))$. This covers $f(u_s(s))$. The exponential and $s-1$ more calls in v cost s calls of $g_{s-1}$, still on the f scale. For $h_{0,sv}(s)$ one more suffices since $3+2sv<f(v)$ and $P_1(f(v))$ covers the finite row, with the outer f easily covered by $P_3(f(v))$. The $4s-7$ exponentials and $s-1$ remaining $u_{s-1}$ calls then give
$$
 f(z)\le g_{s-1}^{[6s]}(p)<g_s(p).
$$

Finally $q=g_s(p)$ covers z and $f(s)$, so $f(b(s))\le g_s^{[z]}(f(s))\le g_{s+1}(q)$. Since $g_s(s+2)>f(s)$, we have $g_{s+1}(s+2)=g_s^{[s+2]}(s+2)>q$. This proves

$$
16b(s)^2<P_4(s+2).
$$

## The running record and a larger family

The one-round inequalities preserve margins. Starting at $v\ge8$, the first lower call puts us above $P_4(v+1)$, and every later call dominates another $P_4$ application. For the upper bound we have $b(v)+2<P_4(v+2)$, so the two-unit allowance survives through all later calls. At a positive hit n there are $n/3$ rounds starting at n. The preceding hits have fewer rounds, and the finite initial exceptions are eventually absorbed. This proves the claimed window. Measured in calls to $P_4$ starting at **the cutoff N**, the depth is exactly $n/3$ at $N=n,n+1$ and $n/3-1$ at $N=n+2$ on the tail.

The same proof works with the [independent tree clocks and seeds](479-rounds.md) of the form
$$
\lambda m.\left(Q_1(Q_2(\cdots(Q_d\,S)\cdots))\right)V,
$$
where $d\ge1$ and each $Q_i,V$ is a nonempty application tree of m. At $n\ge2$ write $h(n)$ for the product of the clock indices and $v(n)$ for the seed index, evaluating a tree application of indices a and b as $b^a$. Both are strictly increasing, and $3\mid h(n)$ exactly when $3\mid n$. The numerical answer on that progression is $b^{[h(n)/3]}(v(n))$. At one the effective count and seed equal one. At zero each tree gives $C_0$ or I, so the computation either returns the seed or applies S once to it. Both choices normalize. On the tail, replace $n+1,n+2,r$ in the window by $v(n)+1,v(n)+2,h(n)/3$. This is an algorithm for assigning a depth to infinitely many programs. A composite seed buys depth $h(n)/3$ at **all three** cutoffs, since eventually $N<v(n)<v(n)+2<P_4(N)$ by primitive recursiveness of the seed.

## Checks and limitations

Run `python3 constructions37.py`. The [checker](../constructions37.py) verifies the source and rank, the small boundary cases and symbolic β identities with opaque variables. It also checks the tree family recognizer and the numerical margins used in the induction. None of these tests expands the first large answer. The unbounded arguments are mathematical proofs. This is a new upper bound on the program length needed for these targets, with no assertion of minimality or of a new overall champion.
