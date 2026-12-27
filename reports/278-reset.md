# 278. A 33-bit partial function above the 37-bit strict winner

The two final arguments of [41-bit case 100](139-odd.md) hide a much
smaller program. Removing both leaves

```text
000101100001100000010110110111010
λm. m (λx. x (λa b. b a x)) m
```

Use full normal-order β-normalization without η on Church inputs $C_n$.
A numerical success must give a literal Church numeral, and we measure
its index $u(n)$. This program has **three** kinds of outcome.

| Inputs | Result |
|---|---|
| Multiples of six, including zero | Church numeral |
| Odd inputs at least three | No weak head normal form |
| One and all remaining even inputs | A nonnumerical normal form |

In the [hierarchy of note 167](167-landmarks.md), for **every** $N≥6$,

$$
\max_{0≤n≤N,\ 6\mid n}u(n)>F_{\omega^2+\omega}(N).
$$

Thus even after accounting for the five intervening inputs, the numerical
record eventually beats the [37-bit strict winner](167-landmarks.md).
The price of the shorter program is real divergence and many wrong
shapes. This comparison does not change the strict records. We claim a
lower bound, without a matching upper bound or a minimal bit length.

## What repeats after three steps

Write $T_x a b=b\,a\,x$ and $L x=x\,T_x$. The output is $L^{[n]} C_n$.
Brackets denote iteration. In each block start again with $M=C_s$ and
put $X_i=L^{[i]} M$. The important freedom is that **s changes** while
the outer iteration count stays fixed. For $s≥2$ set

$$
A=T_M,\quad U=A^{[s]},\quad B=T_U,\qquad
H_t=A^{[t]}M,\quad E_t=A^{[t]}B,\quad D_j=B^{[j]}M .
$$

Here an unapplied power means the function performing that many
iterations. $E_t$ is called $F_t$ in note 139. Then $X_1=U$, $X_2=E_s$
and, with $[M]_k$ denoting k consecutive operands,

$$
X_3=E_{s-1}^{[s]} X_2,\qquad
E_{s-1} X_2=E_1^{[s]} U\,[M]_{2s-3},\qquad E_1 U=E_s M .
$$

Indeed $E_j b=b\,E_{j-1}\,M$ for $j>0$, so $E_j E_{j+1}$ reduces to
$E_{j-1}E_j M M$. Descend to $B E_1$ and supply the first trailing M
to obtain $M E_1 U$. The third update uses
$E_s T_{X_2}=M E_{s-1} X_2$.

[Note 139](139-odd.md) proves that $X_3$ itself diverges at weak head for
every odd $s≥3$. The proof there forces $E_s M$ inside the displayed
equation. It needs no external operands. Every further $L$ demands its
argument at the head. For even $s≥2$ that note proves $X_3$ is again an
even numeral of index at least two. We give quantitative bounds on that
reset below for $s≥6$.

If a block stops after one step, $U$ reduces to
$λz b.b\,(A^{[s-1]}z)\,M$, which cannot be a numeral. After two steps
$E_s$ is an abstraction with body headed by its variable with two
operands, again nonnumerical. Their operands normalize by the finite
appender definitions. At zero the result is $C_0$. At one it is $T_{C_1}$.
These facts give the stated three-way domain.

## How to lift a growth bound with a fixed seed

Use the iteration operator $Jg(x)=g^{[x]}(x)$ and write
$P_j=F_{\omega j}$. Thus $P_0(x)=x+1$, $P_{j+1}(x)=(J^{[x]}P_j)(x)$,
$Q(x)=F_{\omega^2}(x)=P_x(x)$, and
$F_{\omega^2+\omega}(x)=(J^{[x]}Q)(x)$. All these functions are strictly
increasing on $x≥2$. Applying J to any such function above the identity
increases it by at least one, by taking at least two steps. Consequently
$P_j(x)≥x+j+1$ and the finite ladders are increasing in their level.
These facts follow directly by iteration.

Fix even $s≥6$. All indices and repetition counts used as weights below
are even and at least s. Define $Kg(x)=g^{[x]}(s)$. Suppose g maps this
even range into itself, $g(x)≥x+2$ and $g(x)≥f(x)$ for an increasing
reference function f above the identity. Then

$$
Kg(x)≥s+2x,\qquad Kg(x)≥f^{[x/2]}(x),\qquad
K^{[2]}g(x)≥Jf(x).
$$

For the second inequality the first half of the calls reaches x or
higher. For the third, in the x calls of $Kg$ from s the first $x-2$
already reach x, and two more each provide at least $x/2$ calls of f.
No monotonicity of g is assumed. By induction $K^{[t]}g$ dominates
$J^{[k]}f$ for every $t≥2k$.

## An entire omega level per swap

Write $N_x=C_x$, $R_r=A^{[r]}$. Their weights are x and r respectively.
We prove together, for every $j≥1$, that $D_j$ swaps these classes,
increases weight by at least two and satisfies

$$
D_j^{[2]} N_x=N_{w_j(x)},\qquad w_j(x)≥P_j(x).
$$

The main point is that the weight r of a power becomes a **height**
in the next half of the swap. Define

$$
(A^{[t]}D_j)N_x=N_{h_{j,t}(x)} .
$$

For $j=0$, $D_0=M$ and $h_{0,0}(x)=x^s$. For $j≥1$ we start at $t=1$
once the claim for $D_j$ has been proved. Then

$$
h_{j,1}(x)=w_j^{[x/2]}(s),\qquad
h_{j,t+1}=K h_{j,t}.
$$

The first equality uses $D_j^{[x]}M$, the second uses
$(A v)N_x=v^{[x]} M$. For positive j the first $x/2-1$ calls to
$w_j$ reach x, leaving one call to give at least $P_j(x)$.
For zero start with $x^s≥P_0(x)$. In both cases for $t≥1$,

$$
h_{j,t}(x)≥x+2t,\qquad
h_{j,t}(x)≥(J^{[k]} P_j)(x)\quad(t≥2k+1).
$$

The first bound starts at $s+2x$ or more since a double swap gains four.
Its induction uses $s+2tx≥x+2(t+1)$. The second is the fixed-seed
estimate above. In particular, if $t≥2x+2$, then

$$
h_{j,t}(s)≥(J^{[x]}P_j)(x)=P_{j+1}(x).
$$

Indeed in the s calls to $h_{j,t-1}$, the first gives at least
$(J^{[x]}P_j)(s)≥s+x$. The second can therefore use x as a lower
bound for its argument, and subsequent calls only increase it.

Now build $D_{j+1}$. On $N_x$ the answer is $R_r$ with $r≥s+2x$.
For $j=0$, $D_1 N_x=N_x M U$ gives $r=s\cdot s^x$. For positive j,
$D_{j+1} N_x=D_j^{[x]} U$ uses an even number of swaps from $R_s$.
On a power the exact rule is

$$
D_{j+1} R_r=(A^{[r]}D_j) U
          =(A^{[r+s-1]}D_j)M=N_{h_{j,r+s-1}(s)} .
$$

This gains at least two for every r by the first bound on h. After the
first half of the swap, $r+s-1≥2x+2$, so the double swap dominates
$P_{j+1}$. Starting with the $j=0$ ladder, this constructs every swap
and the next ladder in order.

## Choosing the swap level with the input

Now $E_1 N_x=D_x$, and

$$
E_1 D_x=D_x B M=U D_{x-1} U M
       =(A^{[2s-1]}D_{x-1}) M M .
$$

Hence $E_1^{[2]}N_x=N_{v(x)}$ with
$v(x)=s^{h_{x-1,2s-1}(s)}$. This is at least $P_{x-1}(x)$. In the s
calls to $h_{x-1,2s-2}$ the first reaches at least
$P_{x-1}(s)≥x$, then the second reaches $P_{x-1}(x)$. Consequently
$v(x)≥x+2$ and $v^{[2]}(x)≥P_x(x)=Q(x)$.

For $t≥2$ write $E_t N_x=N_{e_t(x)}$. Then

$$
e_2(x)=v^{[x/2]}(s)≥Q(x),\qquad e_{t+1}=K e_t .
$$

In $e_2$ the first $x/2-2$ calls already reach x since $s≥6$.
The last two give Q. Also $e_2(x)≥s+x$, so we may apply the
fixed-seed estimate. Thus $e_{s-1}$ dominates $J^{[k]}Q$ for
$2k≤s-3$.

Return to $E_{s-1} X_2$. In $E_1^{[s]} U$ the first step yields
$E_s M$, a numeral. The remaining odd number of steps leaves some
$D_q$. Three trailing M operands turn that into $R_r$, then $H_r$,
then a numeral of index at least s. Any further M operands preserve
this lower bound. Thus the first call in $X_3$ gives a numeral and
the remaining $s-1$ calls apply $e_{s-1}$ to its index. Write $b(s)$
for the reset index. In particular

$$
b(s)≥(J^{[k]} Q)(s)\quad(2k≤s-3),\qquad b(s)≥8s.
$$

For the latter bound, at least three calls remain and $Q(x)≥2x$.

## Covering even the gaps

Take the last multiple of six $n≤N$. For $N≥6$ there are $n/3≥2$
complete resets. The second begins with $y=b(n)≥8n≥2N+3$ since
$N≤n+5$. Choose $k=N$ in the second reset. This gives

$$
u(n)≥b(y)≥(J^{[N]}Q)(y)>(J^{[N]}Q)(N).
$$

This proves the claim. In particular the 37-bit strict winner is
eventually below $F_{\omega+1}^{[2]}(N)$ by note 167. Already
$P_2(N)=(J^{[N]}P_1)(N)$ dominates two calls to $J P_1=F_{\omega+1}$,
and $Q(N)≥P_2(N)$.

## Reproduction and limits

Run `python3 partial_reset.py`. The [checker](../partial_reset.py)
matches the source and its one- and two-probe variants, checks the
zero and one normal forms, the old divergence rule, the open β
identities used in the block calculation and several weight and
iteration budgets by finite differences. It prints profiles beginning
at zero, using N for numeral, X for a different normal form and D
for weak-head divergence.

```text
000101100001100000010110110111010          NXXDXDNDXDXDNDXDXDN
0001010110000110000001011011011101010      XXNDXDNDNDXDNDNDXDN
00010101011000011000000101101101110101010  NNNDNDNDNDNDNDNDNDN
```

On the common successful multiples of six, one and two trailing copies of
$C_n$ change the index u to $n^u$ and $n^{n^u}$ respectively for $n≥6$.
Both longer programs therefore inherit the same running lower bound.

For one probe on positive even inputs the first state gives $H_s$
with the probe, the second is numerical by the E argument and the
reset is numerical. In later blocks the probe is still the original
numeral $C_n$ and can be smaller than s. The qualitative argument of
[note 139](139-odd.md) works with the whole class of even indices at
least two, including for $A^{[s]} C_n$, which is an appender. For
two probes that note gives all the even answers. The profiles are
deductions from the hand proofs. They are not independent reductions
of enormous numerals or a formal verification of the inequalities.
