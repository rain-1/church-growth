# 483. How many polynomials in ω do we see before ω^ω?

> **Update.** [Note 488](488-jump.md) settles the strict column, proves the total winner through 35 and improves the bounds for linear targets. The [calculator](../omega_trace.py) now uses that table. The original estimates below are preserved.

**Infinitely many rows. Very few changes in the number of bits needed to beat them.** In the unrestricted race, going from 32 to 33 bits crosses the whole interval from $\omega+1$ through $\omega^2+\omega$. In the strict race, a single 41-bit program visits every fixed polynomial on its way down, given a sufficiently large input. We can say exactly when each one first appears below the starting row.

## The rows and the records

Every ordinal below $\omega^\omega$ has a unique polynomial form, ignoring leading zeros,

$$
\omega^d\cdot a_d+\cdots+\omega\cdot a_1+a_0.
$$

The coefficients are natural numbers on the **right**. There are countably infinitely many choices. Just the linear polynomials already include all the blocks $\omega+k$, $\omega\cdot2+k$, $\omega\cdot3+k$, and so on. With degree at most d and coefficients at most c there are $(c+1)^{d+1}$ choices including zero. Subtract $c+1$ to count only the nonconstant ones.

Use [our hierarchy](167-landmarks.md), with brackets counting iterations.

$$
F_0(x)=x+1,\qquad F_{\beta+1}(x)=F_\beta^{[x]}(x),\qquad
F_{\beta+\omega^{j+1}}(x)=F_{\beta+\omega^j\cdot x}(x).
$$

The last rule splits off **one copy of the last power** in descending order. At the next boundary $F_{\omega^\omega}(x)=F_{\omega^x}(x)$. For any fixed $\alpha<\beta<\omega^\omega$, eventually $F_\alpha(n)<F_\beta(n)$. We give a proof below. At a particular input even different rows can give the same number.

Give a closed BLC program P the free input $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction without η. Write $R_P(N)$ for the largest literal Church index returned through N, starting at $-1$. A miss or divergence leaves the record unchanged. **Unrestricted** accepts any program. **Total** requires a normal form on every input. **Strict** requires a numeral every time.

For a fixed target $\alpha$, ask for the **least number of program bits** that buys $R_P(N)>F_\alpha(N)$ for every sufficiently large N. A single integer below means an exact minimum under the published census. A range gives proved bounds.

| Target $\alpha$ | Unrestricted | Total | Strict |
|---|---:|---:|---:|
| $\omega$ | 29 | 29 | 33 |
| $\omega+1$ | 33 | 33 | 37 |
| $\omega+k$ for finite $k\ge2$ | 33 | 33–34 | 39–41 |
| $\omega\cdot2$ | 33 | 34 | 39–41 |
| $\omega\cdot2<\alpha\le\omega^2+\omega$ | 33 | 35–41 | 39–41 |
| $\omega^2+\omega+1$ | 35–37 | 35–41 | 39–41 |
| $\omega^2+\omega+1<\alpha<\omega^\omega$ | 35–41 | 35–41 | 39–41 |

For instance, a target of $\omega\cdot10^{100}+7$ still costs exactly 33 bits in the first column. The input from which we win can depend on that enormous coefficient.

### Why there are so few changes

* Through 28 bits [all records have primitive recursive bounds](276-budget.md). At 29 the [one-leaf feedback program](277-feedback.md) is total and beats $F_\omega$. Its next level, at 33, is total and beats $F_{\omega+1}$.
* Through 32 bits [J wins][champ]. Its [exact depth](478-diagonal.md) in calls of $A=F_\omega$ is at most $N/3$, less than the N calls in $F_{\omega+1}(N)$. Then [D at 33](306-reset.md) beats $F_{\omega^2+\omega}$, even counting the five missed inputs between hits. This proves the whole 33-bit interval by eventual comparison of fixed rows.
* Through 34 bits [only two programs](302-census.md) beat $F_{\omega\cdot2}$. D diverges on infinitely many inputs. [B at 34](297-fixed.md) is total but falls below $F_{\omega\cdot2+1}$. D falls below $F_{\omega^2+\omega+1}$, which [Square and Clock at 37](306-reset.md) beat. In particular **34 is never the unrestricted minimum** for a nonconstant polynomial target.
* The [strict leader through 32](31-leaders.md) is primitive recursive. The [winner through 36](53-ceiling.md) and [winner through 38](84-ceiling38.md) lie respectively between one and two calls of $F_\omega$ and of $F_{\omega+1}$ by [note 167](167-landmarks.md). The [41-bit witness](172-minimum.md) beats each fixed row.

So among nonconstant polynomials we see **3 to 9 distinct minimum lengths** unrestricted, **4 to 10** total and **3 to 5** strict. For instance the strict possibilities are just 33, 37, 39, 40 and 41. The first two and last are necessary. This counts changes in the budget needed to pass targets. There can be many different growth laws between two successive reference rows.

**Why 41 must actually occur in the strict column.** In any column the minima are nondecreasing and bounded by 41. Suppose their maximum is b. For each d choose a program of at most b bits beating $F_{\omega^d}$. There are finitely many such programs, so one works at unboundedly many degrees. It beats every fixed polynomial row by eventual comparison. Conversely any such program bounds every minimum. Thus the last minimum is *exactly* the cost of a single program winning against all fixed polynomials. By [the strict census argument](172-minimum.md) that cost is 41. The argument does not locate the first row that costs 41.

## The first descent inside 41 bits

Here is the strict program, [rank 212276627](162-transformers.md).

~~~text
H = λh f y. y h f y
R = λn. n H n n n
00010101011000000001010110111011010101010
~~~

Fix $n\ge2$. The [exact numerical recurrence](162-transformers.md) starts at $g_n(x)=x^n$, with
$$
(T_0 f)(x)=f^{[n^x]}(x),\qquad (T_{j+1}f)(x)=(T_j^{[x]}f)(x).
$$
Indeed $C_x C_n$ supplies $n^x$, so $H C_n$ acts as $T_0$. Each further H repeats the preceding transformer x times on a function, then applies the result to x. The output index is $(T_{n-1}g_n)(n)$. Inputs zero and one give $C_0$ and $C_1$.

Label these arithmetic calls $E_\alpha$, keeping n fixed. Start at $E_0=g_n$, use $E_{\beta+1}(x)=E_\beta^{[n^x]}(x)$, and use the same limit rule as F. Inductively $T_j E_\beta=E_{\beta+\omega^j}$ whenever the power appends in descending order. At level zero this is the successor rule. At the next level x repetitions append x copies of the previous power. This proves the label identity and gives a finite evaluation by induction on the level. R starts at $E_{\omega^{n-1}}(n)$.

The labels describe real growth. For $x\ge n\ge2$, $E_\alpha(x)>F_\alpha(x)$ by induction, since $x^n>x+1$ and $n^x\ge x$. In fact for infinite polynomial $\alpha$ and $x\ge n\ge6$,
$$
F_\alpha(x)<E_\alpha(x)<F_\alpha^{[2]}(x).
$$
For the first power use the [estimate for $T_jg_n$](167-landmarks.md) with $j\ge1$. Each subsequent power preserves the bound by the transfer lemma there, since the current reference row dominates $F_5$ on this tail. This last assertion follows already from $F_\omega(x)=F_x(x)$ and the fact that appending a power increases the function on this tail.

### How to walk down

Follow the first nested call in the arithmetic recurrence, stopping the instant we reach the base. At a successor the first call still takes argument n. At a limit we also keep n. Thus the walk is identical for E and F. For input three it is

$$
\begin{aligned}
\omega^2 &\to \omega\cdot3\\
 &\to \omega\cdot2+3 \to \omega\cdot2+2 \to \omega\cdot2+1 \to \omega\cdot2\\
 &\to \omega+3 \to \omega+2 \to \omega+1 \to \omega\\
 &\to 3 \to 2 \to 1 \to 0 .
\end{aligned}
$$

There are 13 distinct rows below the start. Some consecutive values agree, for example $F_{\omega^2}(3)=F_{\omega\cdot3}(3)$.

Give $\omega^i$ weight $w_i$ with $w_0=1$ and $w_{i+1}=n w_i+1$. The sum of coefficient times weight drops by **exactly one** at every step. A successor removes one unit. A limit exchanges one $w_{i+1}$ for n copies of $w_i$. Thus from $\omega^d$ we visit $w_d$ different rows strictly below the start, including zero. In R this is

$$
\boxed{w_{n-1}=1+n+\cdots+n^{n-1}=\frac{n^n-1}{n-1}}.
$$

Precisely $n+1$ of these are constants, from n down to zero. To count distinct **values**, change the weights to $n^i$. Now a limit preserves the sum, and a successor lowers it by one. Limits preserve the answer and successors strictly decrease it since they replace at least two iterations of a function above the identity by one. Hence there are $n^{n-1}+1$ distinct values, the same count with or without the starting row since the first step is a limit.

| Input | Start | Rows below start | Nonconstant rows below start | Different values |
|---:|---|---:|---:|---:|
| 2 | $\omega$ | 3 | 0 | 3 |
| 3 | $\omega^2$ | 13 | 9 | 10 |
| 4 | $\omega^3$ | 85 | 80 | 65 |
| 5 | $\omega^4$ | 781 | 775 | 626 |
| 6 | $\omega^5$ | 9,331 | 9,324 | 7,777 |
| 10 | $\omega^9$ | 1,111,111,111 | 1,111,111,100 | 1,000,000,001 |

There is a particularly simple landmark. To get from $\omega^d$ down to $\omega^{d-1}$ takes exactly $w_d-w_{d-1}=n^d$ steps. At input ten, the **billionth step** lands exactly on $\omega^8$.

For the reference $F_{\omega^\omega}(n)$ itself, the first step reaches $\omega^n$. Thus there are $1+w_n$ rows strictly below $\omega^\omega$ on its initial branch, **55,988** at six. We count neither β contractions nor the rest of the recursion tree. After the first base call returns, later arguments can be much larger.

### Which rows appear?

Below $\omega^d$, use d coefficient slots, constant first. The exact test is

* every coefficient is at most n, and
* if one equals n, all coefficients of lower degree are zero.

Indeed a step operates on the lowest occupied slot. It reduces that coefficient by one and, for a limit, writes n immediately below it. This preserves the test. Conversely there are $n^d$ tuples using digits strictly below n. Placing n in slot i gives $n^{d-i-1}$ further tuples, since the lower digits must vanish. Together these give exactly $w_d$, so none are missing.

Hence **any finite list of fixed polynomials occurs together on every sufficiently late first descent**. Take n at least two larger than the maximum degree and strictly larger than all the coefficients. To prove eventual comparison for $\alpha<\beta$, include $\alpha,\alpha+1,\beta$ on the same descent. Ordinals decrease, and at least the step from $\alpha+1$ to $\alpha$ strictly decreases the answer. This argument works for each pair with its own threshold.

For example $\omega^2\cdot2+\omega\cdot3+5$ first appears strictly below the start at input five. Its remaining weight is $2\cdot31+3\cdot6+5=85$, so it appears after $781-85=696$ steps. At six it appears after 9,219 steps. To go backwards from a step number subtract it from the starting weight and divide greedily by the weights in descending order. A digit n forces remainder zero since $w_{i+1}=n w_i+1$.

## Making any fixed row into a program

We can also compute $F_\alpha$ **exactly**, with a separate strict program for each polynomial. Use

~~~text
S = λm f x. f (m f x)
V = λg x. x g x
U₀ = V
Uⱼ₊₁ = H Uⱼ
~~~

Begin with S. Read powers from largest exponent to smallest. For each copy of $\omega^j$ wrap the program so far in one application of $U_j$. For instance $\omega\cdot2+1$ gives $V\,((H\,V)\,((H\,V)\,S))$.

S is Church successor. V makes x iterations from x. Applying H to any such transformer repeats it x times on the previous program, then supplies x. The same induction as for E, now with the reference base and clock, proves the exact F equations. At zero, zero iterations give the starting argument in V and the starting function in H. This is valid on every input by β alone. With literal inlining, S, V and H cost 24, 15 and 23 bits, so the construction costs $24+\sum_j(17+25j)a_j$ bits. No minimality is intended. The single 76-bit term $\lambda m.m\,H\,V\,S\,m$ computes $F_{\omega^\omega}$ exactly by letting m choose the exponent.

## Replay and status

[The calculator](../omega_trace.py) takes coefficients from lowest to highest. [Tests](../test_omega_trace.py) compare the direct descent with both directions of the weight calculation through input six, exercise the threshold table and check small compiled terms by full numeral observation.

~~~sh
python3 omega_trace.py 5 --row 5,3,2 --step 696
python3 omega_trace.py 6 --row 0,1,1 --blc
python3 omega_trace.py 10 --step 1000000000
python3 -m unittest test_omega_trace test_landmarks test_reversal32 test_round_depth
~~~

The descent and compiler are hand proofs independent of any exhaustive search. The source minima reuse the earlier computer-assisted censuses, including their assumptions. The tests check the implementation and examples. They do not establish completeness of those censuses or give a Lean verification.

[champ]: https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md
