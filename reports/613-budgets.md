# 613. Where the work goes when a probe disappears

Five [37-bit programs](../results/round606/open37.csv) already had computable ceilings. Here we put all five below $L=F_{\omega\cdot2}$ eventually. Three have exact, elementary numerical laws. One performs iterated self-powers on a probe it will never actually receive.

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_j$ earns j. Keep the highest j through cutoff N starting at $-1$. Use $I x=x$, $K x y=x$, $D x=x x$ and $R x y=y x$. The first four programs start at $X_0=M$, take $X_{i+1}=S X_i$ and have the indicated readout. The claims in the last column hold for $n\ge3$.

| Rank | Update or definition | Readout | Result |
|---:|---|---|---|
| 17228250 | $S a b=a\,M\,b\,D$ | $X_n$ | Always finishes, never scores |
| 17260556 | $S a=M(a M)R$ | $X_n$ | Always finishes, numerical record below L |
| 17784445 | $S a b=a(K b)(b a)$ | $X_n M$ | n |
| 17785365 | $S a=a A$, $A b c=c b I$ | $X_n M$ | n on multiples of four, misses otherwise |
| 18891428 | $H a b=a(K b)a b$ | $H(H H)M$ | $n^n$ |

## A probe we can add and then remove

At **17228250** first compute $Y_i=X_i M$. Then $Y_0=M M=C_{n^n}$ and $Y_{i+1}=Y_i M D$. In particular $Y_1=[D]_{p_1}$ for $p_1=n^{n^n}$, writing $[D]_r=\lambda x.D^{[r]}x$. For $d(t)=t^t$,

$$Y_i=[D]_{p_i},\qquad p_{i+1}=d^{[p_i]}(n),\qquad i\ge1.$$

Each D on a numeral performs d. The resulting numeral applied to D builds the next power. But the actual answer is $\lambda b.Y_{n-1} b D$. Repeated duplication of the variable b leaves its head rigid. This gives exactly one leading lambda and a miss. See also [the guarded program](612-guards.md), where adding one operand suffices to expose a different self-power recurrence.

## Two erasures

At **17784445** the two relevant equations are $M(K b)=K b$ and $I(K b)=K b$. The very first step gives I and every subsequent one leaves I in place. The copy of a inside $b a$ is immediately erased. The final M is returned intact.

At **18891428** put $J=H H$. Expanding twice gives $J y=y(K y)H y$. Hence

$$J(K M)=M H(K M)=H^{[n]}(K M).$$

Now $H(K M)b=M(K M)b=M$ so $K M$ is fixed. Finally $H J M=J(K M)J M=M M=C_{n^n}$.

## A four-cycle after the second step

At **17785365** put $Y=A I$ and $W_j=A^{[j]} A$. The first two states are $[A]_n$ and $W_n$. We have $W_j I=Y$ for all j by dropping one level, and $W_j A=A W_{j-1} I=W_{j-1} I=Y$ for positive j. Starting at the third step we therefore have

$$Y\ \longrightarrow\ I\ \longrightarrow\ A\ \longrightarrow\ W_1\ \longrightarrow\ Y.$$

Only I returns a numeral on M. Indeed $Y M=M I I=I$, $A M=\lambda c.c M I$, and $W_1 M=M A I=A^{[n]} I$ again has a single binder with variable head.

## Reversing a power

At **17260556** put $Z_j=R^{[j]}M$. Use [the reversal blocks](601-applications.md#three-arrangements-of-reversal) with the proof of [closure](300-clocks.md#two-reversal-updates). Ordinary blocks are numerals of index at least two or $[Z_j]_p$ with $j,p>0$. Also allow $[R]_p$ as a suspended operation.

* Applying either kind to M gives an ordinary block. The suspension gives $Z_p$ and ordinary blocks are closed under application.
* Applying M to this result raises a numerical index to the power n or multiplies a composition count by n.
* Applying the result to R either gives a suspension or uses $Z_j R=Z_j$ for the innermost application and ordinary closure for the rest.

This proves normalization. Expanding a suspension on a variable gives nested reversals, never a Church numeral. A positive block is a nonempty appender, also a miss. Numerical blocks carry their score explicitly.

For example, at two the first update gives $[R]_{16}$. The second gives $Z_{16}(Z_{16} R)=Z_{16} Z_{16}=M M=C_4$. In fact $Z_j Z_j=Z_j Z_{j-1}=Z_{j-1} Z_{j-1}$ for all positive j.

An ordinary product uses at most a fixed number of successor rows per cell of a table indexed by pairs of heights. Applying $Z_j$ to a lower argument uses only lower products, then applying any block to a top argument uses that case. The [block budget](601-applications.md) therefore bounds one application on unary data of size x by $F_{\omega+1}(x)$ eventually. The fixed number of operations per step followed by n updates costs at most $F_{\omega+c}$ for fixed finite c. This is eventually below L in [our convention](167-landmarks.md), even after taking running maxima and absorbing the finite prefix.

## Replay

Run **python3 -B budget613.py** to compare independent source terms with their ranks and check small β reductions. The recognizer covers these five exact templates. The unbounded arguments are handwritten.
