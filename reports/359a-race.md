# 359a. Two ways to spend the same four bits

> [359b](359b-linear.md) also separates the quadratic clock from the two linear programs, starting at eleven.

For full β-normalization without η, take a positive Church input $C_n=\lambda f x.f^{[n]}x$ and count the output numeral's index. Let

$$
H=\lambda g a b y.y\,g\,g\,a\,b\,y .
$$

Read these bodies with one outer binder $\lambda m$. Each extra application to m costs four bits. The two middle programs have exactly the same size.

| Source | Body | Initial height | Answer at zero |
|---|---|---|---|
| $P$, 61 bits | $m\,H\,m\,m\,m\,m$ | $n$ | Identity |
| $S$, 65 bits | $m\,H\,m\,m\,m\,m\,m$ | $n$ | $C_0$ |
| $Q$, 65 bits | $(m\,m)\,H\,m\,m\,m\,m$ | $n^n$ | Identity |
| $T$, 69 bits | $m\,(m\,H)\,m\,m\,m\,m\,m$ | $n^2$ | $C_0$ |

[Records](../Church/Records.lean) checks P, S and T. [Race](../OrdinalBridge/Bridge/Race.lean) checks Q including this literal source.

~~~text
00010101010101101000000000010101010110111101111011101101010101010
~~~

**Theorem.** Write $p,s,q,u$ for the respective positive output indices. For every $n\ge7$,

$$
 \max_{1\le t\le n}\{p(t),s(t),u(t)\}
   < E(K(n^2)) < q(n),
\qquad K(v)=10v(v+1)+2,\quad E(v)=F_{B_v}(v).
$$

This also separates their running maxima under the score that ignores nonnumerical answers. Their zero answers make no difference. Appending one more m to Q gives a **strict** 69-bit program with the same advantage and a numeral at zero.

## One ceiling for every smaller input

A run at base t with m saves reads out as $t^{t^m}$. A final extra argument gives $t^{t^{t^m}}$. By [359](359-upper.md), a start at arbitrary height h, with the three zero arguments, uses 11 physical nodes initially, with maximum paint $10h(h+1)$. The proof uses h to bound the labels and t to bound the repetition count. Those parameters may differ. The construction of the initial assignment in [Fitting](../Church/Fitting.lean) only needs a bound on the initial labels, and [Context](../Church/Context.lean) accepts a separate multiplicity.

For P, S and T at $1\le t\le n$, both t and h are at most $n^2$. Fix the fresh index $10n^2(n^2+1)+1$ for every such run. This directly bounds every starting rank by $B_{K(n^2)}$, strictly. The request $x=K(n^2)$ gives enough room for every initial size and repetition count.

More generally, [Control](../OrdinalBridge/Bridge/Control.lean) proves that a chain of k decreases with the size bounds of [359](359-upper.md) pays for any tower of i further exponentiations starting at any $m\le k$, provided $3+2i\le x$. The first three calls of the starting row pay for the length. Whenever the current value is z with $z\ge\max(4,t)$, two calls pay for $t^z$. Indeed $t^z<(2^z)^z=2^{z^2}$ and the row already dominates exponentiation by two and squaring there. Induction uses the current orbit value as the next budget. Nine calls suffice here.

This puts all three outputs below the same value $E(K(n^2))$. For P and S alone use $K(n)$ throughout. We did not have to compare outputs of the same program at different inputs.

## Why Q clears the ceiling

The two adjacent copies of m compose the iterator at height $n^n$. At zero the convention $0^0=1$ agrees with the β-reduction. The resulting application with height one and seed zero reduces to the identity, so supplying one last $C_0$ returns $C_0$. On a positive input the two-copy termination proof gives a positive numeral $C_{q(n)}$. Supplying $C_n$ once more gives $C_{n^{q(n)}}$, strictly larger at $n\ge7$.

The lower-bound theorem in [Race](../OrdinalBridge/Bridge/Race.lean) is unconditional. Q beats **every** $E(i)$ with $2\le i\le n^n-5$ for $n\ge7$. To see this, launch the [staircase](354-launch.md) at height $n^n$ with index i and width parameter $i+3$. The height pays for the required $i+5$, the width is at most $n^n\le n^{n^n}$, and the request i is at most $n^n$. [Finite.lower](../Church/Bounds.lean) therefore applies. All these estimates refer to the same output by [uniqueness of normal forms](../OrdinalBridge/Bridge/Confluence.lean).

Finally $K(n^2)+5=10n^4+10n^2+7\le n^6\le n^n$ for $n\ge7$. This proves the claimed separation. Moving the extra argument from the very end to the very beginning changes which computation it controls. Even a third exponential at the end cannot compensate.

## Reproduction and scope

Run `cd OrdinalBridge && ./replay.sh`. The declarations `power_literal`, `power_zero`, `power_strict`, `beat_at` and `beyond_upper` have no rank premise. The theorem `compare_clocks` checks the combined comparison **given** the rank chains. The construction of those chains in [359](359-upper.md) is handwritten. This is a comparison among specified programs. It does not assert optimality among all sources at any size.
