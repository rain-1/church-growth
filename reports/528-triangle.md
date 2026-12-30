# 528. One pair of parentheses separates the identity from a tower

After [the six methods of 521](521-erasure.md) the first two 38-bit survivors had the same shape. Move one pair of parentheses in their update and the numerical function changes from identity to iterated exponentiation.

Use $M=C_n=\lambda f x.f^{[n]}x$, $K a b=a$ and $D a=a a$. Supply M freely. Brackets mean iteration. Only a literal $C_k$ in full normal-order β-normal form scores k. No η is allowed. Set

$$
 Y_0=X_0=K M,\qquad
 Y_{i+1}b=b(Y_i b),\qquad
 X_{i+1}b=b\,X_i\,b .
$$

Write $f_n(t)=n^{t^n}$ and $g(t)=t^t$. These four programs **normalize on every input**. At zero all four return $C_0$. Here are their positive-input results.

| Rank | BLC | Applied source | Positive input |
|---:|---|---|---|
| 24688147 | `00010001101001011000000110011101000110` | $D Y_n$ | score $f_n^{[n]}(n)$ |
| 24688160 | `00010001101001011000000101101101000110` | $D X_n$ | score n |
| 28383566 | `00010101100000011001110100011000011010` | $Y_n D$ | score $g^{[n]}(n)$ |
| 28383631 | `00010101100000010110110100011000011010` | $X_n D$ | $M D$, a miss |

For example the first two are

~~~text
λm.(λa.a a) (m (λa b.b (a b)) (λa.m))
λm.(λa.a a) (m (λa b.b a b)   (λa.m))
~~~

At two the first program scores $2^{256}$ while the second scores 2. At the same input the third scores 256. The fourth scores only at zero.

## Iterating at a closed seed

More generally use any positive numeral A in the seed $K A$, writing $Y_i^A,X_i^A$ for the resulting operators. Every $Y_p^A b=b^{[p]}A$. In particular for $A=C_a$,

$$
 Y_p^A C_t=C_{a^{t^p}} .
$$

For each of the p calls of $C_t$, raise the current index to t. These are precisely the operators discovered in [525](525-survive.md). Now $Y_n^M Y_n^M$ iterates $Y_n^M$ itself n times starting at M. And $Y_n^M D$ repeatedly squares by self-application, which acts by g on indices. This proves both formulas. More generally $Y_p^A$ applied to any operator preserving positive numerals gives a positive numeral.

## A triangular multiplication law

Fix positive numerals A and B. For each positive numeral N and every $i\ge0$, $X_i^A N=A$. At zero the seed discards the argument. Each subsequent update gives $N X_{i-1}^A N$, one or more applications of the preceding constant-on-numerals operator starting at N. Also $X_i^A I=A$ since the update applied to I simply passes I to its predecessor.

For $i,j\ge1$,

$$
 \boxed{X_i^A X_j^B=
 \begin{cases}
 A & i\le j,\\
 B X_j^B & i>j.
 \end{cases}}
$$

First extend the first branch to $i=0$ and all $j\ge0$ by the constant seed. For $1\le i\le j$, expand twice.

$$
 X_i^A X_j^B
 =X_j^B X_{i-1}^A X_j^B
 =X_{i-1}^A X_{j-1}^B X_{i-1}^A X_j^B
 =A X_{i-1}^A X_j^B .
$$

The last step uses induction on i at the smaller pair. A applies $X_{i-1}^A$ at least once to $X_j^B$. The first application gives A by the same induction at $(i-1,j)$, and each later one preserves A. This proves the first branch. If $i>j$, expand just once. The result is $X_j^B X_{i-1}^A X_j^B=B X_j^B$ by the branch already proved. This last result is a normalizing power, since every positive-height X sends a fresh variable to a neutral term with normalizing operands and continues to do so on iteration.

The diagonal therefore returns the left seed. The last row uses $X_n^M D=X_{n-1}^M X_{n-1}^M D=M D$. Its normal form has one binder with variable head, so it misses. Also $X_i^A K=X_{i-1}^A$ for $i>0$.

## Comparing the running maxima, including the missing even inputs

Let $U_1(n)=n$ and $U_{j+1}(n)=n^{U_j(n)}$. For $n\ge2$,

$$
 U_{n+2}(n)\le f_n^{[n]}(n)<U_{n+3}(n).
$$

For the lower bound the first update gives $U_3$ and every later update adds at least one layer. For the upper bound put $t_r=f_n^{[r]}(n)$. Maintain $t_r^n\le U_{r+3}(n)/(2n)$. The base follows from $2n\cdot n^n\le n^{n^n}$. Writing $u=U_{r+3}(n)$ gives $t_{r+1}^n=n^{n t_r^n}\le n^{u/2}\le n^u/(2n)$.

Write $R_j(N)$ for the largest score at rank j up through input N, including $-1$ as default. For **every $N\ge4$**,

$$
 R_{28383631}(N)=0
 <R_{24688160}(N)=N
 <R_{28383566}(N)
 <R_{24688147}(N)
 <R_{24667191}(N).
$$

The first four records follow from the exact formulas and monotonicity. For $t\ge n\ge2$ we have $t<g(t)<f_n(t)$ because $t<n^{t^{n-1}}$. For the final comparison the latest odd input a is N or $N-1$. By [522](522-capture.md) the score there exceeds $U_{3a}(a)$. Even at $a=N-1$, $U_{j+1}(a)\ge4U_j(N)$ for every $j\ge1$. Start with $a^a\ge4N$, then use $a^{4x}\ge N^{2x}\ge4N^x$. Finally $3a\ge N+4$. The even-input divergence of rank 24667191 cannot cost it this lead.

## Replay and limitations

[triangular528.py](../triangular528.py) recognizes positive numerical application trees in the seed and nested clocks. It records the actual clock expressions so it uses the diagonal equality only when justified. If it cannot order a pair of clocks, both branches still prove normalization. It also checks applications to numerals, I, K in the predecessor case and D. The recognizer works from input one and may take a few β steps to expose a pattern. No timeout or failed observation is used to certify a result.

Run `python3 -B triangular528.py` and `python3 -B -m unittest test_triangular528`. The [four extra proofs](../results/round521/proofs528.csv) all occur at 38 bits. There were no further matches in the remaining 39–41 pools. [The finite tests](../test_triangular528.py) include unequal seeds and both sides of the triangle. The all-input comparison is a mathematical proof.
