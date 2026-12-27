# Three challengers eliminated by weak-head divergence

Three programs in the [fifth-round ledger](../results/strict42-round5.csv) fail the strict Church condition. Each has an input at which it fails to expose even the first lambda. This excludes it from the eventual running-maximum race for functions returning literal numerals everywhere.

| 42-bit row | Zero-based rank | BLC | Witness |
|---:|---:|---|---:|
| 76 | 320315718 | `000100010101011010110101000000101101110110` | 4 |
| 183 | 388123974 | `000101000110100110000110000101110111011010` | 2 |
| 285 | 393520257 | `000101011000010110000001011101010110001010` | 4 |

We apply each program to $M=C_n=\lambda f x.f^{[n]}x$, including zero. Superscripts in brackets count composition powers. In contrast, $U[V]_k$ supplies k consecutive arguments V to U, associating to the left. Write $I x=x$ and $K x y=x$.

Use deterministic call-by-name weak-head reduction, with no η rule. A full normal form of a closed term would require weak-head convergence. We use [the head-length lemma](115-spine.md) repeatedly. On a convergent term, a β contraction anywhere cannot increase the number of deterministic weak-head contractions left. An actual head contraction decreases it strictly. Also, removing trailing arguments or removing an enclosing strict context cannot increase this number when reaching that context's head requires evaluating the hole. In particular an operator $\lambda x.x V_1\cdots V_l$ forces its argument. Thus a repeated **demanded** subproblem after a paid head contraction contradicts convergence. The same applies to a chain of different subproblems with the same guarantee at every link.

## 285. A numeral creates more than enough copies

The source computes $X_n M$ where
$$
G a b=a b b,\qquad X_0=I,\qquad X_{i+1}=X_i G M.
$$
For $n\ge4$ use the identity $(G^{[s]}a)b=a[b]_{s+1}$, by induction on s. We get
$$
\begin{aligned}
X_1&=G M,\\
X_2&=M G G M=(G^{[n]}G)M=G M[M]_n=C_p,\\
X_3&=G^{[p]}M,\\
X_4&=M G[G]_p M=(G^{[n]}G)[G]_{p-1} M.
\end{aligned}
$$
In the second line $G M M=M M M$. Positive Church numeral application satisfies $C_a C_b=C_{b^a}$, so $p\ge2$ suffices regardless of its true magnitude. The leading expression $(G^{[n]}G)G$ gives $G G[G]_n$, which has the prefix $G G G$. Two head contractions reproduce that prefix exactly. Further updates and the final M only supply trailing arguments. Hence every input from four diverges.

## 183. The repeated demand has a growing exponent

Here
$$
G a=a(K(a M a)),\qquad B_r=\lambda z.G^{[r]}z,\qquad
\text{answer}=B_n B_n M.
$$

Fix even $n\ge2$. For any numeral N of even index at least two, $G N=K(N M N)$ because a positive iterate of a constant function is the same constant. Also $G(K x)=x$. Therefore $B_r M=C_q$ for every even $r\ge2$, where q is again even and at least two.

One head contraction of $G B_r$ starts the following reduction.
$$
G B_r\ \longrightarrow\ B_r(K(B_r M B_r))
\ \longrightarrow_\beta^*\ G^{[r-1]}(B_r M B_r)
\ \longrightarrow_\beta^*\ G^{[r-1]}B_{rq}.
$$
The final step uses $C_q B_r=B_{rq}$ by unfolding composition under the binder. At least one G is left. Every G forces its operand, since $G a$ puts a at the head. Thus a finite head length for $G B_r$ would give a strictly smaller one for $G B_{rq}$, with $rq$ again even and at least two. This yields an impossible infinite descent starting at $r=n$. The original $B_n B_n M$ demands this very call. In particular the witness two works without having to predict even a single value of q.

## 76. A normalization lemma exposes a loop

Use $n=4$, $q=4^4=256$, and
$$
A a b=b M a,\qquad E_i=A^{[i]} M,\qquad Z_i=A^{[i]} A.
$$
The source is $(\lambda a.a a M a a)A$. It reduces to $M M A A A=Z_q A$. For either tower, every positive level is an appender. More explicitly, for P and Q independently chosen from E and Z,
$$
P_i y=y M P_{i-1},\qquad
P_i Q_j=Q_{j-1}^{[q]}P_{i-1}\qquad (i,j>0).
$$
The second identity follows by reducing $Q_j M$ first. This is the mechanism of [the earlier coupled-loop proof](141-loop.md), here with the single builder A as seed in place of its fourth power. That change shrinks the offset in the auxiliary induction from 512 to 128.

### Which pair loops?

For odd $j\ge3$, $Z_2 Z_j$ gives $Z_{j-1}^{[q]}Z_1$. Its first inner application is
$$
Z_{j-1} Z_1=A^{[q]}Z_{j-2}=Z_{q+j-2}.
$$
The next application forces the pair $(j-1,q+j-2)$. A pair $(a,b)$ of indices above two forces $(b-1,a-1)$ by the pair identity. Two such steps subtract two from each index whenever both steps are needed. After $j-3$ steps we reach $(2,q+1)$. This target is independent of j. In particular $j=q+1$ gives a forced return to the same pair after a head contraction. Thus $Z_2 Z_3$ diverges.

### Which pair is demanded by the source?

We need $Z_2^{[2]}N$ to be numerical for **every** N of even index at least four. We use two facts from [note 140](140-coupled.md).

1. An even number of iterations of an odd positive E level on a numeral in this class returns a numeral in the class.
2. For even $v\ge q$, $E_{v-2}^{[q]}M$ is $E_{v-3}^{[p]}$ for some even $p\ge q$.

We also need the following additional instance of the coupled induction.
$$
E_{2t+1} E_{2t+256}\ \text{is numerical for every }t\ge2.
$$
To document the finite check, use a plain $E_{2b}$ or an even power of it of count at least q as the right argument. A returned positive level b represents such a long power. Zero denotes a numeral. The [offset checker](../coupled41.py) verifies the following system in both modes.

| Operator level a for $E_{2a+1}$ | Argument level b | Output level |
|---|---|---|
| $t$ | $t+128$ | 0 |
| $t+127$ | $t$ | $t-1$ |
| $t+128$ | $t$ | 0 |
| $t$ | $t+129$ | $t+128$ |

The base at two is computed by finite recursion. For the successor, a positive argument level b asks for iteration of row $b-1$ starting at plain level a. The count is q for a plain argument and an even number at least 65,536 for a powered one, by the estimates of note 140. Iteration then uses the powered mode for positive outputs. The verifier checks the actual successor equations for both counts using diagonals, the numeral column, the induction hypothesis and already verified rows at the same parameter. For example, in the first row the first application gives $t-1$ by the second row, then zero by the third row at the preceding parameter. The remaining even count alternates back to zero. The [new dispatch](../record_negative.py) requires exactly the four indicated rows.

Now $Z_1 N=N M A=A^{[v]}$ for an even $v\ge q$. The next action gives
$$
Z_1(A^{[v]})=E_v A=E_1 E_{v-1}=E_{v-2}^{[q]}M=E_{v-3}^{[p]}.
$$
Here $E_v A=A M E_{v-1}$. On such an odd level $j=v-3$, $Z_1(E_j^{[p]})=(E_j^{[p]}M)A$ is another even power of A with count at least q, by fact 1. Hence $Z_1^{[r]}M$ at any positive even r has the form $E_j^{[p]}$ with odd $j\ge253$ and even $p\ge q$.

Consequently
$$
Z_2 N=Z_1^{[r]},\qquad
Z_2^{[2]}N=(Z_1^{[r]}M)Z_1=E_j^{[p]}Z_1
$$
for an even $r\ge q$. The first application is $E_j Z_1=Z_1 M E_{j-1}=A^{[q]} E_{j-1}=E_{q+j-1}$. Write $j=2t+1$. The second application is exactly the new coupled identity. The remaining $p-2$ applications preserve numericality by fact 1. This proves the required lemma.

Finally $Z_3 M=Z_2^{[q]}$. Each subsequent $Z_3$ on an even power of $Z_2$ gives $N Z_2$, another such power, by the lemma. Thus
$$
Z_4^{[2]} M=(Z_3^{[q]} M)Z_3=Z_2^{[r]}Z_3
$$
with even $r\ge q$. This forces the divergent $Z_2 Z_3$. For $i>4$, $Z_i^{[2]}M=(Z_{i-1}^{[q]} M)Z_{i-1}$ forces $Z_{i-1}^{[2]}M$. And the actual answer is $Z_q A=Z_{q-1} M M=Z_{q-2}^{[q]} M$, forcing the same divergence.

## Scope and replay

Run `python3 record_negative.py` in the repository root. The script compares forward β reducts of the source and the three theorem patterns. It recomputes the offset induction for row 76. It should report rows 76, 183 and 285 with witness inputs 4, 2 and 4 respectively. These are handwritten divergence arguments plus executable hypothesis checks. There is no claim of minimality for the witnesses, or of any bound on numerical answers at other inputs.
