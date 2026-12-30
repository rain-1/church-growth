# 488. Do the champions pass through a cubic before ω^ω?

> **Update.** [Note 597](597-frontier.md) extends the unrestricted championship through 35 bits. [Note 606](606-census.md) identifies the first four through 36, updates the polynomial table and gives the new queues at 37. The counts below describe the earlier pass.

> **Scope correction.** [The strict championship audit](267-record-race.md) establishes R as the unique eventual winner among strict programs through 41 bits. The open 41-bit question below applies to the more permissive races. [The overview](529-state.md) separates these results.

**In the strict race they skip even the quadratic.** The 39-bit champion also wins through 40. Its output at n lies between two consecutive rows with indices $\omega+n-1$ and $\omega+n$. Then one 41-bit program already outruns **every** fixed polynomial in ω. There are exactly four minimum lengths for beating the infinitely many nonconstant polynomial targets.

Allowing divergence changes the picture. A quadratic already occurs at **33**. We can now prove that **the 34-bit total champion still wins through 35**. Whether a fixed cubic or quartic takes the lead in either of the more permissive races remains open.

## What counts as a jump?

Give a closed BLC program P a free input $C_n=\lambda f x.f^{[n]}x$, beginning at zero. Use full normal-order β reduction without η. Write $R_P(N)$ for the largest literal Church index returned at any input through N, starting at $-1$. Divergence and other normal forms leave this record unchanged. A **total** P must normalize on every input. A **strict** P must give a numeral every time. The **unrestricted** race admits any P.

Use [the hierarchy of note 167](167-landmarks.md), with $F_0(n)=n+1$, $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$ and a limit step replacing the last copy of $\omega^{j+1}$ by $\omega^j\cdot n$. At $\omega^\omega$ the index becomes $\omega^n$. For each **fixed** $\omega\le\alpha<\omega^\omega$, count the fewest program bits that achieve $R_P(N)>F_\alpha(N)$ at every sufficiently large N. The cutoff may depend on the target. An interval brackets an unknown minimum. These are computer-assisted conclusions under the earlier census assumptions.

| Target $\alpha$ | Unrestricted | Total | Strict |
|---|---:|---:|---:|
| $\omega$ | 29 | 29 | 33 |
| $\omega+1$ | 33 | 33 | 37 |
| $\omega+k$, finite $k\ge2$ | 33 | 33–34 | **39** |
| $\omega\cdot2$ | 33 | 34 | **41** |
| $\omega\cdot2<\alpha\le\omega\cdot4$ | 33 | **36–39** | **41** |
| $\omega\cdot4<\alpha<\omega^2$ | 33 | **36–41** | **41** |
| $\omega^2\le\alpha\le\omega^2+\omega$ | 33 | **36–41** | **41** |
| $\omega^2+\omega+1$ | 35–37 | **36–41** | **41** |
| $\omega^2+\omega+1<\alpha<\omega^\omega$ | 35–41 | **36–41** | **41** |

Consequently the number of **distinct minimum lengths** among nonconstant polynomials is **3–9 unrestricted, 4–9 total and exactly 4 strict**. In the total column the only possibilities are 29, 33, 34 and 36 through 41. At least one length beyond 34 must occur. This count measures how often the required program budget changes. It does not count how many different growth laws can fit between neighboring reference rows.

The previous [polynomial table](483-polynomials.md) proves the unchanged endpoints, including the comparison of any two fixed rows. Here are the three improvements.

### The strict jump happens in two bits

~~~text
W t a = a t a a
P m   = (λu.u u) (m W) m           39 bits
000101000110100110000001010110110101010

H h f y = y h f y
R m     = m H m m m                41 bits
00010101011000000001010110111011010101010
~~~

P shares one block of instructions. After one β step it reads $(m W)(m W)m$. The inner copy supplies a numerical function already above $F_\omega$ after the first update. The outer copy transforms the function another $n-1$ times. For $n\ge6$ its index p satisfies

$$
F_{\omega+n-1}(n)<p(n)<F_{\omega+n-1}^{[2]}(n)<F_{\omega+n}(n)=F_{\omega\cdot2}(n).
$$

It eventually beats every fixed $F_{\omega+k}$, even though its row stays one successor short of $\omega+n$. [Note 484](484-strict.md) derives the exact recurrence and audits 7,893,396 strict programs at 39 bits and 14,589,989 at 40. There is one other spelling of the winner at 40. Every other strict program through 40 has a fixed $F_{\omega+c}$ upper bound. The [winner through 38](84-ceiling38.md) falls below $F_{\omega+2}$.

R changes what can be repeated. H transforms a rule **acting on functions**. The first few levels of that process append $1,\omega,\omega^2,\omega^3,\ldots$ to a row index. The input now controls the exponent. As [derived in 162](162-transformers.md) and [bounded in 167](167-landmarks.md), for $n\ge6$ the output r satisfies

$$
F_{\omega^\omega}(n-1)<r(n)<F_{\omega^\omega}(n).
$$

Even the left side eventually beats every fixed polynomial row at n. Thus a champion confined between fixed cubic rows could neither occur through 40 nor beat this witness from 41 onward. The identity of the fastest 41-bit program is still open. Beating $F_{\omega^\omega}(n)$ at the **same input** is a separate, stronger question.

### A total construction fits four copies of ω into 39 bits

[Note 486](486-constructions.md) doubles one argument of the 33-bit reset. With $T_X\,a\,b=b\,a\,X\,X$, $S\,X=X T_X$, put $P\,m=m\,S\,m$. It normalizes everywhere and hits exactly at multiples of three. For $n=3\lfloor N/3\rfloor$ its record lies eventually between

$$
F_{\omega\cdot4}^{[n/3]}(n+1)
\quad\text{and}\quad
F_{\omega\cdot4}^{[n/3]}(n+2).
$$

It therefore beats $F_{\omega\cdot4}$ and falls below $F_{\omega\cdot4+1}$. The index $\omega\cdot4$ is **linear** in ω. The quartic would be $\omega^4$. The new program gives an upper bound on the cost of the linear targets. Its optimality is unknown.

### Divergence saves at least three bits at the quadratic

Through 34 bits [only D and B](302-census.md) beat $L=F_{\omega\cdot2}$, and every other record is eventually below L. D takes 33 bits and [beats](306-reset.md) $F_{\omega^2+\omega}$ while diverging at every odd input from three. The [34-bit B](297-fixed.md) is total and falls below $F_{\omega\cdot2+1}$.

~~~text
D m = m (λx.x (λa b.b a x)) m     000101100001100000010110110111010
B m = m (λx.x (λa b.b a m)) m     0001011000011000000101101101111010
~~~

At exactly 35 bits, 5,977,842 of the 5,977,863 programs now have a bound below L. The [other 21](../results/round488/open.csv) each have a proved failure of totality. The [replay](../polynomial_round.py) rechecks those failures. The key to the last two upper bounds was [packing repeated instructions before applying them](488b-pack.md). This proves B wins through 35 among total programs. It also excludes **35** as the first total budget for any nonconstant polynomial target.

For every target from $\omega^2$ through $\omega^2+\omega$ the cost is exactly 33 unrestricted, at least 36 total and exactly 41 strict. Only the gap to the total column isolates the effect of divergence.

## The last of the thirteen at 35 bits

[Note 481](481-shortlist.md) settled 15 of the first 28 priority rows. [Note 485](485-candidates.md) handles twelve more and one previously wide bound. The last of the thirteen was rank 5029597.

~~~text
00010110000000010101111010111011010
P m = m (λa b c.a c a b) m
~~~

**Its only numerical answer is zero at zero.** We can prove this without even deciding whether all the other evaluations terminate.

Here is the family detected by [trapped35.py](../trapped35.py). Use $P\,m=Q\,T\,V$, where Q and V are nonempty application trees of m. Let
$$
T=\lambda a b c.a\,u_1\cdots u_r\,b,\qquad r\ge2.
$$
Each $u_j$ is either c or a nonempty application tree of a. Require c at least once. At $n\ge2$, Q and V give $C_h$ and $C_s$ with $h,s\ge2$ by numeral exponentiation. Put $X_0=C_s$ and $X_{i+1}=T X_i$. We claim $X_h$ cannot be a numeral.

Test $X_h f x$ on two fresh variables. If the answer were $C_k$, head reduction would produce a chain of unary f's ending in a bare x. Peel one f when it has exactly one operand. Treat $X_i$ as closed atoms with exact two-argument rules
$$
X_0\,u\,v\to u^{[s]}v,\qquad
X_{i+1}\,u\,v\to X_i\,L_1\cdots L_r\,u ,
$$
where $L_j$ is v or a closed tree of $X_i$ according to $u_j$. A partial atom has a leading lambda and cannot finish the test. Both rules preserve or increase the number of occurrences of x, as does peeling f. So **a successful path could never copy x**.

1. After the first step there are at least three operands. Unless x has already been copied, one is bare x, the last is f and the rest are closed. Until a base rule touches x, this persists. A positive-level rule replaces two operands by at least three and leaves the last f alone. A base rule missing x starts with at least four operands and replaces two closed operands by at least one, exposing another closed head. No rigid head can succeed during this phase.
2. At the first base step touching x, putting x first makes at least two copies. Putting x second gives $X_0\,u\,x\to u\,(u^{[s-1]}x)$ with u closed. Mark the entire new operand $B=u^{[s-1]}x$.
3. B contains no f and cannot reduce to x by itself. It begins as an application, and every two-argument rule yields an application. A partial atom yields a lambda, a head x with pending operands has the wrong arity, and an infinite head computation cannot give a normal form.
4. The marked subtree stays a **right child** until it is copied or reached alone. A positive-level rule moves intact arguments to operand positions. A base rule can put its first argument in operator position only by copying it at least twice. Its second argument stays an operand. Peeling a unary f can expose B itself, but then there is no further argument. At that point step 3 applies.

Thus the test cannot succeed. For rank 5029597 specifically, zero gives $C_0$ and at one $X_1 f x$ reduces to $x\,C_1\,f$, a miss. The same family also includes [rank 5029627](481-shortlist.md). The invariant reduces the problem to tracking a single occurrence of x.

## What remains open?

| Bits | Previously unranked | Now unranked | Of these, no failure proved | Possible total rivals to B, including wide bounds |
|---:|---:|---:|---:|---:|
| 35 | 92 | 21 | 0 | 0 |
| 36 | 400 | 214 | 105 | 132 |
| 37 | 796 | 464 | 261 | 307 |
| Total | 1,288 | **699** | 366 | 439 |

Two reusable tests cover 580 different old holdouts. The [grammar](485b-grammars.md) excludes positive answers on a tail for 394. The [stack graph](487-spine.md) excludes any numeral on a tail for 406. Their overlap is 220. The remaining arguments bring the reduction to **589 unranked cases plus eight improved wide bounds**. The two races use different lists because losing to D need not imply losing to B.

The [699](../results/round488/open.csv) are unresolved comparisons against the earlier unrestricted benchmarks. There is no evidence here that all of them grow rapidly, or even have a numerical answer. We also lack a complete unrestricted or total comparison at 38–40. Finding a fixed cubic program would give an example. Calling it a champion would require upper bounds on its rivals.

[Summary](../results/round488/summary.csv) · [Changed comparisons](../results/round488/changes.csv) · [Possible total rivals](../results/round488/total.csv) · [Graph parameters](../results/round488/spines.csv) · [Threshold calculator](../omega_trace.py)

## Reproduction and limits

~~~sh
python3 -m unittest test_polynomial_round test_omega_trace test_strict_degree test_landmarks test_reversal32 test_round_depth
python3 strict_degree.py
python3 candidates35.py
python3 candidates35_grammar.py
python3 constructions37.py
python3 polynomial_round.py
python3 omega_trace.py 8 --row 0,0,0,1
~~~

The last command asks about $\omega^3$, with coefficients constant first. Add `--discover` to `polynomial_round.py` to search again instead of replaying the saved graph parameters. All comparisons rely on the specified hierarchy. The census conclusions reuse the earlier [unrestricted](302-census.md) and [strict](213-finish41.md) archives including their semantic labels. The scripts audit coverage, reproduce finite checks and replay the new automatic tests. The infinite comparisons are mathematical arguments, without a Lean verification of this result.
