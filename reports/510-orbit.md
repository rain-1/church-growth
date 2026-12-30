# 510. When self-application refills the counter

[The prover](../orbit510.py) independently accepts 22 rows of the [38-bit residual set](../results/round501/open38.csv). Eight use a rotation with an unbounded counter. Another hides a tower with $n^{n-1}$ layers in a word of just three different letters.

Apply the source to $M=C_n=\lambda f x.f^{[n]}x$, where brackets in the exponent denote iteration. Score $k$ only for a literal $C_k$ in full normal-order β-normal form, without η. All other outcomes contribute nothing to the running maximum. The proof goal here is a **computable upper bound** on the running maximum for each fixed source. Each accepted residue class from $n=32$ onward either produces a numeral, which we can compute by normalizing, or contributes at most zero. Take the maximum of these bounds and a fixed constant for the finite prefix. The procedure does not compute that constant. The sharper equations below are mathematical refinements of the automatic grades.

## One finite wheel, unboundedly many calls

Write $Kxy=x$, $Ix=x$, $Dx=xx$, $Rxy=yx$. Let $p,d\ge1$ and choose each $L_j$ independently from $I,M$. Define

$$
F y=y L_1\ldots L_p(K^{[d]}y),\qquad Q=M F,\qquad
B=p+d+1,\qquad h=nd\bmod B.
$$

Put $X_i=K^{[i]}X$ and $U_i=K^{[i]}Q$ for $0\le i<B$. We want $Q U_i$, initially $n$ pending calls of $F$. Assume $n\ge B$.

On an ordinary letter $X=I,M$, one call takes $X_i$ to $X_{(i+d)\bmod B}$. If $i>p$, the arguments strip $p+1$ wrappers. Otherwise the surviving nonempty letter prefix, applied to the final constant, returns that constant. Indeed the prefix reduces to the identity or a positive numeral, and a positive power of a constant function is itself. Hence $Q L_j=(L_j)_h$.

On a $U$ state spend one pending call and use the following rules.

* For $i>p$ strip $p+1$ wrappers as before.
* For $i=p$ the new term is $Q U_{B-1}=F^{[n]}U_{B-1}$. **Add $n$ calls** and continue at index $B-1$.
* For $i<p$, the first surviving application is $Q L_{i+1}=(L_{i+1})_h$. There are $p-i-1$ further letters, then the constant $U_{d+i}$. If $h<p-i$, the ordinary prefix returns that constant. Otherwise the wrappers consume all remaining arguments and we escape to the ordinary state $(L_{i+1})_{h+i-p}$.

Until escape the index simply advances by $d$ modulo $B$. After $j$ steps with $r$ refills the backlog is $(1+r)n-j$. The initial supply suffices to walk one full orbit of length at most $B$. On escape, rotate the letter by the remaining backlog. If we return to the start without a refill, the answer is $U_{(i+h)\bmod B}$. If we return with a refill, each circuit preserves or increases the initial backlog.

**The last outcome diverges even at weak head.** Every transition contracts the innermost pending $F$ and performs further directed reductions. With $b$ pending calls, exposing the outer $b-1$ applications of $F$ takes exactly $b-1$ head steps, since each forwards its operand to head position. This works on both sides of the transition. The exposed source now takes a genuine head step followed by reductions inside the resulting spine and arguments to the exposed target. By the [head-step lemma](115-spine.md), these further reductions cannot increase a finite remaining weak-head cost. Thus every transition strictly decreases that cost if finite. This rules out a weak head normal form, even with trailing arguments.

For rank **24668042** take $p=1,d=3,L_1=M$, and start at $Q Q$. At $h=0$ the circuit $0,3,1,4,2,0$ refills exactly once. Otherwise the first step escapes and the final wrapper count on $M$ is $(2h-4)\bmod5$. This immediate escape also works at $n=1,2,3,4$. Thus every positive multiple of five diverges, every $n\equiv4\bmod5$ scores $n$, and the other positive residues return $M$ under two, three or four extra lambdas. Zero returns $I$.

## Two equal stacks annihilate each other

The law $(R X)(R Y)=X Y$ cancels two arbitrarily long stacks with equal counters. With $T a b=a(R b)$ the program of rank **32500439** has

$$
(M T)(M T)M=\lambda b.(R^{[n]}M)(R^{[n]}b)=\lambda b.M b=M .
$$

Indeed $T^{[n]}a$ for positive $n$ is $\lambda b.a(R^{[n]}b)$ by induction, and $n=0$ works directly. The last equality expands a known abstraction. The prover derives the same transport for an arbitrary argument transformation independent of $a$.

Three more identities follow from cancellation and $(R^{[q]}X)R=R^{[q]}X$, $(R^{[q]}X)(K Y)=Y$ for $q>0$.

* **29433634** applies $D$ repeatedly to $M R$. After one step $Y=R^{[n]}(M R)$ and $Y Y=(M R)(M R)=Y$. The final argument $K M$ returns $M$ for $n\ge1$.
* **29517019** iterates $a\mapsto a(a R)$ from $M$. The first state is the operator $R^{[n^2]}$, the second is $R^{[2n^2]}R$, and the third is $R R$, now fixed. The same final argument returns $M$ for $n\ge2$.
* **29517448** iterates $a\mapsto a a R$ from $M$. The first state is the operator $A=R^{[n^n]}$, the second $A A$ is fixed by cancellation, and $K M$ again returns $M$ for $n\ge2$.

## Two spectacular starts that stop scoring

Ranks **27338993** and **27526958** both give 27 at three. Neither can score from five onwards.

For the first, set $B b c=b b$. Append $n$ arguments $B$ to $\lambda a b.b M$. Two give $B M=K(M M)$, three give $M M$, and four give $B$ because $B(B x)=B x$ and $B$ is a lambda. Five give $B B\to K(B B)$, exposing endlessly many lambdas. No finite suffix yields a head normal form. This case does expose a weak head normal form.

For the second, iterate $a\mapsto M(a D)$ from $K^{[3]}M$. The successive states are $K^{[2]}M$, $K M$, $M M$, and $C_{n\cdot n^n}D$. At the fifth step a positive stack of $D$ acting on $D$ has no head normal form, since $D D$ loops and $D$ forwards its operand. Further positive iterations preserve this obstruction.

## A tower with a growing number of layers

Rank **33136999** is $M(\lambda a.a B)M M$ where $B a b=b(a M)$. Write $X[Y]_k$ for $X$ supplied with $k$ consecutive arguments $Y$. The whole term is $M[B]_n M$. Set $E=M M=C_{n^n}$.

The key is $B B=R(R E)$ and $B(R T)=R(M T)$. Hence the first two arguments give $M B B=B^{[n]}B=R A$, where $A=M^{[n-1]}(R E)$. The operator $R E$ appends one $E$. Each further application of $M$ multiplies the number appended by $n$. Meanwhile $(R T)B=B T=R(T M)$, so each remaining $B$ appends one $M$ inside the reversal. The final $M$ unwraps it, giving $M T$ where, for $n\ge3$,

$$
T=A[M]_{n-2}=M[E]_{n^{n-1}}[M]_{n-3}.
$$

Since $C_a C_b=C_{b^a}$ for positive indices, define

$$
H_0=n,\quad H_{j+1}=(n^n)^{H_j},\qquad
W_0=H_{n^{n-1}},\quad W_{j+1}=n^{W_j}.
$$

The exact score is **$W_{n-3}^n$**. The automated proof only needs to know that all these layers stay numerical.

Two other growth mechanisms are worth distinguishing.

* **32092097** iterates $a\mapsto\lambda b.a(K a)(a b b)$ on $M$. Positive $C_t$ goes to $K C_t$ then to $\lambda b.C_t(C_t b)=C_{t^2}$. Positive even inputs score $n^{2^{n/2}}$, odd inputs miss.
* Put $P_j x=x^{[j]}x$ and $H a b=b(a b)$. Then $H P_j=P_{j+1}$ and $P_0=I$. **28028225** applies $M H I=P_n$ to $\lambda a.a M$, producing a left-associated word of $n+1$ copies of $M$ for $n\ge1$, a tower of height $n+1$. **32953951** iterates $a\mapsto a(K(H a))$ from $I$ then applies the result to $M$. The first states are $K D$ and $D=P_1$. Each $P_j$ for $j\ge1$ advances to $P_{j+1}$ by the positive constant law. The score for $n\ge2$ is $n^{n^{n-1}}$.

## How the automatic search closes an orbit

The reducer tracks exact index expressions with addition, multiplication and exponentiation. A fresh $j$ is reserved for the following induction test. When a literal $P_k$ with $k\ge1$ appears during the first eight states, try one symbolic step on $\lambda x.C_j x x$, without nested orbit search. Require the exact result $\lambda x.x^{[s]}(C_j x x)$ with $s\ge1$. This proves an increment for every positive $j$. At $n\ge32$ the final index is at least 16.

In ordinary search each opaque numeral independently means an index at least 16. Arithmetic on such indices, positive iteration of $D$ or a numeral on a large numeral, and repeated appending of a large numeral to another one preserve the bound. Starting an appender on another appender gives a numeral after the first step. In the fresh induction test indices need only be positive, and opaque indices cannot certify the required exact match. Identical opaque markers never justify equal-stack cancellation. The second pass forgets numerical expressions after two orbit steps. A repeated abstract state proves closure because the rules apply uniformly to every instantiation, even when actual indices increase on every visit.

Search inspects at most 13 states per orbit, so every retained count reaches the cycle. Periods above one require the actual input clock. Split residues on demand, bounding the combined modulus by 12. The same cap limits the refill wheel. Excessive terms, depth, fuel or inconclusive output shapes yield no proof.

The bottom marker denotes absence of a head normal form under every substitution and arbitrary finite suffixes. It propagates through abstractions, head applications, positive iteration as the iterated operator, and a reversal supplied with bottom. Self-application of $\lambda x.K^{[i]}(x x)$ is bottom by the infinite-lambda or direct-loop argument above. Other misses follow from normal forms, excess binders, or a forced variable head immediately beneath the first binder. An unused first binder excludes every positive numeral. The simplification $\lambda x.u x=u$ requires independence and a known β-abstraction.

## Replay

Run `python3 -B orbit510.py` to check rank round trips and print all labels, with 21 direct and one widened acceptance. Run `python3 -B -m unittest test_orbit510` for [small controls](../test_orbit510.py), including an explicit counter simulation. These are exploratory proofs with executable checks. The tests do not establish the symbolic theorems, and other portfolio methods can overlap these 22 acceptances.
