# 595. A binary tree with $2^{2^{2^{2059}}}$ leaves scores nothing

Six adjacent entries in the [35-bit comparison queue](../results/round488/open.csv) have **constant eventual records**. The most striking one gives a complete binary tree at input two. Its number of leaves is $2^{2^{2^{2059}}}$. At three the computation crosses from immense finite duplication to an infinite loop. A diagonal reduction detects the change for an infinite family of programs.

Supply each source with $M=C_n=\lambda f x.f^{[n]}x$, starting at zero. Use full normal-order β reduction without η. Only a literal $C_k$ in normal form scores k. The record through N is the largest score at an input through N, starting at $-1$. Write $\Delta x=x x$, $I x=x$, $K x y=x$, $R b c=c b$. Brackets in a superscript indicate iteration. Write $a[b]_j$ for a with j consecutive operands b, associated to the left.

| Rank | Body under $\lambda m$ | Inputs with a full normal form | All scores as input ↦ index |
|---:|---|---|---|
| 3997061 | $(\lambda a.a(K a))(m(\lambda a.a\,m(K a)))$ | 0 and all positive nonmultiples of 3 | 0 ↦ 0 |
| 4593776 | $m(\lambda a.a(\lambda b.a(R b)))(K m)$ | 0 through 3 | 1 ↦ 1 |
| 5031454 | $m(\lambda a b.a(a\,a\,b\,b))m$ | 0 and 1 | 0 ↦ 0 |
| 5037222 | $m(\lambda a.a(\lambda b.b\,m\,b\,a))m$ | 0 and 1 | 0 ↦ 0 |
| 5048879 | $m(\lambda a.a(\lambda b c.c(b c))a)m$ | 0 and 1 | 0 ↦ 0 |
| 5199322 | $m(\lambda a b.b\,a\,\Delta)m\,m$ | 0 through 2 | None |

Here $K a$ in source syntax abbreviates $\lambda b.a$ and $R b$ abbreviates $\lambda c.c\,b$. [The replay](../iterate595.py) constructs all six sources with those expansions and checks their exact bits against their ranks. Every failure to normalize in the table is a failure already at **weak head**, except at rank 5031454. That one exposes two lambdas before getting stuck in an infinite computation.

## Why the tree stops at two

For rank **5199322** set $X_0=M$ and $X_{i+1}b=b\,X_i\,\Delta$. We want $X_n M$. Zero gives I and one gives $\Delta$. At two,

$$
X_2 M = X_1(X_1\Delta),\qquad
X_1\Delta = M M\Delta = C_4\Delta.
$$

Consequently

$$
X_2 M = (C_4\Delta) M\Delta = (\Delta^{[4]}M)\Delta.
$$

For positive t, $\Delta C_t=C_{t^t}$. The four self-powers take the index through

$$
2\ \longmapsto\ 4\ \longmapsto\ 256\ \longmapsto\ 2^{2048}
\ \longmapsto\ 2^{2^{2059}}=q.
$$

The result $C_q\Delta$ normalizes to $\lambda x.T_q$ where $T_0=x$ and $T_{j+1}=T_j T_j$. This has $2^q$ leaves and exactly $4\cdot 2^q$ BLC bits. Each leaf and each internal application costs two bits, with two more for the lambda. There is only **one** binder. Hence no numeral scores, despite the size of the tree.

For $n\ge3$, $X_n M=X_{n-1}^{[n]}\Delta$ demands the innermost $X_{n-1}\Delta$, since every positive level puts its operand at the head. This time

$$
X_{n-1}\Delta=X_{n-2}X_{n-2},\qquad
X_i X_i=X_{i-1} X_{i-1}\Delta\Delta\quad(i>0).
$$

The second identity follows by opening the left and then the right copy of $X_i$. Thus $M M$ receives at least two copies of $\Delta$. Its first two operands now give $\Delta^{[n^n]}\Delta$, which demands the self-loop $\Delta\Delta$. No trailing operands can restore a weak head. At two, the corresponding descent stopped at $M M$ with only **one** copy of $\Delta$.

### A divergence rule with independent clocks

Take $E x=x[x]_r$ for any $r\ge1$. Let $X_0$ and V be arbitrary positive numerals, $X_{i+1}b=b\,X_i[E]_d$ with $d\ge1$. Then **$X_h V$ diverges at weak head whenever $h\ge3$**, even with an arbitrary suffix.

Indeed the probe V demands $X_{h-1}E$. This begins with $X_{h-2}X_{h-2}$, followed by any remaining copies of $X_{h-2}$ and E. Every diagonal step replaces $X_i X_i$ by $X_{i-1}X_{i-1}[E]_{2d}$. The last step puts at least two copies of E directly after a positive numeral $X_0 X_0$. Positive iteration of E on E necessarily demands $E E$, whose contraction keeps or enlarges this prefix forever.

The [new recognizer](../iterate595.py) accepts the height, seed and probe independently as arbitrary nonempty application trees over m. For $n\ge3$ each tree is a numeral of index at least three, by $C_a C_b=C_{b^a}$. The recognizer checks the duplicator, repeated operands and whole application prefix structurally. It allows unrelated trailing arguments. The threshold is sharp for the original source.

## Five other ways to lose a record

The equations below use finite forward β reductions. For the infinite arguments we use the [head-step lemma](115-spine.md). If a term has finite weak-head cost, a forward contraction cannot increase it, and an actual head contraction strictly decreases it. Also, a demanded operator cannot cost more than the call that needs it. This lets us simplify numerical prefixes while proving that a head computation cannot finish.

### 3997061 · A three-step wheel

Write $F y=y M(K y)$ and $Q=M F$. The answer is $Q(K Q)$. At zero this is $K I=C_0$. For positive n, F cycles through $M,K M,K^2 M$ in that order, where $K^2 M=K(K M)$. This uses the fact that a positive numeral applied to a constant function gives back that constant. Also

$$
F(K Q)=Q(K^2 Q)=F^{[n-1]}Q,\qquad
Q(K Q)=F^{[2n-2]}Q .
$$

At one this gives $Q=\lambda y.y M(K y)$, a miss. For $n\ge2$ calculate $F Q=(Q M)(K Q)$ from the wheel. For residues 1 and 2 modulo three this gives M and $K M$ respectively. The remaining $2n-3$ steps land on $K^2 M$ in both cases. For positive multiples of three $F Q=K Q$, so $F(F Q)$ reduces back to $F^{[n-1]}Q$. At least two calls remain. Each call demands its operand, and the return can begin by contracting the outer F and reducing both occurrences of $F Q$. A finite head cost would strictly decrease forever.

### 4593776 · An inexhaustible argument list

Start at $X_0=K M$ and set $X_{i+1}=X_i(\lambda b.X_i(R b))$. The answer is $X_n$. The first levels are

$$
X_1=M,\qquad X_2=M A,\qquad X_3=A^{[n]}B,
\qquad A b=M(R b),\qquad B b=A^{[n]}(R b).
$$

Indeed $A b\,x=x[b]_n$. The first four inputs give $K C_0$, $C_1$, $\lambda y x.x(A y)(A y)$ at two, and $A^{[3]}B$ at three. The latter normalizes with only one initial binder, since A merely places copies of its argument below a fresh variable. Only input one scores.

For $n\ge4$ put $L=A^{[n-1]}B$, $G=X_3=A L$ and $C b=G(R b)$. Then

$$
X_4=G C=C[L]_n=G(R L)[L]_{n-1}=(R L)[L]_{2n-1}=L[L]_{2n-1}.
$$

Every operator and argument on this last list belongs to $u::= B\mid A u\mid R u$. With at least two pending operands, an $A u$ consumes one and supplies n. An $R u$ consumes one and supplies one. A B consumes one operand v and exposes $A^{[n]}(R v)$, still with at least one pending operand. The next step therefore restores at least two. Every transition contracts at the head. The list never runs out. Each later $X_{i+1}$ demands $X_i$, proving the whole tail diverges.

### 5031454 · Two lambdas conceal an infinite computation

Start at $X_0=M$ with $X_{i+1}b=X_i(X_i X_i b b)$. For positive n let $H=X_1$ and $q=n^n$. Direct substitution gives

$$
H\,b\,x=(b^{[q]}b)^{[n]}x .
$$

In particular $H b x$ demands b with at least one operand. For $H H x$ the first demanded operator is $H^{[q]}H$, also with at least one operand. Repeated use of the same demand reaches $H H$ with an operand again. A least finite weak-head cost among $H H x$ for arbitrary x would decrease, so no such cost exists. Now $X_2 b x=H(H H b b)x$ forces this loop. Each subsequent $X_{i+1} b x$ demands $X_i$ with two operands. The unapplied $X_i$ for $i\ge2$ does expose two lambdas, since $X_1 b$ already exposes a lambda for arbitrary b. The body cannot normalize. At zero the answer is $C_0$ and at one it is $\lambda b x.b\,b\,x$.

### 5037222 · The loop increases its own multiplicity

Let $S a b=b M b a$, $T=S M$, $X_0=M$ and $X_{i+1}=X_i(S X_i)$. For positive n, $X_1=M T$ and $X_2=T^{[n]}(S X_1)$. Put $k=n^{n^n}$. Then

$$
T(S X_1)=(M M M) X_1(S X_1) M
        =T^{[nk]}(S X_1) M .
$$

Every T demands its operand. The right side needs the initial call again, after a head contraction. Thus $X_2$ and all subsequent levels diverge at weak head. At zero the answer is $C_0$, and at one it is $\lambda b.b M b M$.

### 5048879 · A grammar that always supplies one more argument

Let $B b c=c(b c)$, $X_0=M$ and $X_{i+1}=X_i B X_i$. For positive n put $A=X_1=B^{[n]}M$ and $L=B^{[n]}A$. By induction $B^{[n]}u\,v=v^{[n]}(u v)$, giving

$$
A v=v^{[n]}(M v),\qquad L v=v^{[n]}(A v),\qquad
X_2=A B A=A^{[n]}L .
$$

Consider $u::=A\mid L\mid M u\mid u\,u$. Every application $u\,v$ in this grammar diverges at weak head. Follow its left spine to an A, L or $M w$ with an operand. Each takes a head step and returns an application in the same grammar, by the two equations and $(M w)v=w^{[n]}v$. Positivity of n keeps the application alive. In particular $X_2$ diverges, as do the later levels. Zero scores zero and one returns $\lambda v.v(\lambda x.v x)$.

## Reproduction and limits

Run `python3 -B iterate595.py` at the repository root. The program checks the archive entries against independently constructed sources, verifies small normal forms and tests both the diagonal descent and nearby rejected shapes. The exceptional tree is checked only up to the $C_4\Delta$ identity. Its size follows by the arithmetic argument.

The script also replays the 16 methods of [round 507](507-counter.md), [round 514](514-operators.md) and [round 521](521-erasure.md) independently. At least one method accepts each of the first five rows. All sixteen abstain on 5199322 at their recorded settings. These methods were designed to bound scores. The exact domains above come from the hand proofs. The six records therefore lose eventually to [D](283-minimum.md), independent of how fast the intermediate trees grow. These are mathematical proofs with executable checks, without a Lean formalization.
