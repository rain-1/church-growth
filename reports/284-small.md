# 284. Why genuine divergence cannot win through 32 bits

Use the [partial score](275-partial.md). On input $M=C_n=\lambda f x.f^{[n]}x$, a numerical answer means that full β-normalization without η returns exactly $C_k$ up to renaming. Take the maximum of the indices k over all successful inputs through the cutoff, initially $-1$. A **total competitor** here only has to normalize on every input. Its outputs may have any shape. Only the program is charged.

**Result.** Every closed program through 32 bits failing full normalization on at least one input has a primitive recursive upper bound on its numerical record. Consequently no such program at 29–32 bits beats all total competitors at the same or smaller bit budget. The [29-bit feedback diagonal](277-feedback.md) normalizes everywhere and eventually exceeds every such bound. At smaller budgets the [old domains](23-census.md) make every non-total record bounded. Identity is total from four bits and returns the input itself.

This comparison asks about failure of normalization, including failure at weak head. Merely returning a nonnumerical normal form does not count as divergence. We do not decide whether every individual program is total.

## Coverage of the gap

The [archived census through 32](32-census.md) has 2,141,268 programs already proved total and 6,858 with finite normalization domains. A finite domain means a constant record on a tail. This leaves 12 cofinite and 685 open domains. For each of these 697 the [checker](../small_partial.py) and [ledger](../results/partial32.csv) give one sufficient reason.

| Bits | Proved total here | Record bounded by a primitive recursive function | Rows |
|---|---:|---:|---:|
| 30 | 2 | 61 | 63 |
| 31 | 8 | 166 | 174 |
| 32 | 18 | 442 | 460 |

Many bounded rows could also be total. We only need one reason per row. In particular **an absent numerical tail suffices**, even with no knowledge of the prefix or of the distinction between divergence and a different output shape. Any finite prefix can be absorbed in one constant. Take a running maximum of the upper bound by primitive recursion.

| First successful method | Rows |
|---|---:|
| Symbolic exclusion on every residue | 421 |
| [Data bounds](276-budget.md) on normalization or on the two-probe readout | 35 |
| [Word and exponent obstructions](275-partial.md) | 14 |
| Empty numerical mask by the shared evaluator | 28 |
| [Positive iterations](04-invariants.md) or [instruction words](169-words.md), with all missing small inputs normalized separately | 23 |
| Lazy exclusion by the rule below, including five larger searches | 111 |
| [Demand on both parity classes](100-demands.md) | 13 |
| Additional proofs in this note | 52 |

Every mask used for exclusion has only zeros. The symbolic and finite tests are the same ones as in [note 275](275-partial.md), with a small forward β reduct where useful. On a domain-open program their negative conclusions only rule out a literal numeral. An uninspected or divergent subterm cannot rescue a malformed rigid head. The special demand test uses `dag38.classify` with cap six, parity and mode eight, requiring `div` on both tail representatives. It proves failure already at weak head. For the 28 rows in the first column we need **every input** and check the prefix on the original or a β-equivalent program.

## A lazy proof that no numerical answer is possible

The earlier [tail graph](30-six-inputs.md) excluded full normal forms. Here the graph attempts just the fragment of evaluation that could possibly construct a numeral. It can reject even a program that always normalizes.

Take a symbolic numeral $\lambda f x.f^{[d]}B$ with $B\to x\mid f B$. This grammar includes every input of index at least d. Ignore all consistency constraints on the choices made in different uses. With fresh names u,v ask whether applying the answer to u and then v can give $u^{[k]}v$. At both operand sites require a lambda in operator position before applying it. This excludes the one-binder identity despite its expansion to $C_1$ by η.

A value in the graph is a lambda site and an environment of addresses, the distinguished letter u, or the class W of words $u^{[k]}v$. Only v immediately provides W. There are exactly two ways an application can contribute.

1. A lambda can produce the result of its body. Put the **unevaluated operand** at an address in the captured environment extended for this call. Include all its possible results in that address, and every possible result of the body in the calling site. Even a completely empty operand set permits entry into the body.
2. Inside the calculation, the bare letter u on an operand in W gives W. Every other rigid application is useless. A word with another operand has either head v with an argument or head u with at least two arguments. Neither can become a word by further application.

There is no need to evaluate the arguments of a malformed rigid to learn this. Variables read addresses, each grammar choice takes the union, and a lambda contributes its closure directly. Each evaluation site includes a call context of at most k most recent application sites. The basic binder address is the lambda site and the new context. Alternative modes forward existing variable addresses, or compute the bounded context from the environment of the operator or both environments. These are deterministic address choices on the abstract call. If two bindings collide, the graph keeps **both** sets of results. An address is never overwritten.

The work list propagates new facts along inclusions and processes every operator/caller pairing, whichever was discovered first. Sites 0 and 1 are reserved for the two final applications, where only rule 1 is allowed. All wildcards stand for positive possibilities, never an assumption of termination. In a concrete successful derivation, label each binding with the abstract address chosen at its call. Induct on the finite call-by-name derivation of the relevant result. A forced variable uses the included suspended operand computation. A head contraction uses the included body computation. A rigid word is covered by v or rule 2 and its shorter word premise. A finite input unfolding always picks an available grammar production. Thus every concrete success places W at the root of the saturated graph. The algorithm only rejects if the work list is **empty** and W is absent. Exhaustion of the search budget gives no verdict.

The ledger labels `lazy-k-mode-d` and `large-k-mode-d` use work limits 5,000 and 30,000. The latter also retry a bounded β reduct. The class of programs recognized is infinite. For example arbitrary closed arguments can be discarded behind an operator that returns the wrong rigid head. As a finite check on the 111 cases, direct shape reading at eight successive inputs from d with fuel 5,000 gave 432 definite rejections and 456 budget stops. There were no successes. The graph argument, independently of this check, covers the entire tail.

## Reading the 52 remaining proofs

Case numbers below are stable identifiers in `SPECIAL`, matched against complete sources in [small_partial.py](../small_partial.py). The [ledger](../results/partial32.csv) also gives the BLC and named lambda expression. Cases 20, 59, 78, 111 and 166 are proved total. For these five the checker verifies zero and one and the proofs below use $n\ge2$. For the other cases it suffices to work on $n\ge4$.

Write $I x=x,\ K x y=x,\ R x y=y x,\ D x=x x$. Brackets denote composition powers. In particular $K^{[j]}v$ puts j unused binders around v. Positive numerals exponentiate on application and fix a constant function. A positive power of a known abstraction may be expanded under a fresh binder by β alone.

In a divergence proof a demand means that deterministic weak-head evaluation needs the specified subcall to reach a lambda. A demanded operator may receive extra operands. A strict function here means that applying it forces its operand to weak head. All the infinite paths below pass through genuine head contractions. Literal expansion of counted iterates is finite. Where a subterm is β-reduced in advance, the [head-length lemma](250-escape.md) shows that the remaining weak-head length on a terminating instance cannot increase. A recurring demand after positive head work, even at a different parameter, would therefore give an infinite descent in that length.

## When the next forced call is larger

**18.** Set $T t a=a(t a)t$, $X_i=T^{[i]} M$, $P_r=T^{[r]}$. The program is $T T M=X_1^{[n]} T$. Every $X_i$ at positive i is strict. The first call is
$$
X_1 T=T(M T)M=X_n^{[n]}P_n .
$$
It therefore demands $X_n P_n$. For $i>1$,
$$
X_i P_r=(T^{[r]}(X_{i-1}P_r))X_{i-1}.
$$
Each layer $T Z X_{i-1}=X_{i-1}(Z X_{i-1})Z$ forces $Z X_{i-1}$. These r layers demand $X_{i-1}P_r$. At the bottom,
$$
X_1 P_r=(T^{[r]}P_{nr})M .
$$
Here $T Z M=(Z M)^{[n]} Z$ demands $Z M$. Peel to the final layer, which gives $X_{nr}^{[n]}P_{nr}$ and therefore demands $X_{nr}P_{nr}$. The descent in i now starts again with r multiplied by n.

**19 and 58.** For $T t a=t(a a)t$ or $t a(t t)$ respectively put $F=T T$. Then $F x=x x F(x x)$ or $x F(x x)$. Both are strict. On $C_z$ we get $F^{[z^z]}C_{z^z}$ or $F^{[z]}C_{z^z}$, respectively. Either forces $F C_{z^z}$, starting from $z=n$.

**77.** Put $A x=x(x(K M)x)$. Then $A A=A(M A)$ since $A(K M)=M$. A sends positive numerals to positive numerals, since $C_z(K M)C_z=M$. Let $P_r=A^{[r]}$. Then $P_r(K M)=C_w$ for some positive w. Hence $A P_r=P_r(C_w P_r)=A^{[r]}P_{rw}$ and strictness of A forces $A P_{rw}$. Start with $r=n$.

**112.** For $T x=x M x$ the result is $T T(K T)=T^{[p]}(K T)$ where $C_p=M M M$. The innermost step $T(K T)=T(K T)$ is a head loop. T is strict.

## Four ways of testing an unused binder

**27, 53, 55, 108, 119, 120, 164, 173.** Let $T x=x(K x)$ and $P_r=T^{[r]}$. For $r\ge2$,
$$
T P_r=P_r(KP_r)=T^{[r-1]}P_r .
$$
This repeats a demanded $T P_r$ since T is strict. Thus $P_s P_r$ diverges for every positive s. Cases 27, 55 and 108 use this on $P_{n^2}$ or $P_n$, possibly with M still pending. Case 53 iterates $x\mapsto x x T$, first giving $P_{n^n}$ then a divergent self-pair with T pending. Case 164 repeatedly feeds $P_n$ to M, giving $P_{n^2}$ then $P_{n^2}P_n$. Cases 119 and 173 use $T(M T)=T P_n$ either as the first step of $x\mapsto x(M x)$ or with an extra operand. The step is strict. In case 120 the step is $x\mapsto M(x x)$ from T. Since $T T=T$, the first result is $P_n$. The second is a numeral applied to a divergent self-pair. It diverges on every further operand, and this property persists because $M(x x)y=(x x)^{[n]}y$ demands $x x$. An answer that diverges on the first fresh operand cannot be a numeral.

**84, 90, 92, 104, 160.** Keep T and let $B x=M(T x)$, $P_r=B^{[r]}$ in this paragraph only. Although $B x$ can expose a lambda without forcing x, applying it to **any** v demands $T x$ on an operand. Likewise $T(B x)=B x(K(B x))$ demands $T x$ on an operand. By peeling layers, either $P_j x$ on an operand or $T(P_j x)$ demands $T x$ on an operand, for every positive j.
For $r\ge2$,
$$
T P_r=P_r(K P_r)=B^{[r-1]}P_{nr},
$$
using $B(K P_r)=M P_r$. On any operand this forces $T P_{nr}$ on an operand. This infinite path proves the required failure for 84, $P_n P_n$, when tested on a fresh variable. Since $T B=M B$ and $B B=P_{n^2}$, cases 90 and 92 give $B P_{n^2}$ and $B^{[n^2-1]}P_{n^2}$. Case 104 repeatedly squares B, reaching $P_{n^2}P_{n^2}$ at step two. Failure on every operand persists under squaring.
For 160 the step is $X\mapsto X(X\circ T)$ from M. The first result is $P_n$. Put $Y=P_n\circ T$. Then $T Y=Y(K Y)=P_n Y$, so either side on any operand forces $T Y$ on another operand. This proves the second state $P_n Y$ fails on every operand, and subsequent states demand it.

**86 and 163.** Let $C x=M x(K x)$ and $P_r=C^{[r]}$. The step C is strict and $C(K y)=y$. Case 86 is $P_n P_n$. The call $C P_n=C^{[n^2-1]}P_n$ repeats its own demand. For 163 the step is $X\mapsto X(\lambda b.X b(K b))$ from M. The first state is $P_n$, the second $P_n B$ where $B b=P_n b(K b)$. Both C and B are strict. Now $C B=B^{[n]}(K B)$ demands $B(K B)=C^{[n-1]}B(K^{[2]}B)$ which in turn demands $C B$.

**85 and 162.** Let $A x=x M(K x)$ and $P_r=A^{[r]}$. The cycle of A is
$$
M\longrightarrow K M\longrightarrow K^{[2]}M\longrightarrow M.
$$
In 85 put $X=P_n$ and compute $P_n X$. First $A X=A^{[n]} M(K X)$. If $3\nmid n$ the result is M or $K M$, so further steps stay on the cycle. Otherwise the result is $K X$. Since $A(K X)=A^{[n]}(K^{[2]}X)=A^{[n-1]} X$, two steps demand those same two steps again by strictness of A. Thus the numerical answer, when present, is bounded by n.
In 162 the step is $X\mapsto X(\lambda b.b X(K b))$. From M it produces $P_n$, then $P_n B$ with $B b=b P_n(K b)$. Now
$$A B=A^{[n^2]}(K M)(K B).$$
Since $n^2$ is zero or one modulo three, this gives M or $K M$. The remaining A steps stay on the cycle. The outer step simply removes a K when present. The only other possible state is $P_n$, which sends a fresh f to a rigid head and cannot be a numeral. Again the index is bounded by n.

## Five total programs

The word arguments here use [note 169](169-words.md). A word is a composition of numerals, appends $R v$, and constants $K v$ with word payloads. Application preserves words and every word normalizes. A word applied to a map on words gives a map on words. These claims concern β-equivalence. All the named maps in the following calculations expose lambdas.

* **20.** Put $T t a=t a t$, $F=T T$, $X_i=T^{[i]} M$. T maps words to words by postcomposing t with an append of t. So $F y=y T y$ also maps words to words. The program is $T F M=F M F=X_n F$. On b we have $X_n b=M b X_0\cdots X_{n-1}$. With $b=F$ the first two operands give $F^{[n]}M$, a word, and all subsequent operands are words.
* **59.** For $T t a=t a t t$ put $X_i=T^{[i]}M$. Then $X_i b=M b X_0 X_0\cdots X_{i-1} X_{i-1}$. Each $X_i$ preserves positive numerals and $X_i X_i$ is numerical. Start at M. For a numerical b use the lower pairs, since $C_z X_j X_j$ starts with a self-pair and uses $z-1$ further applications of $X_j$. For the new self-pair $M X_i M=X_i^{[n]}M$ uses the just-proved preservation. The remaining M and lower pairs finish it. Thus $T T M=X_n M T=C_z T$ for some z. The z-fold composition of T normalizes under a fresh q since each successive $T^{[j]}q$ applied to fresh b has head q with b and pairs of the preceding, normalizable levels.
* **78.** With $A x=x M(R x)$, $A A=A M(R A)$ applies $R A$ to $n^n$ copies of M. The first two give $M A M=A^{[n]}M$, a word since A preserves words. Append the remaining copies.
* **111.** Start at $M R$ and feed n copies of M. The first builds $R^{[n]} M$, a word, and all subsequent arguments are words.
* **166.** Iterate $x\mapsto x M R$. Keep [reversal blocks](51-depth.md) and also suspended $R^{[z]}$ for positive z. Applying either to M gives a block. Feeding R to a numeral gives a suspension. For $X_j=R^{[j]} M$, $j\ge1$, the equation $X_j R=R X_{j-1}=X_j$ handles the first copy in a positive composition power. The remaining copies act on blocks. Every state therefore normalizes.

## Elementary orbits and projections

* **5 and 110.** Feed M repeatedly. From $\lambda a.a K$ the first two steps give $M K$ then $K^{[n]} M$, leaving two wrappers at the end. From $\lambda a b.b K$ the first operand just gives the preceding seed, leaving three wrappers.
* **12 and 140.** Repeatedly supply $B b c=b M$ from M or I. Since $B z=K(z M)$, B is idempotent under composition. From either seed the first four stages are $B,\ K(B M),\ K(M M),\ M M$. Repeat from any positive numeral in place of the seed. Numerical indices are bounded by $n^n$ on the tail.
* **13 and 141.** Supply $B b c=M b$ from M or I. Then $B^{[r]} z=K^{[r]}(M z)$. From M the second stage is $K^{[n]}(M B)$, leaving two wrappers at the end. From I the third stage is $M B$ and the fourth is $K^{[n]}(M B)$, leaving four wrappers.
* **28 and 79.** Positive inputs return M. In 28 the step is constant. In 79 put $A x=x M(x(K x))$. Then $A A=A M(A(K A))$ with $A M=K M$.
* **35.** With $X_i=R^{[i]}M$ the answer $X_n D=X_{n-1}X_{n-1}=M M$ follows by cancelling reversals in pairs.
* **51, 148 and 154.** Put $P_j b=K^{[j]} b$. Cases 51 and 154 first give $P_{2n}$. On $P_j$ the operand becomes $P_{j+2}$, and the result $K^{[j]}P_{j+2}$. Further steps remove one unused binder each. In 148 the step is $X' b=X X(K^{[2]}b)$. It gives $P_2$ from M, $K^{[j]}P_j$ from $P_j$, then removes one layer per step while at least two remain. From $K P_j$ it gives $P_{j+2}$. These are primitive recursive counters.
* **96 and 127.** Use the [coat-square and constant-coat counters](21-layers.md). For 96 the first self-pair gives $\lambda b.K(M b)$ and there are $n-1$ squarings. For 127 the first operand on $K M$ gives M, then use $n-1$ updates $X\mapsto X(\lambda b c.X b)$. The update on two integer counters is primitive recursive for either count.
* **122.** Feed $n^2$ copies of M to $M K$. The first $n+1$ leave M. Further operands give iterated exponentiation.
* **126.** Supply $B b c=b I$ to $K M$ to get M. B is idempotent under composition as in 12. The next stages cycle through $B,\ K(K I),\ K I,\ I$.
* **129 and 130.** One step from $K M$ gives M, followed by $n-1$ steps $X\mapsto X(\lambda b.X(b b))$ or $X\mapsto X(\lambda b.b X b)$. The first goes from N to P to D in [the persistence calculus](20-persistence.md) and stays at D. The second gains a positive right rank at every step by [note 19](19-ranks.md) and thus has one leading binder.
* **134–137.** Iterate $X\mapsto\lambda b.E$ n times from M and apply to $b=K M$. The bodies $b(b X)$ and $b(X b)$ return M immediately. With $X(b b)$ the answer is $M(D^{[n]} b)$ since the iteration precomposes with D. Here $D b=M$ and further squarings of M are primitive recursive. With $X b b$ the answer is $M b$ followed by n copies of b, alternating b and M.
* **139.** Iterate $X' b=X X(b b)$ from I. The first result is D. The next diverges on every operand by $D D$, and this persists.
* **168 and 171.** Both stay inside the [projection algebra](15-words.md) on positive numerals, $P_j$ and constant wrappers. Their steps are $X\mapsto X(\lambda b.X(K b))$ and $X\mapsto X M K$, both iterated $n^2$ times. The recorded counters and indices use primitive recursive updates.

## Replay and limits

From the repository root run `python3 small_partial.py`. It checks the source counts in the archived supplement and frontier, reruns the automatic rules and verifies the small inputs needed for the totality proofs. Case dispatch tests syntax. The unbounded arguments above are handwritten, not a formal verification. The result is a lower bound on the size at which divergence could pay. It does not order the much larger set of programs already known to normalize everywhere.
