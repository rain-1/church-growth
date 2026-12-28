# 397. A numeral census and a stream of self-applications

**Every closed 49-bit term containing a literal Church numeral of index at least three has either no full normal form or a score below [Melo](385-melo.md).** The finite computation covers 972,543 distinct inputs. Its last 39 cases include a stream in which the index triples every time we demand a new element. Even its second element cannot normalize.

This is a computer-assisted result with handwritten arguments, separate from the Lean development. We count unshared BLC bits of full β-normal forms, without η. Write $C_n=λf x.f^{[n]}x$, $T=C_3$, $K=λa b.a$ and $Δ=λx.x x$. Application associates left. A literal means a complete syntax subtree. Programs building numerals only at run time can escape this census.

## A separate screen for numerals built at run time

The [broader probe](../runtime49.cpp) extends [392](392-latent.md) to the entire [public 49-bit Lambweh snapshot](https://github.com/rain-1/lambweh/blob/c3cc36a/results/sweep/remaining49.csv.gz), including leading binders. It searches for **any** $C_j$ with $j≥2$. At each lambda encountered during 4,096 closure-machine transitions, probe the closure in isolation for 256 transitions. Accept exactly two binders and a unary chain of applications of the first fresh variable terminating in the second. An ambient rigid variable cannot impersonate either. The [event summary](../results/runtime49.tsv) records one row per source and detected index. Bit $j$ of the mask marks a literal $C_j$, and first_step starts at zero.

Of 27,085 sources, 1,962 give at least one hit, accounting for 4,905 source/index pairs. Among the 25,166 sources without any literal $C_j$ for $j≥2$, the following are all the **observed** sets.

| Detected indices | Sources |
|---|---:|
| 2 | 21 |
| 2, 4 | 19 |
| 2, 4, 8 | 1 |
| 4 | 1 |
| 4, 16 | 1 |

The two sources that produced four without producing two have an exact explanation. They are

~~~text
0100000101110110110000001000110011001100110110110
0100010110101000000100011001101100001111001111010
~~~

Their shapes are $(λa b.a a a)U$ and $(λa.a a a)V$, where

$$
 U=λf x.(λz.z(z(z(z x))))f,
 \qquad V=λf x.(λz.z(z x))(λy.f(f y)).
$$

Both arguments reduce to $C_4$. The first repeats a single variable four times. The second composes a double application with itself. Thus both bodies are $C_4 C_4 C_4$, giving $C_{4^{256}}$ with one extra unused binder in the first case. The others include case A of 392, which remains open here. A missed probe cannot exclude hidden numerals. This screen alone gives no verdict for the other hits.

## The exhaustive experiment

A literal $C_j$ costs $5j+6$ bits. The [generator](../runtime49_enum.cpp) marks one such occurrence, spending precisely $49-(5j+6)$ on the rest. A marked hole costs zero, a binder costs two and increases depth, a variable at depth $d$ costs 2 through $d+1$, and an application splits the remaining cost and the hole count between its two children. Structural induction gives a unique derivation per distinguished occurrence. Accept only the marking at the leftmost literal of index at least three. Numerals do not properly contain other such numerals. The two double markings eliminated across the table are the alternative markings of $C_3 C_4$ and $C_4 C_3$. The [driver](../runtime49.py) checks the marked counts independently using the recurrence from [393](393-literal.md).

| Leftmost index | All markings for index | Distinct accepted | First cutoffs |
|---:|---:|---:|---:|
| 3 | 933,373 | 933,372 | 5,329 |
| 4 | 36,824 | 36,823 | 79 |
| 5 | 2,273 | 2,273 | 36 |
| 6 | 64 | 64 | 0 |
| 7 | 11 | 11 | 0 |
| 8 | 0 | 0 | 0 |

This class can overlap the earlier literal-two search. The 8,192-transition closure evaluator of 393 normalizes 967,099 programs directly, with at most 9,722 bits. The [ledger](../results/runtime49_enum.tsv) records the remaining 5,444.

| Method | Count | Conclusion |
|---|---:|---|
| Lazy flow, policies 2–4, budget 3,000 | 1,718 | No full normal form, certificates rechecked by 393 |
| Direct, 300,000 transitions | 140 | At most 221,055 bits |
| Abstract actions | 3,544 | Bounded |
| Abstract actions after parallel reductions | 3 | Bounded |
| Shared β-reduction with Lambweh normal_size.trees | 13 | At most 259,270,314,489,555 bits |
| Strict application | 19 | No full normal form |
| Diagonal | 2 | No full normal form |
| Stream | 1 | No full normal form |
| Doubling | 1 | Exact formula below |
| Stable | 2 | 12 bits |
| Padding | 1 | 59,053 bits |

Thus 1,740 sources have no full normal form and the other 970,803 normalize. The shared evaluator memoizes shifts, substitutions and normal sizes on interned syntax. It sums both children separately even when they share an ID.

### Numeral actions with odd counts

Use the action semantics and budget proof of [393](393-literal.md), with one change. Represent exact indices 2 through 8 individually. Larger counts use the least integer at least 9 in their residue class modulo four. Evaluate products and $b^a$ on the representatives and reclassify. If either operand is large the result is large. For an even base the power is zero modulo four because $a≥2$. For an odd base it depends only on parity. These rules cover numeral application $C_a C_b$ and composition of iterators.

For an exact count just follow the indicated number of abstract edges. For a large count with least representative $n$, seek a repeated description after $i≤n$ edges with period $p$ in $1,2,4$. If found, take the description at $i-p+((n-i)\bmod p)$. Every represented count reaches that phase because all counts are at least $i$ and agree modulo $p$. As in 393, each edge applies uniformly to **all** representatives. No concrete periodicity is asserted. For an iterator inserting $r$ unused binders use $nr$ as a lower bound. On failure to justify an edge or readback the method abstains.

The proof of 393 bounds concrete sizes using the *actual* counts and at most 2,000 paid operations on initial syntax of at most 400 nodes. These conditions still hold. The same local inequalities cover powers, products and iterating the child bound once per concrete step. Thus the abstract rows are below $G_{4010}(2)$ bits for $G_0(x)=x^2$, $G_{i+1}(x)=G_i^{[x]}(2)$. This is already smaller than the second paired call in [Melo's computation](386-melo.md).

## One extra argument changes the divergence test

The strict-application argument of 393 requires a stronger conclusion than we need for full divergence. A numeral applied to a diverger can return a lambda immediately. One further argument forces the suspended computation.

Use the class $N$ of positive iterators from 393, now over all terms including open ones. In detail, for any set $A$ and set $D$ closed under expansion by forced weak-head steps, if $f$ sends $A∪D$ into $D$, then $n f$ must send $A$ into $D$. This defines membership in $N$. Positive numerals qualify, and $N$ is backward closed and closed under application. For the latter, the set of maps $E$ sending $A∪D$ into $D$ is backward closed, each $m∈N$ maps $E$ into $E$, and hence so does $n m$.

Let $D_k$ consist of terms unable to reach weak head in fewer than $k$ head contractions. Write $D_k^+$ for terms $u$ with $u v∈D_k$ for every $v$. Both are backward closed and $D_k⊆D_k^+$. For all $n∈N$, $n D_k^+⊆D_k^+$ by taking $A$ to be all terms and $D=D_k$.

Take any generators $λx.e$ built from $x,T$ and application with head $x$ and at least one argument. Generate $P$ by these and $n p$ for $n∈N,p∈P$. Every member sends $N$ into $N$, and sends $D_k^+$ into $D_k^+$, first by the head condition and then by iteration. Retain generators satisfying the following syntactic test. Label $x$ by P and $T$ by N. Label applications by this table, requiring the whole body to have label D.

| Operator / operand | N | P | D |
|---|---|---|---|
| N | N | P | D |
| P | N | D | D |
| D | D | D | D |

Here D denotes $D_k^+$. We prove $p q∈D_k^+$ for every $p,q∈P$ by induction on $k$, trivial at zero. At a generator the body with $x=q$ has label D by the induction hypothesis for the P,P cell and the preceding facts for the rest. A forced contraction with one extra argument buys the next step. For $p=n p_0$ use inner induction on $p$. Then $p_0$ sends $P∪D_{k+1}^+$ into $D_{k+1}^+$, and so $n p_0$ sends $P$ there. This closes the induction.

The single variant $λx.x(x B x)$, $B=λz.T$, can be treated separately as the only generator. It sends $N∪\{B\}$ into $N$ because $x B y∈N$ for $x∈N$ and arbitrary $y$, and on B the result reduces to T. Iteration preserves this. Hence $q B∈N$ and $q((q B)q)$ uses the same P,P cell.

It follows that $p p$, $p(p p)$ and $(p p)p$ cannot normalize, even under unused binders. If a normal form existed, applying a fresh variable would preserve normalizability, contradicting divergence with one extra argument. These are the wrappers recognized by the checker. The two diagonal sources reduce respectively to $(C_{27}Δ)(C_{27}Δ)$ and $C_{27^{27}}ΔΔ$, both covered since $Δ$ qualifies.

## The stream that triples its own index

The stream row is $ΔR$ where $R=λa b.b(a(T a))$. Define

$$
 S(v)=λb.b v,\quad U(x)=x(T x),\quad A(x)=x x x x,
 \quad E_m=λy.R^{[m]} y,\quad Q_m=U(E_m).
$$

Take $E_1=R$ to avoid even a cosmetic η expansion. We have $R v→^* S(U(v))$. Therefore

$$
 U(R v)→^* T(R v)U(v)→^* (R v)^{[3]} U(v)→^* A(U(v)).
$$

Indeed $S(w)$ appends $w$ to its argument each time. Also $T E_m→^*E_{3m}$, so for $m≥1$

$$
 Q_m→^* R^{[m]} E_{3m}→^* S(A^{[m-1]}(Q_{3m})).
$$

Every application tree of at least two leaves $Q_m$ diverges at weak head. Otherwise take a counterexample of least head length. Unfold the leftmost leaf by the displayed rule, starting with a forced head step. Applying its S constructor to the first argument gives another tree with at least two leaves. This contradicts minimality by the [head-length lemma](115-spine.md), which permits the internal contractions in the unfolding.

Finally $ΔR→^*S(Q_1)$, $Q_1→^*S(Q_3)$, and $Q_3→^*S(A^{[2]}(Q_9))$. The argument in that last constructor is such a divergent tree under a rigid head. Hence the source reaches weak head but has no full normal form.

## Three normalizing exceptions

* **Stable.** Both rows reduce to $C_{3^{27}} W$ for $W=λa b.a a$. On a fresh variable $z$, $W z$ and $W(W z)$ both reduce to $λb.z z$, giving the 12-bit normal form $λz b.z z$.
* **Padding.** The row reduces to $T(T T)(λa.T(λb.a))=_{β} C_{27^3} K$. The result is a variable under $27^3$ ignored binders plus its own binder, costing $3·27^3+4$ bits.
* **Doubling.** Write $Z=λa b.a T a b$, $n=3^{27}$. Then $ΔZ→^* λz.Z T Z z→^* λz.Z^{[n]}z$ since $Z T$ reduces to $C_n$. Put $V_i=Z^{[i]} z$. The first normal form is $λc.H_1 c$ with $H_1=z T z$. Inductively $V_{i+1}$ normalizes to $λc.H_{i+1} c$ with $H_{i+1}=H_i T V_i$ using normal copies. The head stays rigid. At depth $d$ below the binder of $z$, the bit length $h_i(d)$ of $H_i$ satisfies $h_1(d)=29+2d$ and $h_{i+1}(d)=h_i(d)+h_i(d+1)+31$. Induction gives $h_i(d)=2^{i-1}(59+2d+i)-31$. Adding eight bits to $h_n(1)$ gives **$(n+61)2^{n-1}-23$ bits**. Even this lies far below Melo, already below $2↑↑6$.

## Reproduction

Use [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project. The decompressed input CSV has SHA-256 `9fa17eb7ac32ac7f0ed4a08fc356720b37ba410285aea15ff9a68905e4ad105d`.

~~~sh
g++ -std=c++17 -O3 runtime49.cpp -o /tmp/runtime49
gzip -dc ../lambweh/results/sweep/remaining49.csv.gz | /tmp/runtime49 > /tmp/runtime49.tsv
diff -u results/runtime49.tsv /tmp/runtime49.tsv
python3 -BO runtime49.py ../lambweh > /tmp/runtime49_enum.tsv
diff -u results/runtime49_enum.tsv /tmp/runtime49_enum.tsv
~~~

The two searches have different domains. Neither implies an unrestricted 49-bit maximum.
