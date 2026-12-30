# 600. A total challenger overtakes B at two of every six cutoffs

A new **total** program at 36 bits has an infinite race with the [total champion through 35](597-frontier.md). It starts at the identity, discovers a numerical seed after four steps and then runs B's own recurrence.

~~~text
36.8761854   000101100001100000010110110111100010
A m = m (λa.a (λb c.c b m)) (λx.x)

34. B        0001011000011000000101101101111010
B m = m (λa.a (λb c.c b m)) m
~~~

Count the closed source only. Give it $M=C_n=\lambda f x.f^{[n]}x$, starting at zero. Use full normal-order β reduction including under binders, without η. Only a literal $C_t$ scores t. The running maximum $R_P(N)$ includes all inputs through N, initially $-1$. Brackets in superscripts count iterations. Write $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md) and say depth d when $L^{[d]}(N)<R_P(N)<L^{[d+1]}(N)$.

| Cutoff N | Depth of A | Depth of B | Larger record eventually |
|---|---:|---:|---|
| $6j$ through $6j+3$ | $2j-2$ | $2j-1$ | B |
| $6j+4$ and $6j+5$ | $2j$ | $2j-1$ | A |

Thus neither can be an eventual winner through 36. The [complete comparison](606-census.md) now excludes a third total contender. Both are below $F_{\omega\cdot2+1}$ and hence below [D](302-census.md).

## The four opening moves

Fix n and write $I x=x$, $T b c=c\,b\,M$, $H_i=T^{[i]}M$. Every move applies the current value to T. Directly,

$$
 I\longrightarrow T\longrightarrow T T\longrightarrow
 T T T=T T M=M T M=H_n\longrightarrow H_n T=H_n M.
$$

The fourth move uses $H_n=T H_{n-1}$ at positive n. At zero through three the corresponding stopping points all normalize and miss. At $n\ge4$, $H_n M$ is a numeral. Indeed $H_i C_x$ has index $h_i(x)$ given by

$$h_0(x)=x^n,\qquad h_{i+1}(x)=h_i^{[x]}(n).$$

At $x\ge n$ of n's parity these functions preserve both properties. Now use [the fixed-argument theorem](297-fixed.md) from this seed of index $p=h_n(n)$. Every three moves at even n or four at odd n return to a numeral, with normalizing misses in between. The $n-4$ remaining moves never finish an odd block, and finish an even block exactly at $n\equiv4\bmod 6$. **These are all the hits, starting at four.**

At the latest such n through N, $N-n\le5$. For large n, $p\ge n^n>2N+5$ and $p\le F_{n+3}(n)<L(N)$ by the finite-row bound of [297](297-fixed.md). The [margin lemma](479-rounds.md) applies from the very first complete block. If $s\ge2x+5$, $x\ge n$, the next index exceeds $2L(x)+4$ and stays below $L(s)$. Thus the depth is exactly $(n-4)/3$. Previous sufficiently late hits have smaller depth, and a finite initial segment cannot affect this result. The B column follows from [479](479-rounds.md).

## How many other contenders survive?

The [36-bit queue](../results/round597/total36.csv) has 32 entries below rank 10177271 labelled wide or computable. Add [7195295](../results/round597/open.csv), which had a failure witness but still needed a growth bound, and two later wide entries, 10179538 and 10182659. Of these 35 programs, A crosses B, three others are below B, and **31 are below L**. This compares the records on all sufficiently large cutoffs. The [checker](../wide600.py) distinguishes an automatic family from additional hand proofs. An upper bound alone need not settle totality.

### Saturating a recursive call

Why did old map bounds lose so much? They paid for the possibility that the **value of an argument** might request many invocations of the entire previous map. Many programs only make a fixed number of such calls, visible directly in the body. Their recursive call tree can be planned before any value is known.

Take pure data as in [511](511-clearing.md). They are positive numerals, constant functions with pure payloads, and frames $\lambda z.z\,u_1\cdots u_k$ with pure children, including I. Write $K a b=a$ and $R a b=b a$. Pure data are closed under application and normalize. In the following grammar all constructors may take computed data, so a frame may contain the **result** of a recursive call.

1. Choose any nonempty sequence of clocks, each a nonempty application tree of M. These denote numerals on positive inputs. In a nested expression $Q_1(\ldots(Q_d S)\ldots)$ the count h of S calls is the product of their indices. It is primitive recursive in n.
2. Start $X_0$ at any fixed pure expression in M. The step S has body $S a\,b_1\ldots b_r=E$ with $r\ge1$. Build E using M, the data arguments b, applications, constants, frames and **fully supplied** calls $a\,E_1\ldots E_r$. The expressions $E_i$ follow the same grammar. In a frame all children are independent of its fresh head variable. Each such call uses the preceding map. Bare a is forbidden.
3. Return $X_h$ where $X_{i+1}=S X_i$, with any suffix of data expressions. If short of r arguments, supply copies of M until r. Every hypothetical positive numeral hit k would become $n^k\ge k$ per added probe at $n\ge2$. The checker also permits $Q(\lambda z.z V)(P S)$ with pure V independent of z, and P a nested numerical clock on S. This supplies V as seed and then $q-1$ further copies as operands, q the index of Q.

Every fully supplied call yields pure data by induction on the level, then syntax. The zero level consumes its operands by pure application. With m call sites per step the number of primitive data operations at depth h is bounded by an exponential in h with fixed base, including nested occurrences. Repeated operands and clocks add only a primitive recursive number of operations.

For the cost of **one** pure application, give numerals height zero and either other constructor height one plus its largest child height, taking the empty frame to height one. A frame or constant of height i acting on height j gives height at most $\max(i-1,j)$. Prove this together with closure by induction on the sorted pair of heights, largest first. A frame scans its children as operands. Each child has height below i and the current value has height at most $\max(i-1,j)$, so the pair decreases. A numeral exponentiates a numeral, fixes a constant or repeats a frame list.

Use expanded data with unary integers. As in [the word budget](285-word-budget.md), at size x and maximum height d, at most $(d+1)^2$ stages of scans, each costing a fixed number of successor rows, suffice. At each stage the number of calls to smaller stages is at most the initial list length, allowing an elementary overhead for copying. Therefore $F_{c(d+2)^2}(x)$ suffices for fixed c. Since $d\le x$, $F_\omega(x)$ eventually exceeds the row index, and $F_\omega^{[2]}(x)$ covers an application. A primitive recursive operation count followed by that many applications fits under $F_{\omega+c'}(n)$ for some fixed finite $c'$. Indeed one initial $F_\omega$ covers the count on a tail, and a successor pays for iterating a common majorant as many times as its input. Reading an index from pure data costs at most their expanded size. Thus the original record is eventually below L.

The automatic arity test settles 17 entries.

| Arity | Ranks |
|---|---|
| 1, same operand repeated | 7553980, 7553983, 7553994 |
| 1, including nested clocks and frames | 8064653, 8158886, 8158901, 8158956, 8431403, 8759903, 9510034, 9512278, 9679728, 9679853, 9680154, 9680662, 9708881 |
| 2 | 9361565 |

In the last example $X_{i+1}b c=X_i c M b$. Supplying just one operand would hide the fixed recursive call behind a lambda. With two probes the rule is immediate.

### When the operand controls the number of calls

Consider **9680144**. Here $X_0=M$, $X_{i+1} b=b X_i(R b)$ and the answer is $X_n M$. On all pure inputs b, $X_i b$ is pure. A positive numeral $C_t$ requests t iterations of $X_i$ from $R b$. A nonempty frame gives its first child to $X_i$, then appends the remaining children and $R b$. An empty frame gives $X_i(R b)$. A constant function erases $X_i$.

The [second automatic rule](../wide600.py) generalizes this calculation. Let $S a b=b\,a\,v_1(b)\ldots v_r(b)$ where $r\ge1$ and each v is pure data code using b. Allow $M S$ with an arbitrary pure seed and any pure arguments. Also allow $S S M=M S\,v_1(M)\ldots v_r(M)$. If necessary supply one extra M probe. On numerical b, use $v_1(b)$ as the seed of t calls to the preceding map, then the remaining operands. On an empty frame the first call uses $v_1(b)$. The other cases work exactly as before. In **10179538** the v list is $(b,R b)$, and in **10182659** it is $(R b,b)$. The two programs start from different seeds and finish with different probes.

One step at level $i+1$ therefore costs a scan with at most x calls to the previous level and at most $x+c_0$ pure applications for a fixed constant $c_0$, x bounding all starting sizes and n. The numerical count and frame length come from the original argument before constructing the v list. This gives a uniform bound $F_{\omega+c(i+1)}(x)$ at level i for a fixed sufficiently large c. The base is pure application. In the induction, one successor over an increasing majorant g pays for x calls from size x, and two pay for any fixed multiple of x calls on a tail, since $g^{[x]}(x)/x$ tends to infinity. A fixed number of further successors covers the constructor and copy overhead. The recipe and starting cutoff are uniform in i.

Even this estimate gives a bound **below B**. For $z=L(n)$ we have $z>c(n+1)$ eventually, so $F_{\omega+c(n+1)}(n)<F_{\omega+z}(z)=L(L(n))$. The initial seed, probes and other fixed data expressions cost at most $F_{\omega+c_1}(n)$ for some fixed finite $c_1$, so z also covers their size. For the generic family a fixed number of final data applications costs at most one more L, which remains below B. B already beats every fixed number of L calls. This estimate leaves the comparison with L itself open.

The similar **8158951** has $X_0=M$, $X_{i+1} b=b X_i b$ and returns $X_n (R M)=X_{n-1} M(R M)$ at positive n. Every $X_i$ maps positive numerals to positive numerals since $X_{i+1} C_t=X_i^{[t]}C_t$. Thus the result is a nonempty frame, a miss.

### Two ways to keep the residual operators small

For **9386873**, $X_0=M$ and $X_{i+1}=X_i(X_i M)R$. In addition to pure data permit $[R]_p=\lambda z.R^{[p]}z$ with $p>0$. Either type sends pure data to pure data. A pure value applied to R yields a power for a numeral, a pure value for a constant or nonempty frame, and R itself for I. A nonempty frame starts with $R u$, already pure. This closes the induction. Each update uses elementary operations and a bounded number of pure applications, since a power simply adds p unary frames. One final M probe suffices. The resulting bound is below L by the same data estimate.

For **9384016**, take $W a b=b(b a)$, $U_i=W^{[i]} M$, $X_0=M$ and $X_{i+1}=X_i M W$. Use the following different data. Height zero consists of positive numerals. Height $i>0$ consists of positive composition powers $[U_i]_q$, including $U_i$ itself. They normalize because each $U_i$ for $i>0$ sends a variable-headed term with normalizing children to another such term. A positive power at positive height has **one** leading binder before a rigid variable head, hence misses.

Numerals on the left exponentiate or repeat a power. A single $U_i$ with $i>0$ acts by

$$
 U_i C_t=[U_{i-1}]_{t^2},\qquad
 U_i [U_j]_q=U_j^{[2q]}U_{i-1}\quad(j>0).
$$

At zero height $[M]_v$ is $C_{n^v}$. To prove closure, show a single positive $U_i$ on height j yields height at most $\max(i,j)-1$. At maximum d first treat $i=d$ and $j<d$. All the inner calls then stay below d. Next handle $j=d$ and $i\le d$. Every inner call acts by $U_d$ on height below d, just proved. A power is a counted scan of these single calls. There are two scan stages per height. Using unary indices and counts, the preceding cost argument again bounds an application by $F_{\omega+1}$ on a tail.

Adjoin powers $[W]_p$. Either kind of value sends M into the previous data, since $[W]_p M=U_p$. On applying those data to W a numeral emits another W power. A positive power of $U_i$ starts with $U_i W=U_{i+1}$ and completes a data scan. Thus every update costs a fixed number of these bounded operations even when a new height comes from a previously computed numeral. An extra M probe puts the answer back in the data. A fixed number of successor rows beyond $\omega$ covers n updates and readout, eventually below L.

### Short reductions for the other entries

Write $a[b]_j$ for j further copies of b as operands. The estimates below only need $n\ge16$. The exact sources behind these abbreviations are reconstructed from [named lambda terms](../wide600.py) and compared with both the rank enumerator and the saved BLC.

* **5171364.** For a fresh y put $X_0=K y$, $X_{i+1}b=b(X_i b)$. The answer $\lambda y.X_n M$ is $\lambda y.M^{[n]}y=C_{n^n}$.
* **7553387.** The answer $(\lambda a b.b R)[M]_n$ starts with $M R$ after two operands, and $R^{[n]}M$ after three. This constructs a pure tree and all remaining applications are pure.
* **9566544.** From $X_0=K K$ and $X_{i+1} b=X_i b b$ we get $X_n M=(K K)[M]_{n+1}$, numerical by direct application.
* **9680516.** From $X_0=M$, $X_{i+1}b=b(R b)X_i$ we have $X_{i+1} M=X_i[M]_n$. Thus $X_n M=M[M]_{1+n(n-1)}$.
* **9680738.** From $X_0=M$, $X_{i+1}b=b(K X_i)b b$ we have $X_{i+1} M=X_i M$ since a positive power of a constant function fixes it. The answer is $M M$.

Three more use $V a b=a b b$, $G_i=V^{[i]}V$, so $G_i b=b[b]_{i+1}$ for $i>0$. Each of **9528213** and **9528331** gives $M V V M=G_n M$, a numeral by repeated exponentiation with a primitive recursive bound. In **7771620** start at V and replace a by $a M a$ a total of n times. First comes $V M V=M V V=G_n$, then $(G_n M)G_n=[G_n]_p$ for a positive index p. Since $G_n$ preserves positive numerals, $[G_n]_p M$ is another such numeral. Applying it to $[G_n]_p$ changes only the exponent. Each power of $G_n$ builds a nonempty application tree with a single leading binder and therefore misses.

### Three divergences

For **7195295** put $F a=a(\lambda b.M a(K b))$, $Q_i=[F]_i$. The answer is $F F$, with $Q_1$ reducing to F. For $n\ge2$,

$$F Q_i=F^{[i]}Q_{ni-1}.$$

Indeed $M Q_i(K b)$ starts with a call of F on $K b$, which returns b. There remain $ni-1$ calls of F. The new exponent is positive. F demands its operand, so the first demanded $F Q_i$ keeps giving another such call. This is the [divergent clock rule](526-square.md) and rules out weak head normalization.

For **8761880** use $T' b c=c M b$ and $W_i=(T')^{[i]}T'$. This is A with its last two arguments exchanged. From I the first three moves give $T',W_1,M M M=C_p$. The next three give $[T']_p,W_p,W_p T'$. This last expression diverges at weak head by [the strip theorem](512-strip.md). Every later move demands its predecessor.

For **7493433** repeat $a\mapsto a a$ from $K T'$. The first three moves give $T', W_1, W_1 W_1=W_{n^n}$. The fourth is a divergent diagonal by [the pair lemma](512-strip.md#a-pair-lemma-for-both-parities). The two strip applications only require the quoted tail cutoff.

## Reproduction and limits

Run **python3 -B wide600.py** and **python3 -B -m unittest test_wide600** from the project root. [The checks](../test_wide600.py) cover positive and negative syntax, the two phase shifts, the exceptional early inputs of A and reductions on open variables. These finite checks support handwritten proofs. The exact score comparison for A uses the growth estimates from notes 297 and 479. No huge numerical output is expanded. The [census](606-census.md) uses these results together with the other families. These arguments have no Lean verification.
