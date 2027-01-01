# 656. Why the 22-bit winner survives two larger budgets

~~~text
0001010110100001101010     S m = m m (λa.a a) m
~~~

Use full β-normalization without η on $M=C_n=\lambda f x.f^{[n]}x$, charging only for the closed source. Compare the **pointwise unshared BLC size of every kind of output** on a tail. Among programs normalizing on all sufficiently large inputs, **S is the unique eventual winner at budgets 22, 23 and 24**, relative to the [archived order of explicit size laws](34-order.md). Its answer has length

$$
5D^{[q]}(n)+6,\qquad D(x)=x^x,\quad q=n^n,\qquad n\ge2.
$$

Indeed $M M=C_q$ and the update squares a numeral under *application*, $C_x C_x=C_{x^x}$. At zero $C_0 C_0=I$, so the answer is $C_0 C_0=I$ again. One returns $C_1$. Thus S is total.

The closest obstacle to a cheap bound is the 23-bit
$$
\lambda m.m\,m\,(\lambda a.a\,m)\,m.
$$
It spends exactly the same q updates and produces the same first index. But its update is $x\mapsto n^x$. The **base** never gets the new value. The second update falls strictly behind, and monotonicity keeps it behind forever.

## Coverage

[The checker](../early656.py) replays the following finite comparison on the [source archive](../results/order32/programs.csv.gz). It checks closed encodings, distinctness and per-length counts through 24. Exclude finite domains by [the domain census](23-census.md). Among the [assigned laws](../results/order32/laws.csv) in budget, law 6338 is constant in phase and has a strictly higher eventual branch rank than every branch of every other law. There is only one source with this law through 24. The remaining nonfinite sources lacking a law are these.

| Length | Affine | Passive | Arrow | Seed | Power | Total |
|---|---:|---:|---:|---:|---:|---:|
| through 22 | 0 | 0 | 0 | 0 | 0 | 0 |
| 23 | 7 | 27 | 10 | 3 | 5 | 52 |
| 24 | 10 | 44 | 7 | 7 | 2 | 70 |

Every one of the first four groups has an elementary upper bound, meaning a fixed-height tower of twos over a polynomial in n suffices. That is eventually smaller than S since $D(x)\ge2^x$ at $x\ge2$. The last group uses direct comparison. The finite census permits taking a common threshold. We give no explicit cutoff for the whole archive.

## A syntactic test for elementary growth

An unapplied power can be normalized by applying the update repeatedly to a fresh neutral variable z under a binder. With the optional extra outer variables also treated as fresh, the test accepts clocks $M f$, $M(M f)$ and $(M M)f$. Their counts are $n,n^2,q$. For the middle identity, $M f$ is a waiting composition power of f. In all three cases the eventual answer is the abstraction over z, with the other outer binders retained.

If f is closed affine, the unrolled expression is affine. Every β contraction reduces node count, so its normal form is elementary. For a second rule we infer a class preserved by the same update. The important distinction is whether an operand **will ever be used as an operator**.

* Z is a neutral normal form, a variable head with zero or more normal operands.
* P is a waiting context $\lambda t.E[t]$ with a neutral head independent of t and a single occurrence of t in a passive position. Substituting any normal form there gives another neutral normal form with no new redex. For instance $\lambda t.z\,t$ works. Compositions retain this property.
* V is Z or P with any number of extra unused leading binders, including none.

An application with left side Z or P and any normalizable argument gives Z. With left side V it gives V, since a leading unused binder simply drops the argument. An unused abstraction over a V gives V. A positive numeral applied to a Z or P gives P by repeating the corresponding context. It acts as the identity on **values with at least one unused leading binder** in the sense that $C_a(K x)=_\beta K x$ for $a>0$, $K x y=x$. Therefore it sends V to V. On K itself it gives $\lambda t.K^{[a]}t$, which adds $a$ unused binders when supplied an operand. The rule only uses this last operator on a V or as inert data.

The checker also tracks products of input numerals, evaluated by $C_a C_b=C_{b^a}$ for positive indices. Any such tree within the fixed update has elementary index. No variable state is assigned to this numerical class. Closed affine subterms and ignored abstractions over known values are legal inert arguments. To prove an invariant the test checks a whole step from Z, from both Z and P, or from the union V.

Here is why class preservation gives a useful bound. Count ordinary syntax nodes, ignoring index lengths for a moment. Passive plugging costs at most the sum of sizes. Applying a numeral of index a to a passive value needs at most a copies and a linear number of extra nodes. A fixed update consequently sends size v to at most $E(n)(v+1)$ for some elementary E. A fixed number of additions and multiplications by elementary coefficients suffices. Iterating even q times leaves an elementary bound, since $(2E(n))^{q+1}$ is elementary. In a closed tree each variable's de Bruijn index is bounded by the node count, so converting to bits costs at most a quadratic overhead.

This covers 71 exceptions by the passive rule alone. For instance $m\,m\,(\lambda a.m\,(a\,a))$ has q steps with a self-application inside each one. The state starts neutral. Applied to itself it stays neutral, and the outer M makes the next passive context. No such step can place the argument into function position.

## Seventeen remaining updates on a variable

All arrow cases are $M(\lambda a b.\ldots)$ with a possible additional binder c. Let $F_0=z$, and $F_{i+1}$ the update on $F_i$. Below write a for $F_i$, b and c for fresh variables. The first column is the new body after b. Every row bounds the printed normal form of $F_n$.

| Body | Calculation |
|---|---|
| $b(a M)$ | The payload starts at $z M$ and each next one applies M to the preceding passive or neutral value. |
| $b(M a)$ | First payload $M z$. Thereafter $a=\lambda y.y\,u$, so $M a$ just appends n copies of u to its variable. |
| $a(b M)$ or $a(b(K b))$ | Repeatedly replace b by $b M$ or $b(K b)$, then apply z. All heads in the chain stay neutral. |
| $a(M b)$ or $M(a b)$ | Apply M repeatedly to b before using z, or to $z b$ after using z. These are passive iterations. |
| $M(b a)$ | The argument of M is neutral, containing one copy of a. |
| $a b M$ or $a b(K b)$ | Starting at $z b$, append M or $K b$ each time. |
| $M b a$ | Surround a by n applications of b. |
| $a M b$ | After i steps the body is z followed by i copies of M and then b. |
| $M a b$ | After i steps the body is $z^{[n^i]} b$. |
| $\lambda c.c(a c)$ | Each step ignores b and introduces one fresh c. The first inner call is $z c$. All later calls to a discard c. |
| $\lambda c.a(c c)$ | Again the first application gives $z(c c)$ and every later a discards its argument. |
| $\lambda c.a c c$ | Already stable at $\lambda b c.z c c$ after one step. |
| $b(a(K b))$ | From step one the operator acts by applying its argument to a payload. At $K b$ this always returns b. |
| $a(K b)b$ | The body at i is z applied successively to $K^{[i]}b,K^{[i-1]}b,\ldots,b$. |

These formulas use linear copying by at most $O(n+1)$ per step or directly give elementary lengths. In particular constructing a payload under a binder here never requires expanding a numerical hierarchy.

## Ten seeds and seven numerical comparisons

Use $I=\lambda x.x$ and $Z_0=C_0$. An update listed with seed v means $M\,(\mathrm{update})\,v$, unless a clock is specified explicitly. Lower-case y in the first two rows is an extra outer bound variable.

| Update or expression | Seed or continuation | Normal form calculation for $n\ge3$ |
|---|---|---|
| $x\mapsto x\,y$ | M or I | From M, the second call gives $y^{[n]}y$. From I the first gives y. Remaining arguments append to a neutral head. |
| $x\mapsto x\,x$ | $K y$ | First call gives y. Neutral duplication then only doubles node count up to a constant. |
| $x\mapsto K(M x)$ | M | First gives $K C_q$. Every later step adds one K. |
| $x\mapsto x K$ | M | First gives $\lambda t.K^{[n]}t$. The other $n-1$ applications insert K then peel off binders. |
| $M(M(\lambda a b c.a)M)$ | | The inner iteration gives $K^{[2n]}M$, fixed by applying M. |
| $M(\lambda a.a a) M I$ | | A positive numeral on I gives I, regardless of its index. |
| $\lambda a b c.a c$ | M | Output $K^{[n]}M$. Each a is an abstraction, so $\lambda c.a c$ β-normalizes to its normal form even without η. |
| $\lambda a b.a(K b)$ | M | Output $\lambda b.M(K^{[n]}b)=_\beta\lambda b.K^{[n]}b$. |
| $M(\lambda a b c.a)M M$ | | Peel one of the $2n$ unused binders. |

For the power group let $e(x)=n^x$. Five sources take $x\mapsto x M$ with count n and seed $Z_0$, $M M$ or K, or with seed M and either one extra final M or one outer application of M. Starting at $Z_0$ or K reaches M in two steps. The seed $M M$ starts at $D(n)$. An extra final M applies e once more, and an outer M replaces the last index u by $u^n$. All these updates from indices at least n are bounded by D, giving at most $D^{[n+1]}(n)$, strictly below $D^{[q]}(n)$. The sixth source with q steps is the base-frozen near miss at the start of this report. The last uses self-application with seed $K(K M)$. It reaches M after two updates and then makes exactly $n-2$ D steps. This completes the exclusions.

## Replay and scope

Run **python3 -B early656.py** and **python3 -B -m unittest test_early656**. The [tests](../test_early656.py) replay the partition, verify the winning source, check some easy and deceptive reductions, and reject unsupported examples. The generic rules are sufficient tests. The arrow, seed and power arguments match complete sources individually. The comparison inherits the previous archive's law and domain proofs. It makes no claim that every remaining pair has been sorted.
