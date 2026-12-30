# 565. A Church-input enumerator needs at least 41 bits

**Update.** [Report 574](574-choices.md) resolves all seven remaining cases at 41 bits and raises the lower bound to 42. The earlier frontier below is preserved.

[Incoming census](561-census.md) · [Automatic prover](../observe565.py) · [All 501 decisions](../results/choice565/decisions.csv) · [Seven survivors](../results/choice565/remaining.csv) · [Replay](562-replay.txt)

**Computer-assisted theorem.** Among all 283,817,255 closed BLC terms through 40 bits there is no U such that
$$
\forall P\text{ closed}\quad\exists n\ge0\qquad U\,C_n=_\beta P.
$$
Here $C_n=\lambda f x.f^{[n]}x$ is supplied for free. Only the closed source is charged. Equivalence is β conversion without η, including targets with no normal form. Together with [our 90-bit enumerator](552-fold.md) this puts the minimum in **[41,90]**.

This raises the lower end by one bit. We also reduced the next frontier from 370 to **seven**. This question is separate from the smallest source whose running maximum of successful Church scores eventually beats every total computable function. That interval remains **[35,90]**. A program missing a particular lambda term can still have an extraordinarily large numerical record.

## Accounting for every source

[Report 561](561-census.md) screened every closed program through 41, leaving 131 open at 40 and 370 at 41. Its shortcut for a shorter closed reduct is legitimate by induction on source size. Once all smaller sources are ruled out, a program convertible to a shorter one cannot enumerate either. We reused that census. This round rechecks the [remaining sources](../results/choice561/remaining.csv) from their original bits. Counts use the first successful proof per source.

| Exclusion | 40 bits | 41 bits |
|---|---:|---:|
| [Diverges on every supplied argument](562-front.md) | 77 | 69 |
| Cannot demand two arguments of the input | 15 | 22 |
| Missing head arity | 26 | 134 |
| Affine after the first duplication | 0 | 6 |
| [No bare marker](566-exposure.md) | 8 | 105 |
| [Exposure with eraser suffixes](566-exposure.md) | 1 | 0 |
| [Exposure with arbitrary suffixes](566-exposure.md) | 1 | 1 |
| A fixed stack of divergent arguments prevents every return on the tail | 3 | 22 |
| Identity impossible by flow | 0 | 4 |
| **Open** | **0** | **7** |

We use weak-head computation with a call-by-name argument stack. Stop at a lambda when no argument is waiting or at a rigid atom with any number of pending arguments. A rigid head cannot lose, gain or change the order of its pending arguments by reducing inside them. By confluence and head standardization, conversion to a specified rigid head with k arguments therefore requires exactly that observation. The same reasoning lets us distinguish a leading lambda from a term with no weak head.

## The shape of a return

First run U on a fresh atom. If it returns a lambda before demanding the atom, or reaches the atom with zero or one pending argument, every numeral input gives a leading lambda. This misses even the self-reducing $\Omega=(\lambda x.x\,x)(\lambda x.x\,x)$.

The next test is more selective. Give the candidate a numeral and then a fresh z. We ask how many pending arguments it can have if it exposes z. For each positive k there are infinitely many distinct normal forms $\lambda z.z\,C_j\,I\cdots I$ with exactly k arguments after z. Hence missing one positive arity for **all sufficiently large** inputs disproves enumeration, whatever happens on the finite prefix.

### An additive rule and a multiplicative rule

Fix a small cutoff h, here eight. For $n>h$, collect possible arities from zero through h. These are overestimates for any operator H assembled using the source code, $C_n$, applications and closed captured values made in the same way. To expose z in $H\,z$, head evaluation must first reach an abstraction in H. Every such abstraction comes from a code site or the numeral. Examine each source binder $\lambda x.B$.

* An unused binder cannot give z. A body starting with another lambda cannot either.
* If the body is x with j arguments, include j.
* If the body is $F\,(x\,A_1\cdots A_j)$ with x absent from F, close the set under adding j. Indeed $F\,w$ on a fresh marker w must first expose w with some number r of arguments. Otherwise the operand is never demanded. Substituting it for w gives z with exactly $r+j$ arguments. The trace for r is strictly shorter, since we already consumed the original binder. For any shape the checker does not handle it admits all possibilities.

The outer numeral binder leaves a lambda. The inner binder, when the consuming closure has captured F, produces $F^{[n]}z$. If $F\,w$ does not expose w, this cannot expose z. If it does with r arguments, the same open trace applies to each of the n layers and gives **exactly nr**. The previously pending arguments stay behind the newly added ones. For $n>h$ only zero can contribute a small arity, and then the strictly shorter trace for F has already witnessed zero. Thus we add no rule for the numeral.

Induction on the length of a finite trace proves the estimate. The checker computes the least set from the source rules by ascending arity. It tries the original program and one pass of disjoint outermost β contractions. In the ledger `arity-1-3` would mean one such pass and an omitted arity of three. No bound on n or the actual runtime is used.

### When duplication exhausts itself

Six 41-bit programs have the form $\lambda m.m\,D\,(m\,(\lambda u.Q))$ where $D=\lambda x.x\,x$ and Q is closed and affine, meaning each binder is used at most once. At positive n the seed applied to any argument reduces to Q. The first D step on the seed therefore yields Q up to conversion. Every subsequent self-application joins two closed affine representatives. The result has an affine representative at every positive input. Contraction preserves affinity, so infinitely many normal forms, for instance S under arbitrarily many unused lambdas, remain unavailable.

## A flow analysis for every large numeral at once

The [earlier flow analysis](562-front.md) reasons about one term. Here we give a finite description to infinitely many arguments. For a lower threshold m use
$$
\lambda f x.f^{[m]}T,\qquad T\longrightarrow x\quad\text{or}\quad T\longrightarrow f\,T.
$$

This denotes a grammar, with T in the scope of both binders. Every actual numeral at least m is an instance. Allowing different unfoldings on different visits only enlarges the possible results.

The analyzer uses a finite graph of code and captured environments. Variable operands forward existing addresses. A suspended nonvariable argument is given the address obtained by retaining its syntax and truncating its captured address tree to depth d, with unused entries omitted. At zero just the syntax remains. The full argument node sends all its answers to that address. Truncating a forwarded address again at the same depth has no effect. If a node and its truncation coincide, their answer sets already agree.

Demand the root. A lambda returns its closure immediately. An application demands its operator. Whenever an operator lambda arrives, bind the suspended operand, demand the body in the extended captured environment and propagate its results. T inherits all results from x and from the application of f to the same suspended T. Along every result inclusion, demand travels backwards. New inclusions transmit old results, and new results travel along old inclusions. Merge identical keys, and saturate. Stopping at a work cap gives no proof.

As in [562](562-front.md#lazy-closure-flow-with-forwarded-addresses), induction on a finite concrete evaluation shows that all possible relevant answers are included at saturation. For T use the seed edge when the residual length is zero and the application edge otherwise. This amounts to following a finite unfolding of the grammar, so the self-reference adds no circular assumption. There are two observations.

1. Supply seven copies of Ω after the numeral. A special bottom node has no head return. If the root set is empty, the program cannot give any of the infinitely many normal forms $\lambda x_1\ldots x_7.C_j$ on this tail of inputs. This says nothing about whether it returns a first lambda before those seven arguments are supplied.
2. Supply z instead and ask for z **with no arguments**. A rigid marker applied to even one argument cannot produce the bare marker as a head result. Its pending count can increase, but the operator cannot resume. We keep all returned lambdas and discard marker results above the requested count. If bare z is missing, also check every smaller input directly. A finite answer differing from bare z at every one of them excludes I. A timed-out prefix check is inconclusive.

For example `strict-3-2` means the first observation with address depth three on all inputs from two. The [last three difficult sources](566-exposure.md) led to separate proofs about the first encounter with z.

## The remaining seven

All seven have the form $(\lambda x.x\,x)\,X$. The [CSV](../results/choice565/remaining.csv) gives exact BLC sources and reducts. Write $E(t)=\lambda u.t$ with a fresh u.

| Closed-source rank at 41 | X |
|---:|---|
| 221744015 | $\lambda m a.m\,a\,(\lambda b.b\,E(a)\,m)$ |
| 221787136 | $\lambda m a.a\,(\lambda b.a\,b\,m)\,E(m)$ |
| 221787137 | $\lambda m a.a\,(\lambda b.a\,b\,m)\,(\lambda b c.c)$ |
| 221793017 | $\lambda m a.m\,(\lambda b.a\,b\,m)\,E(a)$ |
| 221808117 | $\lambda m a.a\,(\lambda b.a\,b\,E(m))\,m$ |
| 221828044 | $\lambda m a.m\,(\lambda b.a\,m\,E(b))\,a$ |
| 221828067 | $\lambda m a.m\,(\lambda b.b\,E(a)\,m)\,a$ |

This is a shortlist for a particular property. No positive evidence for enumeration follows from surviving these tests.

## Reproduction

Run the following from the repository root with Python 3.10 or later.

~~~sh
python3 -B front562.py
python3 -B observe565.py
python3 -B -m unittest -v test_observe565 test_choice561
~~~

The second command regenerates both CSVs. The [tests](../test_observe565.py) recompute ranks, replay every decision, compare with direct finite observations and exercise controls including the 90-bit enumerator. To regenerate the original list of 501 as well, start with [the full 561 commands](561-census.md#results-and-replay). This is an ordinary computer-assisted result with hand proofs of the rules, without a Lean certificate.
