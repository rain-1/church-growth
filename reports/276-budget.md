# 276. Why every shorter record has a primitive recursive bound

For the [partial numerical score](275-partial.md) we can prove a ceiling without computing the entire numerical domain. Apply a closed program to $M=C_n=\lambda f x.f^{[n]}x$, using full β-normalization without η. A literal numeral $C_k$ earns k. All other outcomes leave the previous record intact.

**Claim.** Every program through 28 bits has a primitive recursive upper bound on its running numerical record. Through 29 bits, every program except [P](280-exchange.md) and [H](277-feedback.md) has running record eventually strictly below H.

## Coverage

[partial29.py](../partial29.py) checks for duplicates, parses every source as closed, re-encodes it and compares the total count with the BLC counting recurrence. The input is the frozen [32-bit archive](32-census.md). We reuse its domain, size law and strict index results. See [counts by length and method](../results/partial29/coverage.csv) and [all 4,394 additional comparisons](../results/partial29/bounds.csv). Small β simplifications in the last file are justified by confluence. Every bound only has to hold on a tail.

| First applicable reason | Programs |
|---|---:|
| Finite full-normalization domain | 818 |
| Archived size law | 348,111 |
| Remaining archived strict indices | 300 |
| No numerical tail values, all residues excluded | 3,720 |
| Positive arithmetic extraction | 283 |
| Data carried by a normalization or shape proof | 318 |
| Other inductions and direct comparisons below | 73 |
| **Total** | **353,623** |

A finite prefix contributes a constant. For a primitive recursive bound b on any successes on a tail, take the maximum of b through N and that constant. This is primitive recursive even if finding successes is difficult. For the size laws use the [upper end of the size ordering](31-leaders.md), at most $5G^{[n]}(n)+8$ eventually, with $G(x)$ iterating $y\mapsto y^y$ exactly x times from x. The [index expressions](29-indices.md) use arithmetic and a fixed syntax of counted loops. The `absent` rule in the new ledger requires a [whole mask](275-partial.md) of zeros. Infinitely many misses alone would be insufficient.

## Read the bound off the proof

In 293 cases we reuse [positive.py](../positive.py) **without** its general higher-order arrow policies. The permitted policies are exactly `lazy, constant, early, affine, safe, orbit, neutral, wrapped, linear`. We claim that their successful derivations on a closed program supply primitive recursive normal-form size bounds for positive inputs. This is a property of the proof rules. Termination alone would say far less.

Give each value in the finite proof a concrete representation, retaining information the original proof erased. We may work up to β-conversion. Store syntax using de Bruijn indices and fresh rigid names with explicit scope. The following operations on finite strings and integer counters are primitive recursive.

* A positive numeral carries its index. Application to another exponentiates. A composition power carries its base and actual positive multiplicity. Applying a numeral to a power multiplies multiplicities. A closure carries its fixed body and data for the environment. The `early` policy precomputes independent subexpressions, so it only changes what is captured. A constant carries its payload.
* A rigid value carries a neutral normal form, a variable with normalized operands. Append another normalized operand by syntax construction. An arbitrary normal value carries its normal form. Where allowed it can be applied to a rigid by a single substitution or neutral append. No new redex arises because the substitution has variable head.
* Affine values carry closed affine normal forms. Composition by a numeral can expand into that many fresh copies applied to a fresh argument under a binder. Every binder is still affine. Affine application and normalization strictly decrease tree size per contraction, so a size-bounded loop suffices.
* Under the `safe` policy the only introductions of SAFE start from constants or previous SAFE values and preserve this invariant. Repeating a constant a positive number of times gives that constant. Its normal payload suffices. The other policies used here do not introduce general SAFE maps.
* WRAPPED is a neutral normal form under zero or more unused binders. It acts by discarding a binder or appending a normalized operand. The only arrow targets used here map rigids to rigids or wrapped values to wrapped values. The checks require normalizability as well as closure on arbitrary members. Store the map's normal form. Substituting a wrapped neutral for a parameter of a normal body can only expose redexes that discard arguments as they peel unused binders. All further applications have neutral heads. Hence this action is primitive recursive, including a positive counted composition. Normalize such a composition under a fresh rigid, a member of both domains.

To see why these local rules suffice, order **completed** application and normalization judgments by completion time. A re-entry into a pending judgment fails. The application of a closure performs a fixed syntax traversal with earlier proved calls. Normalization of one opens it on a fresh variable and uses earlier judgments for application and readout. A widening to NORMAL first invokes a proved readout. An abstract cycle or invariant in a power application means we can loop for the **actual** stored count using earlier transitions. Keep the concrete state on each lap. The proof never requires the concrete values themselves to repeat. If the first step enters one class and subsequent steps another, use the proved first-step and successor judgments in their respective positions. These are finite programs by composition and primitive recursion in completion order. They compute representatives and ultimately a normal form. Any numerical index is bounded by its unshared size. An unrestricted callback on numbers would invalidate the data argument.

Another 25 cases use [dag38.py](../dag38.py) with cap 6, modulus 2 and mode zero only. The classes $6+2t,7+2t$ cover the tail. Here too, use each finite abstract state as a data layout with exact counts in the slots. An abstract cycle selects which earlier application judgment to execute on each lap. Successful memoized calls form a finite acyclic derivation. No discarded prefix or speculative collapse is used. At the final fresh-variable test a malformed neutral supplies no score. For a unary word carry its actual length, incrementing when the fresh function is applied. Thus a success has a primitive recursive index bound even though the test itself forgets length.

## The last 73

These are the remaining labels in the ledger. In the descriptions below assume $n\ge3$, put $I x=x$, $K x y=x$, $R x y=y x$, and use brackets for iterations.

* **32 previously proved elementary cases.** Four [affine expansions and six neutral-power maps](12-closure.md), two appending threads, the peeling pair, a reverse seed and two ways of feeding K from [notes 9](09-orbits.md) and [13](13-iterators.md), thirteen [projections](15-words.md) and three [towers](06-families.md). For affine expansion first perform n substitutions by primitive recursion, then use size descent. A neutral-power map at the next level uses a fixed finite expression of application, wrapping and calls of the previous map. Expand that expression n times from a fresh rigid, respecting argument substitution. Evaluate the resulting first-order tree bottom up using the neutral algebra of note 12. Its values are data, including explicit repetition counts. There is no iteration of an unknown map by a newly computed index here. The other rules store numeral indices, finite strings and binder counts, with each update given in the cited inductions. Positive powers of the projection $P_j x=K^{[j]}x$ multiply j by the count. All are counted loops on data.
* **10 compositions.** Start the iterator at a fresh f. The action on a fresh x is a composition of f and unary operations from $M,K,K^{[2]},R,\lambda b c.b c$. The actual trees are listed under `composition`. For example $a\mapsto M(\lambda b.a(K b))$ repeats the old word after K, n times. A step $\lambda a b.M\,a\,(M b)$ puts M on the input side of n copies of the old word. The outer clocks in these ten rows are $n,n^2,n^n$. In every resulting word the rightmost operation is different from f. Each such operation gives an abstraction on any input. A subsequent f on an abstraction produces a malformed word, and further f applications preserve that failure. Another non-f operation restores an abstraction. Hence the final body cannot be $f^{[k]}x$.
* **Seven rigid heads.** Three steps $X' b=X b V$ from M use $V=K X,K b,C_0$. On a fresh b the first step already has rigid head b, and successive steps only append. The result has just one binder. Four other iterators start from a fresh f. For $X' b=X(M b X)$ the operand passed down to f from fresh x always has head x with at least one argument, since $M b X=b^{[n]}X$. For $X' b=M(X b)X$ the head f has at least two operands after the first level, and this persists. For $X'=M(\lambda b.M b X)$ each inner action preserves a rigid head x and appends at least one operand. For $X'=M(\lambda b.X(K b)b)$ the first inner action has head f with two operands and all subsequent inner and outer actions retain that obstruction. These arguments hold on arbitrary operands where the prior action already has head f with two operands.
* **12 reversals.** The basic expression $(R^{[d]}A)B=B(R^{[d-1]}A)$ has $d=n,n^2$ or $n^n$. For B a positive numeral it repeats the append of $R^{[d-2]}A$ under a fresh variable. Here A is M, $M M$, $K M$, zero or a fresh variable. This is primitive recursive syntax construction, including an extra outer binder where present. With $B=K M$ the result is M. A further power of the appender repeats the same payload. The step $X' b=X(R b)$ from M yields $\lambda b.M(R^{[n]} b)$ by substitution. Finally $X'=X(K(R X))$ from M visits $K(R M)$, then $R M$, then adds one R each time because a reversed argument applies the constant to its child. These computations use only counted appends.

The remaining **12** rows require a little more care.

## A tower of lists that never scores again

For `00010110000101101000011011010` the step from M is $S X=X X(R X)$. This is a different parenthesization from [the earlier tower](06-families.md). Put $X_0=M$. We prove $X_i X_i=C_{k_i}$, with $k_i\ge2$ of the same parity as n. Thus

$$X_{i+1}=(R X_i)^{[k_i]}.$$

This appends $k_i$ copies of $X_i$ to its argument. It has a single leading binder and cannot score.

Inductively maintain also that $C_z X_i X_i$ is numerical with the same parity and index at least two for every such z. Both claims start by exponentiation. The self-pair of the new appender reduces to a left-associated chain of $2k_i$ copies of $X_i$. Use the old self-pair, then the old extra property for every remaining pair. This proves the new self-pair. Now $C_z X_{i+1} X_{i+1}$ starts with the new self-pair and uses $z-1$ further appender actions. They append $k_i(z-1)$ copies of $X_i$, an even number regardless of the parity of n. Again consume pairs. This proves the induction without a bound on the sizes of the lists.

## The last eleven

* **One probe.** For $X_0=M,\ X_{i+1}b=X_i(b b)$ the program returns $M X_n$. For every $z\ge2$ the action of $X_n$ on $C_z$ gives index at least $z^z$, as does the n-fold composition. Use the [growing-exponent obstruction](275-partial.md).
* **Seven three-leaf arrangements.** The six direct programs and the right-rank indirect program in [note 281](281-six.md) all lose to H. The direct Ackermannian member is the only one of these seven for which a primitive recursive bound or a missing tail does not suffice.
* **Three exceptional programs.** The two [exchange programs](280-exchange.md) are P and Q. Q stays below H and P crosses it infinitely often. [H](277-feedback.md) itself supplies the reference value.

The count above can also be checked without grouping the old methods. There are 73 rows, including 10 compositions, 7 rigid heads, 12 reversals, the nested list, the probe, 7 three-leaf arrangements, two exchange rows and H. All remaining rows are precisely the elementary cases in the first bullet.

## Consequences and replay

The elementary bounds, exclusions and finite domains apply to every shorter program. H strictly dominates the resulting bounds eventually, by the finite-level domination argument in [note 281](281-six.md). This proves the minimum length and leaves exactly two maximal records. This is a computer-assisted argument relative to the archived coverage and proof rules, without formal verification.

```sh
python3 partial29.py
python3 -m unittest test_partial29
```
