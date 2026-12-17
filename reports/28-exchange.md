# The third input and the missing binder

Use full β-normalization on Church inputs Cₙ = λf x.fⁿ x, without η. The question is whether every result has exactly this shape for some output index. The [29-bit census](27-numerals.md) had two cases where a finite counterexample required a symbolic argument. Both give numerals at zero, one and two.

Put R x = λy.y x and M = Cₙ. Write U = Rⁿ M, with superscripts denoting iteration.

| Program | Output |
|---|---|
| 00010110010110000001101101010 | Uⁿ M |
| 00010101011000000110110101010 | U M M |

**At n = 3 both outputs have exactly one leading lambda.** The ordinary evaluator can run out of space trying to discover this.

## A cancellation lemma

Let A and B be arbitrary positive Church numerals. Put L = R A, V = R L and W = R V. Write B = Cᵦ. Then V² B is a positive numeral. Indeed

    V B    → B L
    V² B   → (B L) L →* Lᵇ L
    L L    → L A → A A.

The first of the b steps yields a positive numeral. Every remaining step applies the current numeral to A, preserving positivity by exponentiation. This proves the lemma without computing the index.

For the first program at three, take A = B = C₃, so U = W. We have

    W² C₃ →* (C₃ V) V →* V³ V = V² (V V).
    V V   → V L → L L →* A A.

Thus W² C₃ is a positive numeral Q by the lemma. Its successor under W is Q V. Since V appends L to its operand, the result is λz.z L … L, with a positive number of arguments. For the second program

    W C₃ B →* V³ B = V (V² B).

Again the inner result is a positive numeral Q. The final answer Q L normalizes to λz.z A … A. Neither expression has the second binder of a Church numeral. The proof applies to W³ C₃ and W C₃ B for arbitrary positive A and B. [The checker](../numerals.py) recognizes these forms by substitution at three and independent positivity checks. The first pattern requires the seed to be exactly C₃.

## A shape interpreter

The strict census rejects 274,323 total programs using a size witness. Every numeral costs 5k+6 bits. A further 29,021 fail a concrete binder or variable test, and the lemma above rejects two. An additional 818 have proved divergence. The positive proofs split into 49,319 direct inductions, 132 symbolic reductions and eight residue splits.

The concrete reader opens exactly two lambdas with distinct rigid variables f and x. A body is accepted precisely if it ends at x after zero or more unary f heads. Each head is found by call-by-name with an explicit argument stack. An exhausted budget gives no verdict.

The abstract reader forgets all positive indices. It keeps zero, an arbitrary positive numeral, identity, closures, positive composition powers and rigid heads. A positive numeral applied to a positive numeral gives another. Applied to zero it gives zero, because C₀ maps every argument to I and λz.I is C₀. Applied to identity it gives identity. Applied to an arbitrary function it represents a positive composition power.

To verify a lambda as a numeral, first require a lambda, then apply it to a fresh f and again require a lambda. Only then supply x. This prevents an accidental η expansion of I. Abstract rigid values distinguish f, x, a nonempty f-chain ending at x, and every other neutral form. Applying f to either kind of chain gives a nonempty chain. Every other application of a rigid head is malformed for this grammar. The probe can also recognize an intermediate closure as a numeral. Probes never nest, so rigid variables remain fresh.

For iteration on an abstract set X, suppose one step maps X into Y and maps Y into Y. Induction proves membership in Y after any positive number of steps. Identical abstract descriptions need not have identical concrete values. For example self-application preserves the positive numeral class while changing the index from m to m^m. Literal lower bounds also allow peeling a few steps before using the invariant. This handles an orbit starting at K C₀ under x ↦ x Cₙ, with K x y = x. It goes through C₀, I and Cₙ, then stays positive. The count n^n is at least four for n ≥ 2.

When direct induction fails, [symbolic reduction](25-size-algebra.md) can expose a shorter proof. It respects the chosen lower bound on n. For a cycle of period one or two an exponent n^n can be routed by the parity of n. The strict checker separately covers the finite prefix. For the eventual question a single bad residue is a negative certificate, while a positive proof must cover every residue.

## Finding the wrong head without expanding a tower

A bounded unfolding may replace an unexamined inner iterate by an opaque term. It peels only a guaranteed number of outer copies, using positive counts and lower bounds on monotone expressions. Evaluation stops inconclusively whenever the opaque head is demanded. Every mismatch exposed before that point survives any filling of the hole, even if the filling contains bound variables.

Another rule inspects Cₑ S where e is positive and S a b = a B₁ … Bₖ. Begin with the rigid f. Each step consumes one argument and supplies k. If k ≥ 2 the final f has too many operands. For k = 1 the argument reaching f is wrong if B₁ is always a lambda, or if it starts with b applied to at least one operand. In the latter case the head remains x with a nonempty stack. Conversely if the body is a chain of j positive applications of a ending in b, every step raises a composition to its j-th power. The result is C indexed by j^e. An unused second binder also rules out every numeral. An inner iteration whose step appends arguments to its seed leaves the second binder at the head with a nonempty stack.

There are two useful reductions with K. Repeatedly appending n copies of K to Cₙ gives K² K for n ≥ 2. The first two arguments give Kⁿ K and the rest strip n−2 binders. Iterating S a b = a (K b) on Cₙ instead yields λb.Cₙ (Kⁿ b), hence λb.Kⁿ b at positive n. Both have too many binders on the tail. Other negative rules count unused binders left after pending applications, or use the odd list and reverse formulas in [note 6](06-families.md).

Run `python3 numerals.py` and `python3 -m unittest test_numerals` on goblin. These arguments justify the rules implemented in Python. Budget failures remain open unless a different proof succeeds. The implementation has no independent formal verification.
