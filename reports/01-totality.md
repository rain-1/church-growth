# Totality through 20 bits

For every closed BLC term F of at most 20 bits, ask whether F Cₙ has a full beta-normal form for every natural n, where Cₙ = λf x.fⁿ x. **Of 1,972 programs, 1,970 are total. The two exceptions diverge everywhere.** In particular no mixed domain occurs through 20 bits.

## Computer-assisted proof

[Enumeration](../blc.py) at size b under k lambdas partitions the grammar by first constructor. There is one index if 2 ≤ b ≤ k+1. A lambda spends two bits and increases k by one. An application spends two bits and partitions the remainder between its children in every ordered way. This disjoint recursion starts with k = 0. See the [counts](../results/pilot/summary.csv).

For zero we check an actual normal form with a [closure machine](../normal_size.py). Expose a variable head under fresh binders, then recursively normalize every operand. A de Bruijn index i contributes i+2 bits. Each lambda or application adds two bits. Memoized subtree counts are added once per occurrence. Completed positive results thus witness finite normalization. A resource cut is inconclusive.

For positive inputs [the prover](../positive.py) substitutes the entire class N of positive numerals at once. The output judgment asserts existence of a normal form, without imposing a type on it. Here is the interpretation of the abstract evaluation.

* Work up to beta conversion. A lambda closure represents its body with members of the environment classes substituted capture-free. Application reads the body in the extended environment. Independent captured pieces can be evaluated early. Repeated occurrences may vary independently for an upper approximation. A constant closure ignores its argument.
* A rigid value has a variable head and normalizing operands. It stays rigid on another normalizing operand. To establish normalization of a closure, apply it to a fresh rigid variable and normalize under the binder. The class NORMAL contains all normalizable terms. We assume no application rule for an arbitrary member as operator.
* AFFINE denotes terms convertible to terms using each bound variable at most once. Each contraction of an affine representative decreases syntax size and preserves affinity. Application of affine representatives remains affine after renaming binders apart. A positive numeral applied to affine f produces λx.fⁿ x, again affine.
* SAFE denotes operators mapping every normalizable term to a normalizable term. Each normalizes by applying it to a fresh variable and abstracting back (equivalently, head-reduce the operator first, then normalize its body with a fresh variable). A constant closure with normalizing body is safe. Positive composition powers preserve safety.
* N N lies in N since Cₐ Cᵦ reduces to C_(b^a) for positive a,b. Applying N to A otherwise gives P(A), the class of λx.fᵏ x with f in A and k positive. Iterating a member of P(A) multiplies the lengths. Positive powers of identity and constant lambdas reduce to the original lambda.

The key rule for P(A) acting on X is to exhibit Y with A X contained in Y and A Y contained in Y. Induct on the positive length, using the first inclusion once and the second thereafter. The search tries the initial result class, or widens it to NORMAL, SAFE or a class of positive powers of lambdas. For the last widening a lambda belongs to its own first-power class by beta conversion. The checker verifies the induction premise separately. Only completed judgments can serve as lemmas. A recursive request for an unfinished judgment fails.

These rules adapt [Lambweh's positive iteration proof](https://github.com/rain-1/lambweh/blob/c14ede9/reports/iterate-classes.md). For example λn.n (λa b.a) builds arbitrarily deep constant functions but every result is affine. A finite list of exact depths is unnecessary.

The two exceptions are Ω and λx.Ω with Ω = (λx.x x)(λx.x x). Both force the same head redex forever on any input. The tests enumerate through 20 bits and check that precisely these two terms lack the positive verdict.

## Limits and checks

For individual negative witnesses in the larger census, the weak-head machine detects a repeated operator with its old operand list as a prefix of the new one. A positive-length segment with this property can replay with any additional trailing stack, because it never needed an operand beyond the original stack and the ones it pushed. Thus it runs forever, ruling out a full normal form. This misses divergence confined under lambdas.

Run python3 -m unittest test_atlas.Tests.test_enumeration and python3 atlas.py on goblin. The latter extends through 24 bits. Nine 21-bit cases remain open for this search. This is a limit of these procedures, not a theorem about the shortest mixed program.
