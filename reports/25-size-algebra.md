# Counting a normal form without expanding it

We work with the total programs of the [29-bit census](23-census.md) on Cₙ = λf x.fⁿ x. The score is the unshared BLC size after full β-normalization without η. A binder and application each cost two bits. A variable of zero-based de Bruijn index i costs i+2. This note justifies the formulas and comparisons used in [the atlas](24-strata.md).

## Symbolic normalization

[symbolic.py](../symbolic.py) extends de Bruijn terms with a positive numeral Cₑ, a partial iterator Cₑ F and an iteration Fᵉ X. They abbreviate ordinary terms at each input. Substitution shifts all open subterms under binders, including the operands of these nodes. Each successful transformation preserves β-convertibility. In particular,

    Cₐ Cᵦ =β C indexed by b^a
    Cₐ (Cᵦ F) =β C indexed by ab, applied to F
    Cₘ iterated e times on Cₓ =β C indexed by x^(m^e).

The first equality follows by iterating the operation of taking the b-th composition power. The second follows by composing a blocks of b steps under a seed binder. The third repeatedly raises the index to power m. Positive iteration of identity or a constant function returns that function. A stack of n unused binders loses one on application. The remaining n−1 is positive on the range under consideration. Removing an expansion λx.F x requires an operator already known to be a lambda, so β alone suffices.

When successive symbolic iterates coincide syntactically, determinism gives a finite prefix and a cycle for each fixed n. A literal count selects its exact position. For count n the checker accepts only transients ending by eight and periods dividing twelve. A fixed point reached by step one also works for any positive count. Further simplifications may depend on the residue. They are repeated with that residue fixed throughout. When proof search or representation limits intervene the expression is left unplaced. No interpolation is used.

## The missing bit cost

For an open term store its size plus, for each free variable, its occurrence count and the sum of the local binder depths of those occurrences. Application combines summaries additively with two extra bits. Binding removes the newly bound variable from the free table and increases each remaining depth sum by its count. The size inside the binder already includes the correct de Bruijn indices.

Consider a normal context E with k positive occurrences of its hole at depths summing to h. The template is used only when inserting the seed and successive results creates no redex. It suffices for the hole never to occur as an operator, with no hidden occurrence inside a compressed operation. Alternatively a variable-headed seed and a plain template preserving such heads allow operators too. A repeated neutral operator is itself a context applied to a hole.

Delete the holes and decrement the outside indices to account for removing the step's parameter. Let b be the remaining bit cost, a the total number of outside variable occurrences. If the seed has size s and c free occurrences then one step sends

    c ↦ k c + a
    s ↦ k s + h c + b.

Each free occurrence gains one bit for each binder crossed. This h c term is why counting copies alone fails. For an individual variable its depth sum satisfies the same second recurrence with s replaced by the depth sum, c by that variable's count and b by its outside depth sum.

For e steps write p=k^e, G=sum of k^i for 0 ≤ i < e, and use primes for formal derivatives in k. The solution is

    cₑ = p c + G a
    sₑ = p s + G b + h (p' c + G' a).

Induction follows by differentiating p_next=k p and G_next=k G+1. At k=1 use G=e and G'=e(e−1)/2. Otherwise G=(p−1)/(k−1) and G'=(p'−G)/(k−1). This permits nested summaries.

## Additional recurrences

[strata.py](../strata.py) matches some remaining normalized shapes. The following derivations record the special cases. Write M=Cₙ, q fresh, P=n^n, B=(n+1)^n, A=(2n)^n and G=(P−1)/(n−1). In the tables the seed is q, the function is iterated n times and the final binder λq is included. K x y=x.

| Step on x | Final score |
|---|---|
| K (M x) | n²+7n+6 |
| K² (x x) | 4n+12 |
| K² (x I) | 3n+13 |
| λy z.x z or λy.x (K y) | 3n+11 |
| λy z.x y or λy.y (x y) or λy.x y y | 4n+11 |
| K (x (K x)) | 15 |
| λy.y (x x) | 5·2^n+6 |
| λy.x (y x) or λy.x y x or λy.x x y | (n+15)·2^(n−1) |

The first result under q is Kⁿ (M q), since M fixes a constant. Rows two and three yield K^(n+1) around q q or q I. In row four the results are Kⁿ (λz.q z) and λy.q (Kⁿ y). Row five gives λy.Kⁿ (q y), λy.yⁿ (q y) and λy.q y … y with n+1 arguments. Row six stabilizes after the first step by erasure. Each displayed form follows by substituting one more step. In row seven put Dᵢ=Xᵢ Xᵢ with Xᵢ the i-th iterate. Then D₀=q q and Dᵢ₊₁ reduces to Dᵢ Dᵢ. The result is λy.y Dₙ₋₁ with the q references shifted. In the last row the first score is 16. Under the remaining argument binder y, the head is q, y occurs once outside any further binders, and q occurs 2^i times at step i. The next body inserts one copy of Xᵢ and one application, retaining a single y. For the first form replace y by y Xᵢ, for the second append Xᵢ, and for the third replace y by Xᵢ then append y. The copy's q references each shift one position. Including λq this gives sᵢ₊₁=2sᵢ+2^i.

For the following table U is a closed term of size u, either I or M. Repeated application is right nested in xᵐ Y. Let F(s,c) describe the update inside λq on the current size and q occurrence count, starting from (2,1).

| Step | Recurrence or score |
|---|---|
| x (M x) | ((n+1)s+n c+2n+6, (n+1)c) |
| xⁿ x | ((n+1)s+2n, (n+1)c) |
| xⁿ (K x) | ((n+1)s+c+2n+2, (n+1)c) |
| xⁿ U | (n s+2n+u, n c) |
| M (λy.y x) | (n s+n c+2n+4, n c) |
| M (λy.x y) | 5P+6 |

In rows one through four x stays neutral. In row five a step builds λz.z x … x with n arguments. The last row multiplies the composition exponent by n each time. The recurrences above use the same geometric sums as the general counter, adding two bits for λq at the end. In particular the second score is 4B and the fourth is 4P+(u+2)G.

Three more steps have form M R with R neutral. At step i write Xᵢ=λz.Rᵢⁿ z. Let Zᵢ be the size of Rᵢ plus two and cᵢ its q count. Then the total score at i is n(Zᵢ+cᵢ)+6. The n copies each shift by one binder.

* For M (x U), R₁=q U so (Z₁,c₁)=(u+6,1). Rᵢ₊₁=Rᵢⁿ U gives Zᵢ₊₁=n Zᵢ+u+2 and cᵢ₊₁=n cᵢ.
* For M (x x), R₁=q q gives (8,2). Rᵢ₊₁=Rᵢⁿ Xᵢ gives Zᵢ₊₁=2n Zᵢ+n cᵢ+6 and cᵢ₊₁=2n cᵢ.
* For M (x (K x)), R₁=q (K q) gives (11,2). Rᵢ₊₁=Rᵢⁿ (K Xᵢ) gives Zᵢ₊₁=2n Zᵢ+2n cᵢ+8 and cᵢ₊₁=2n cᵢ.

Other rule sources are [the early invariants](04-invariants.md), [lists](06-families.md), [threading](09-orbits.md), [neutral squares](12-closure.md), [unused binders](21-layers.md) and [fast iterations](26-ackermann.md). For the neutral square, the second iterate contains 2P+1 references to q with depth sum P. Each later step doubles both before adding one new unshifted q. Thus the count is (2P+2)·2^(n−2)−1 and the depth sum is P·2^(n−2).

## Comparing symbolic answers

[scale.py](../scale.py) collects rational linear combinations of monomials. A monomial is a product of powers of n and fixed primes with exponents recursively in the same ring. Constant exponents on primes are folded into coefficients. All comparisons here are exact.

To compare monomials, expand the logarithm of their ratio. At the greatest differing exponent monomial, the coefficient of log n outranks fixed constants. If it vanishes compare the product of prime powers with 1 exactly. Recursion is on expression depth. At the bottom, distinct powers of n separate by at least a power of n. Inductively this separation dominates a factor log n, so lower logarithmic terms cannot cancel the leading term. After removing constant prime powers a nonzero leading logarithm tends to positive or negative infinity. Subtracting two sums therefore reduces to the sign of the coefficient at the largest surviving monomial.

There is a small rational extension. Clear denominators, positive on n ≥ 8. Some expressions contain B linearly. Replace B by P times (1+1/n)^n. Group coefficients of the same ordinary monomial to get a+b(1+1/n)^n. The leading coefficient tends to a+b e. The rational bounds 2.718 < e < 2.719 suffice for every comparison in the atlas. They follow from the factorial series through 6 with a geometric bound on the remainder. An inconclusive bound stops comparison.

The fast symbols occur as external factors. Their strict separation is proved in [note 26](26-ackermann.md). They are never ordered by floating point evaluation. Run `python3 -m unittest test_strata` and `python3 verify_growth.py` on goblin. These methods are sufficient, not a universal decision procedure for growth.
