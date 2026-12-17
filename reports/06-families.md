# A list that becomes a power tower

Consider the 25-bit program `0001011000011000011011010`.

    R x = λz.z x
    G x = x (R x)
    F n = n G n

Inputs are Church numerals Cₙ = λf x.fⁿ x. We seek full β-normal forms without η and count unshared BLC bits. F is total. At input two its score is exactly **5·2^65536 + 6**.

## An invariant with two kinds of value

For positive a,b, Cₐ Cᵦ reduces to C indexed by b^a, by iterating the operation of taking a b-th power of a function. Keep positive numerals and also nonempty lists of them encoded as

    P[a₁,…,aₖ] = λz.z Cₐ₁ … Cₐₖ.

Applying either kind to a positive numeral produces a numeral by repeated exponentiation. Conversely Cₐ P appends the entire list a times under a fresh binder. Thus G on Cₐ builds a list of a copies of a. On P it gives

    P (R P) →* Cₐ₁ P Cₐ₂ … Cₐₖ.

This is a list if k=1 and a numeral otherwise. The union is inductive even for heterogeneous lists. It permits any positive numeral iteration count, nested iterations and trailing positive arguments. Zero is checked separately and F C₀ reduces to C₀.

## Exact scores

Write tower(m,h) for a right-associated tower of h copies of m. Starting from m ≥ 2, the second G takes the list of m copies and repeats it m times. The next argument Cₘ heads this list of m² copies, with m−2 more arguments still pending. That makes 1+m²+m−2 copies in the left-associated application. Each application exponentiates with base m. Hence two steps implement

    H(m) = tower(m, m²+m−1).

For n ≥ 2 put m = H iterated floor(n/2) times on n. Even n gives Cₘ with score 5m+6. Odd n gives a list with score 4+m(5m+8), accounting for the binder, variable and m applications. Inputs zero and one score 6 and 17. In particular H(2) = tower(2,5) = 2^65536. The generic evaluator leaves this cell unknown. [list_score](../study.py) returns a symbolic expression using H^k for iteration.

## Other rules in the same prover

[The checker](../families.py) treats literal positive numerals, positive input and their application trees as positive numbers. The following arguments also concern positive inputs only.

* **Tower.** Let K = λa b.a. Values K^j Cₘ with j ≥ 0 and m positive are closed under application. A wrapped operator discards one layer and ignores its argument. A numeral acting on a wrapped value repeats a constant function at least once, returning that wrapped value up to β. Two numerals use exponentiation. Both K and x ↦ x (K x) preserve the class and can be iterated.
* **Wrapped test.** For W x = λy.y (x (K x)), maintain that x and x (K x) normalize. A fresh variable satisfies both. W x normalizes by the second assumption and W x (K (W x)) reduces to W x. This proves normalization of Cᵣ W under its remaining binder.
* **Eta square.** On numerals x, λy.x y reduces by β to x up to renaming. Thus x ↦ x (λy.x y) preserves numerals.
* **Reverse.** (Cᵣ R Cₐ) Cᵦ reduces to Cᵦ (R^(r−1) Cₐ). For r=1 use exponentiation. Otherwise the operand normalizes to λz.z U with U normal. Iterating this on a fresh variable merely appends U repeatedly.
* **Erasure.** Contract redexes with unused binders and retry the earlier prover. A normalizing reduct suffices. Confluence also transports absence of a normal form back to the original term.

## Census check

On goblin run `python3 -m unittest test_families` and `python3 first_failure.py`. Ten 25-bit rows in [the atlas](../results/atlas.csv) use the families policy. Each also passes evaluation at zero. The recognizers are sufficient syntactic tests. Their judgment count treats a family match as one step, so it hides the cost of discovering the invariant.
