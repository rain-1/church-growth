# Infinitely many lambdas and the 28-bit census

With Cₙ = λf z.fⁿ z, we count unshared BLC bits after full β-normalization, without η. A program that can always return another lambda may still have no finite normal form.

## An infinite sequence of unused binders

Let H x = K (x x), K x y = x, δ x = x x and Ω = δ δ. The term L = H H reduces to K L. It reaches a lambda immediately. If L had a finite normal form N, confluence would identify N with an unused binder around N, an impossibility by size. Moreover H (K X) reduces to K X. Therefore Hᵐ Z reduces to H Z for m positive.

This proves the following exact failures, with the finite prefixes checked directly.

| Expression at input n | First failure | Reason |
|---|---:|---|
| δ (Cₙ H) | 1 | Cₙ H reduces to H for positive n by reducing under the seed binder |
| Cₙ δ H | 1 | δ H gives L and δ L reduces back to L |
| Cₙ H δ | 1 | H δ gives K Ω |
| Cₙ (λx.x H) Cₙ | 2 | First H, then L, and L H reduces to L |

For the constant-loop rows the step is K (K Ω), δ H or H δ. Each is a constant function up to reduction, has no full normal form, and remains the result under positive Church iteration up to β. At zero the iteration returns I.

## Other ways to force an infinite subterm

* **Infinite knot.** With B x y = y (x x), δ B reduces to B B and then λy.y (B B). The finite-size contradiction above applies. B δ instead exposes λy.y Ω, the rigid-loop case.
* **Hidden collision.** H (Cₙ δ) returns a lambda containing (Cₙ δ) (Cₙ δ). For positive n the [collision theorem](07-collisions.md) applies.
* **Forced omega.** Cₙ (Ω Cₙ) and Cₙ Ω Cₙ expose Ω at positive inputs, under the seed binder in the first case. Both normalize at zero.
* **Zero identity.** C₀ C₀ reduces to I. For positive n, Cₙ Cₙ is a positive numeral. Feeding either result Ω forces divergence. Using it in place of the count in δ (count δ) or count δ δ likewise gives Ω at zero and a nonerasing collision thereafter.
* **Trailing input.** For positive inputs the old collision grammar consists entirely of nonerasing terms. Appending a positive numeral preserves that fact and retains the infinite reduction in the operator. This would not justify appending an arbitrary erasing operand.

## A collision after two iterations

Let B = λx.E be a pure duplicator with at least two x leaves. Starting from a positive numeral Cₐ, applying x ↦ x B twice produces Bᵃ B, a product of duplicators. The count may itself be an expression built from positive numerals by application. It suffices to certify that it is at least two when n ≥ 2. Iterating the step by another positive numeral merely increases the number of copies of B supplied. Additional copies, a positive trailing input, an unused outer binder, or positive Church iteration of the failing product all preserve failure. For the last case, first expand the iteration under a fresh seed binder to expose a copy of the product. All these infinite reductions are inside nonerasing bodies, so the λI theorem applies.

Two further steps use B = δ. For x ↦ x (x δ), the first result A = Cₐ (Cₐ δ) gives A (A δ) next. The subterm A δ expands to a positive iteration of Cₐ δ on δ, containing a collision. For x ↦ x x δ the first result A is a positive numeral applied to δ. The next contains A A, again a collision. In both cases later steps retain the earlier divergent subterm in a nonerasing body.

Finally, iterating x ↦ x δ on C₀ visits I, δ and Ω in that order. This zero-seed certificate explains one of the new ties at three.

## Census and limits

Run on goblin from the repository root.

    python3 atlas.py
    python3 study.py
    python3 first_failure.py
    python3 replay27.py results/initial28.csv
    python3 frontier.py 28
    python3 -m unittest

The [original frontier](../results/initial28.csv) had 99 incomplete domains. The [rule ledger](../results/proofs28.csv) records 58 total, 16 empty and 25 mixed. The [word theorem](15-words.md) and [stack proofs](16-weight.md) cover the other rules. Finite prefixes are checked separately.

| Verdict | Exactly 28 bits | Through 28 bits |
|---|---:|---:|
| Total | 88,981 | 196,789 |
| Nowhere defined | 238 | 398 |
| Mixed | 51 | 76 |
| All programs | 89,270 | 197,263 |

The [failure ledger](../results/failures.csv) gives 398 first failures at zero, 52 at one, 21 at two and three at three. The three maximizers are the [delayed input](11-delayed-input.md), [two unused binders around δ](10-forks.md) and the zero-seed case above. Every domain through 28 bits is an initial segment or all inputs. These results rely on exhaustive generation, mathematical arguments and Python certificate replay.
