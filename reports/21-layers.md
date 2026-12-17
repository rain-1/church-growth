# A counter made of unused binders

We study full β-normal forms without η, on Church inputs Cₙ = λf z.fⁿ z. Write K x y = x, δ x = x x and I x = x. Every rule below concerns positive inputs. We establish normalization by reducing to known normalizable terms. The census checks zero independently.

## Three iterators, one counter

Fix a positive numeral M = Cₘ. Define Eⱼ y = Kʲ (M y) for j ≥ 1, where Kʲ adds j unused binders. This normalizes under y because M y does. Applying M to a constant function repeats that function at least once, returning the same constant function up to β. Therefore

    Eⱼʳ y →* K^(rj) (M y)
    M Eⱼ =β Eₘⱼ
    Eᵢ Eⱼ =β Kⁱ Eₘⱼ.

The first line follows by induction on positive r, and the second follows by taking r=m under the remaining binder. Consequently any positive power of an E normalizes.

* **coat-square**, `00010110000110100000011110110`. The program iterates δ on E₁ with M the input. Squaring Eⱼ moves to Kʲ Eₘⱼ. Each subsequent squaring removes one K until Eₘⱼ is exposed. Repeating the cycle multiplies the counter by m.
* **constant-coat**, `00010110000110000001111011010`. Iterate x ↦ x (λy z.x y) on M. The first step is M E₁, hence Eₘ. From Eⱼ the new operand is Eⱼ₊₁ and the result is Kʲ E indexed by m(j+1). As before a positive wrapper depth decreases by one per step.
* **constant-layers and final-numeral** with step L x y z = x y. Iterating L on M produces E₁,E₂,… successively. A final positive numeral operand is safe, and a positive numeral acting on the result repeats it finitely.

## Reversing the application

Set S x y = K (y x). For fixed x, S x is idempotent since K (y x) ignores x. Hence M (S x) reduces to S x. In the constant-swap row, iterating x ↦ x (S x) on M first gives V=S M. Next V (S V) reduces to K (S V M) and then K² (M V), hence K² V. Two further steps strip the unused binders and restore V.

In a final-numeral row, iterate S itself on M and apply the result to a positive numeral. S X normalizes whenever X does, by inspecting its body under a fresh variable. Applying S X to Cₐ gives K (Cₐ X). Here X is either M or a previous S iterate, so use exponentiation or idempotence.

For append-K the step supplies J = λy.y K as argument. Starting at M gives λz.z K … K with m copies. Another step gives J K … K, reducing to a left-associated chain of K values, hence K or K K. The orbit under further applications to J is K, K J, J, K K, K. Thus all iterates normalize.

## Reset tests

Write T x = x (K x). Two test-reset steps have bodies y (y (T x)) and y ((T x) y) under λx y. For either step G we have T (G x) →* G x because the outer K discards its argument. Thus the invariant that x and T x both normalize is preserved, starting at a fresh variable. The wrapped-power rule repeats the same argument for y (T x) from [note 6](06-families.md).

For fixed-reset let S x y = y (x (K δ)). Now S x (K δ) reduces to δ. Starting at fresh q, both q and q (K δ) normalize. Every later S iterate therefore normalizes.

The constant-reset program applies T to A x = x (x x x). A (K A) reduces to A, which maps positive numerals to positive numerals. In the other constant-layers and final-numeral rows with T, application alternates M and K M. A trailing numeral and iteration by a numeral are safe on either state.

## Other rules reused at higher iteration counts

Cₐ (Cᵦ S) applies S exactly ab times to its seed. The checker strips any finite tower of positive iteration counts in the positions documented by [rank.py](../rank.py).

* **repeat-number** reuses the numeral-list and expanded self-application proofs in [note 6](06-families.md). The other final-numeral case is the reverse step of that note.
* **nested-map** uses the [word theorem](15-words.md). If x maps words to words, then y ↦ x (K y) y does too. Iterating this latter map any positive number of times gives another map. Start the outer iteration at a fresh variable. The checker accepts any inner body passing the same word judgment.
* **map-power** starts at a positive numeral and iterates a step preserving maps on words, then takes a positive composition power of the resulting map. Use a fresh variable to normalize under the final binder.
* **numeral-thread** takes W x y = y x y y. The expression W W Cₙ reduces to Cₙ W Cₙ Cₙ. If x takes numerals to numerals then W x does too, since Cₐ x Cₐ iterates x on a numeral and the remaining argument is another numeral. Starting at Cₙ proves the claim.

The [ledger](../results/proofs29.csv) gives all programs. Run `python3 replay27.py results/exploratory/scan29.csv` on goblin. These checks recognize families and some exact shapes. The counters explain termination without materializing the outputs.

## When the counter and the clock have the same input

In the three diagonal examples we can calculate exact unshared BLC sizes without executing the iterator. A change of binding depth affects the cost of every occurrence. In Eⱼ = λy.Kʲ (Cₙ y), normalize inside the j binders to λz.yⁿ z. Each y now has index j+1 and costs j+3 bits. Including applications and binders gives

    bits(Eⱼ) = 6 + 2j + n(j+5).

The following formulas use the same n as seed parameter and step count.

* **coat-square.** The first two steps visit K Eₙ then Eₙ. Step three gives Kⁿ E indexed by n². The remaining n−3 steps peel to exactly three wrappers. For n ≥ 3 the score is n³ + 2n² + 5n + 12. Inputs 0, 1, 2 score 8, 16, 24.
* **constant-coat.** Step two gives Kⁿ E indexed by n(n+1). The remaining n−2 steps leave two wrappers. For n ≥ 2 the score is n³ + 3n² + 7n + 10. Inputs 0 and 1 score 6 and 14.
* **constant-swap.** V = λy z.y Cₙ costs 15+5n. The orbit V, K² V, K V repeats. For n positive add twice the least nonnegative residue of 1−n modulo 3. At zero the score is 6.

The outer wrappers in these formulas surround closed terms, so they cost just two bits each. Compare this with the internal j binders above, which also lengthen n references. [layer_score](../study.py) implements the formulas. Run `python3 -m unittest test_rank.RankTests.test_layers` to compare them with direct evaluation through five. The formulas follow from the induction for every input.
