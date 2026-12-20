# The identity function except at four

The [neighbour calculation](146-neighbours.md) hides a much stronger result. For M = Cₙ, K a b = a, put X₀ = K M and return Xₙ M. These are the exact numerical indices of the full β-normal forms, with no η reduction.

| Case | Update Xᵢ₊₁ b | Output index |
|---|---|---|
| 169 | b (b Xᵢ) K | n |
| 174 | b Xᵢ (b K) | 256 if n = 4, otherwise n |

At zero the seed applied to M gives M. At one both updates on M give M directly. The countdown in [note 146](146-neighbours.md) proves the rest of the 169 claim. Here is why the second function has a single spike.

## One spare application erases the entire calculation

Use the notation of case 174, with Bᵢ = Xᵢ Xᵢ and Dᵢ = Xᵢ Xᵢ₋₁. For n ≥ 5 strengthen the theorem to Xᵢ C_q = M at every height i and q ≥ n. The seed and first row have this property. In row i+1, for i ≥ 1, compute Xᵢ^q (C_q K). After the first step we have K^(q−1) Xᵢ₋₁. Every step on at least two wrappers removes two.

* For q = 2r+1 we reach the numeral Dᵢ at step r+2. With r ≥ 2 this leaves at least one step.
* For q = 2r we reach the numeral Xᵢ Bᵢ₋₁ at step r+2. With r ≥ 3 this also leaves at least one step.

Both numericality statements, including the lower bound on the index, are [proved by simultaneous induction](146-neighbours.md). The spare application returns M by the strengthened induction hypothesis. Every remaining application leaves M there.

## What happens without the spare step?

At two, X₂ M = X₁² (M K) first gives K X₀ and then X₀ X₀ = M. At three, X₃ M = X₂³ (M K) passes through K² X₁ and X₁ to D₂ = M.

At four there is just enough time to **make** a numeral.

    X₄ M = X₃⁴ (M K)
         → K³ X₂       after one application
         → K X₂        after two
         → B₂          after three
         → X₃ B₂       after four.

Since B₂ = M X₁ = X₁⁴, we have

    X₃ B₂ = (X₁⁴ X₂) (X₁⁴ K).

Both factors equal M. On K the first two applications give X₀ and D₁ = M M. On X₂ the first two give L₁ and the numeral X₁ L₁ by note 146. In each calculation the two remaining applications reset to M. Consequently the answer is M M = C_(4⁴) = C₂₅₆.

## Two different running maxima

For literal Church outputs the unshared BLC size of Cₖ is 6+5k bits. At input four the second program jumps from 21 to 1,286 bits. Its running maximum stays at 1,286 through input 256, even though its actual output at five is just 31 bits. Both running maxima coincide from input 256 onward. This is a pair whose finite difference disappears under eventual comparison.

Run `python3 -m unittest test_round16.Mathematics.test_spike`. The [shared evaluator](../dag38.py) now has an optional `read_index=True` mode returning the observed numeral index when it is below the cap. The test reads the exact first five outputs and checks that a cap of 256 gives an unknown at the spike. The theorem beyond those inputs uses the spare application argument. No minimal program-size claim is intended.
