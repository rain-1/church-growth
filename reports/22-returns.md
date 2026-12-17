# When the argument returns to the head

Use full β-normalization without η on inputs Cₙ = λf z.fⁿ z. Write K x y = x, I x = x, δ x = x x and T x = x (K x). These proofs cover the residual divergence templates in [frontier29.py](../frontier29.py). Each nonempty finite domain is checked directly on its defined prefix.

## An exact diagonal cycle

The 29-bit program `01000110011010000001011011010` is W (W W) for W x y = y x y. Put Y = W W. The output at n is Yⁿ Cₙ. For n ≥ 2 write X₀=Cₙ and Xᵢ₊₁=W Xᵢ. The first Y application gives Xₙ. The second reaches

    Y Xₙ →* Xₙ W Xₙ
    Xₙ W Xₙ = W Xₙ₋₁ W Xₙ →* W Xₙ₋₁ W Xₙ.

The displayed head loop excludes a normal form. All later Y applications retain this subterm inside a nonerasing expression. By the [λI theorem](07-collisions.md) the infinite reduction still excludes normalization. At zero and one the scores are 6 and 21.

## A third arrangement defeats the reset proof

For `00011000000101100111000111010` the step is S x y = y (T x) y. Now

    T (S x) → S x (K (S x)) →* (K (S x)) (T x) (K (S x))
            →* S x (K (S x)).

Under the seed binder q, every iterate from the second onward has normalizing its body contingent on normalizing T (S X) for the earlier X. The variable head y forces that argument. Thus the exact domain is {0,1}. Compare the two terminating arrangements in [note 21](21-layers.md).

The test-return row contracts to T (Cₙ T). This is the state U (K U) with U = Cₙ T proved to loop in [note 14](14-cycle.md) for n ≥ 2.

## Four nowhere-defined self-applications

Let M = Cₙ. Each numeral-return row computes A A with A x one of the following expressions.

1. x (x M x)
2. x (M x x)
3. x M (x x)
4. x M x x

First assume n positive. These expressions are nonerasing, so any infinite reduction suffices. In case 2 the [persistence calculus](20-persistence.md) gives D, since a P substituted for x makes M x x have D and then x (M x x) has D. In case 3 the reduct A M (A A) contains the starting application. In case 4, A M reduces to a positive numeral Cₚ. Hence A A reduces through A M A A to p nested applications of A to A, again containing the starting application.

Case 1 has a less obvious invariant. A takes every positive numeral to a positive numeral. Thus A A reduces to A (Cₚ A) for some positive p. Let Pₚ = λz.Aᵖ z. With the letter A left uncontracted inside the power, we have

    A Pₚ → Pₚ (Pₚ M Pₚ)
         →* Aᵖ (C_q Pₚ)
         →* Aᵖ Pₚq

where C_q is the positive result of Aᵖ M and the last subscript denotes multiplication. In particular the innermost application has the original form with a new positive exponent. The initial Cₚ A reduces to Pₚ. Each round supplies actual β steps.

At zero we instead follow the head. In cases 1, 3 and 4, A C₀ reduces at the head to I. In cases 3 and 4 this gives an immediate loop back to A A. In case 1 maintain A Y with Y reducing at the head to A. The next operand Y C₀ Y reduces at the head through A C₀ Y to Y and then A. Case 2 has the same invariant since C₀ Y Y reduces to Y.

## Three related expressions with δ substituted

For numeral-duplicate substitute δ for x in cases 1, 3 and 4 above. We have δ M =β M M. At zero this is I and all three expressions reduce to Ω = δ δ. At a positive input M M is a positive numeral L. The three expressions reduce respectively to δ (L δ), L Ω and L δ δ. All contain or generate a [nonerasing collision](07-collisions.md).

## Transport and scope

Removing an unused output binder leaves existence of a full normal form unchanged. The under- rules decrement indices and retry the domain checker on that smaller program. Root rules use a closed β contraction. These transformations justify replay of prior certificates even when the original expression already has a weak head form.

Run `python3 replay27.py results/exploratory/scan29.csv` on goblin. The [ledger](../results/proofs29.csv) distinguishes shape-specific proofs from the recursive substitution rules. The arguments using λI establish full divergence and need not establish divergence of weak head evaluation.
