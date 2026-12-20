# Moving an iteration across an argument

Cases 77, 79 and 80 from [the original list](../results/cases41.csv) have X₀ = M = Cₙ, Xᵢ₊₁ b = Xᵢ (F b) and answer Xₙ M M. Their updates use three different F.

| Case | F b c |
|---|---|
| 77 | c b b |
| 79 | c (b b) |
| 80 | b (c b) |

**Theorem.** All three have Church numerals as full β-normal forms on every Church input. No η is used.

The same function F is used at every step and has no access to the prior X. Therefore Xᵢ b = M (Fⁱ b), by induction on i. Put Yᵢ = Fⁱ M. It suffices to show that Yᵢ sends every numeral U of index at least two to another such numeral, for n ≥ 2. Indeed the final answer is Yₙ iterated n times on M.

## Why the diagonal matters

For case 77 prove at the same time that Yᵢ Yᵢ is numerical of index at least two. Both facts hold for the seed by numeral exponentiation. Write Y for the current term and H = F Y. Then H U = U Y Y = Y iterated q times on Y for U = C_q. The first step is the diagonal and subsequent steps preserve numericality. Also

    H H = H Y Y = Y Y Y Y.

The prefix Y Y is a numeral. Applying it to Y and then Y uses exactly the calculation for H U. This proves both properties for H.

For 79 keep the same two properties. Then H U = U (Y Y) is numerical, and H H = H (Y Y) is numerical by the new property of H on numerals.

For 80, H U = Y (U Y) and H H = Y (H Y) = Y (Y (Y Y)). To justify the first expression, also require Y (Y^q) numerical for every q ≥ 2, where the power denotes composition. For the seed this follows since all such powers are numerals. For H we have H (H^q) = Y (H^q Y). The first application H Y = Y (Y Y) is numerical, and further applications of H preserve numericality by the first expression. This closes the induction.

## Implementation

[pull41.py](../pull41.py) recognizes precomposition inside arbitrary application contexts, checks that the argument expression does not depend on X, removes the unused variable with de Bruijn adjustment and reconstructs the iteration on the argument. Products of positive iteration counts are allowed. The transformation is by β conversion and induction on the count. The rewritten program is passed to the existing [finite level table](81-squares.md) or [observation induction](99-observations.md). A positive verdict also requires direct checks of the **original** inputs zero and one.

The hand inductions explain the three cases. The ledger records the actual automated proofs, with the rewrite number followed by the parameters of the downstream checker. Run `python3 -m unittest test_round12.Mathematics.test_tables` and `python3 round12.py`. If the argument expression depends on X, as it does in case 83, this transformation is unavailable.
