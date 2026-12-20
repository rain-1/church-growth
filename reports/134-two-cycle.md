# Case 181 needs only the diagonal

[Case 181](../results/cases41.csv) is `00010101100000010111100110110001110001010`. Write M = Cₙ, I b = b, K a b = a and Z = K I. Then

    X₀ = I
    Xᵢ₊₁ b = (b Xᵢ)ⁿ (K Xᵢ)
    answer = Xₙ M.

Superscripts denote functional iteration. **The answer has full β-normal form Z on every input.** No η principle is used.

## A potentially large table

One can try to understand Xᵢ (K Xⱼ) for all i and j. Formally, if the result is K Xₖ, record k as fᵢ(j). This suggests the recursion f₀(j) = j and fᵢ₊₁(j) = fⱼⁿ(i). Computing the whole table would require justification that these requests terminate. We can avoid that question entirely.

## The two-cycle

Fix n ≥ 1 and prove the invariant

    Xᵢⁿ (K Xᵢ) = Z.

At zero height this is Iⁿ (K I) = Z. Suppose it holds for X = Xᵢ. Write Y = Xᵢ₊₁. Two calculations are enough.

    Y (K X) = Xⁿ (K X) = Z
    Y Z     = Iⁿ (K X) = K X.

Thus Y swaps K X and Z, allowing the two points to coincide. Since Y (K Y) = Yⁿ (K X), the new diagonal is

    Yⁿ (K Y) = Y^(2n−1) (K X) = Z.

This proves the invariant. The original observation is different. For the last step use Y M = (M X)ⁿ (K X) = X^(n²) (K X). For X of positive height its first action on K X starts its own two-cycle with its predecessor W. More explicitly,

    X^(n²) (K X) = X^(n²+n−1) (K W).

The exponent n(n+1)−1 is odd for **every** integer n. The result is Z. For X = I this follows directly, and at input zero the program is I C₀.

## The executable family

[orbit41.square](../orbit41.py) verifies two equations on the open update G X, with a fresh v.

    G X (K v) = M v (K X)
    G X M     = M (M X) (K X).

They imply every step above, including the case v = I. Any positive height built from products of homogeneous clocks works, with seed I and final argument M. The number of updates need not equal n. Equality checks use finite β reductions to a common term. The checker declines when an equation is unavailable.

Run `python3 -m unittest test_round14.Mathematics.test_diagonal` and `python3 round14.py`. The ledger records universal numericality. The exact zero output follows from this stronger argument.
