# A genuine alternating domain from a delayed loop

[Case 278](../results/cases41.csv) has bit string `00010110000101011010110100001110011000110`. With M = Cₙ, K a b = a, put

    A b = M (b (K b))
    T x = x x M x
    answer = Tⁿ A.

**Theorem.** The result is a Church numeral in full β-normal form at zero and on every odd input. It diverges before exposing a lambda on every positive even input. These claims concern pure β reduction.

## The first step decides which path we take

For n ≥ 2 and a numerical argument U of index at least two,

    A U = K U                A (K U) = M U
    A A = M (M A) = A^(n²).

So A alternates between a numeral and a constant returning one. The index may change at each return. If n is odd, A^(n²) M is a constant returning a numeral. Supplying A gives a numeral. Every further T on a numeral is just an application tree of numerals, completing this branch.

If n is even, A^(n²) M is a numeral C_q with q ≥ 2. Hence T A = A^q.

## Why the second step diverges

For every Y = A^p with p ≥ 2, the expression A Y diverges after any one argument. To prove this use the [finite observation budget](122-guard.md). There is nothing to check at zero. At the next budget expand

    A Y = M (Y (K Y))
    Y (K Y) = A^(p−1) (M Y)
    M Y = A^(np).

The first of the p−1 remaining applications is A on another power of A of length at least two. The induction hypothesis applies at the smaller budget. A preserves divergence after one argument since u (K u) is then divergent, and applying a positive numeral to a divergent term gives a function diverging on any input. The outer M also preserves the one-argument property. The head contraction of A Y pays for the budget increase.

Thus Y Y = A^p Y diverges after one argument. T Y supplies M and then Y. It diverges at weak head, and T preserves such divergence because its argument goes to the head. This covers all positive even n since the clock allows at least two updates. Inputs zero and one pass by direct reduction.

## From a first witness to an entire domain

[diagonal41.py](../diagonal41.py) verifies this case independently. On even input of index at least four, the second iterate diverges by a guarded cyclic check. T preserves divergence by inspection. On the odd tail the finite evaluator verifies a numerical result for the residue class with cutoff four and modulus two. All four smaller inputs are checked individually.

The same procedure can use an update headed by its state, or an update with a leading lambda and a head prefix X G independent of the operand. In the latter case, once X G diverges, the next state diverges on every argument. Hence its own corresponding head prefix diverges too. The [diagonal rule](123-diagonals.md) is a third way to propagate a fixed divergence proof. The method checks the whole remaining prefix directly, including any gaps.

For the six newly rejected original expressions with direct weak head proofs, the resulting domains are

| Cases | Exactly the numerical inputs |
|---|---|
| 66, 213 | 0, 1, 2 |
| 68, 179 | 0, 1, 2, 3 |
| 254 | 0, 1 |
| 278 | 0 and every odd input |

For each row every other input diverges at weak head. Case 104 has a different kind of failure, explained in [the composition proof](125-words.md).

Run `python3 -m unittest test_round13.Mathematics.test_domains` or `python3 diagonal41.py`. In [the domain file](../results/domains13.csv), read the prefix from input zero, then use the even and odd columns according to absolute input parity. A plus means a Church numeral and a minus means direct weak head divergence. The height is zero for a direct residue check. Only complete profiles are included. A missing profile says nothing about the program's domain.
