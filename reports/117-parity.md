# Case 47 remembers two earlier levels

Take [case 47](../results/cases41.csv), `00010101011000000101100111000110110101010`. Write M = Cₙ, K a b = a and

    T₀ = M
    Tᵢ₊₁ b = b (Tᵢ (K b)) Tᵢ
    answer = Tₙ M M.

**Theorem.** For n ≥ 2, any positive height i and any two numerals U and V of indices at least two, Tᵢ U V has a full β-normal form equal to a numeral of index at least two. Inputs zero and one pass separately for the original program. There is no η reduction.

## The disappearing argument

For j ≥ 1 we have Tⱼ (K b) = b Tⱼ₋₁. The constant discards the entire call containing another constant. We therefore have two ordinary equations

    T₁ b = b (K b) M
    Tᵢ b = b (b Tᵢ₋₂) Tᵢ₋₁     for i ≥ 2.

Even the first equation simplifies because M (K b) = K b for positive n.

## Why the application table terminates

Use blocks consisting of numerals of index at least two at height zero, and positive composition powers of Tⱼ at height j. A numeral on a block preserves the right height. A positive-height operator produces a block **strictly below the maximum height**.

Induct on that maximum h. First treat Tₕ on a lower argument. For h ≥ 2 the ordinary equation uses only smaller heights. For h = 1, T₁ U = U for a numeral U, by the constant rule. Repetition stays lower.

For an argument b of height h and i ≥ 2, b Tᵢ₋₂ is lower, b on this new argument is lower again, and the final argument Tᵢ₋₁ is also lower. For T₁, write b = Tₕ^p. In b (K b), the innermost application gives b Tₕ₋₁ by the disappearing argument identity. That is lower too. The p−1 further applications of Tₕ stay lower, then apply to M. In every case further copies of the original operator are covered by the lower-height induction or the first part at h.

## Five symbols suffice

Use n for a numeral in the table only, o and e for one copy at positive odd and positive even height respectively, O and E for at least two copies at those heights. Juxtaposed alternatives in a cell denote a set.

| Operator / operand | n | o | e | O | E |
|---|---|---|---|---|---|
| n | n | O | E | O | E |
| o | n | n or E | n | n or E | n |
| e | O | O | n | O | n |
| O | n | n | n | n | n |
| E | O | O | O | O | O |

The table can be verified by following the finite derivations above. For powers, two copies of each single row give the claimed capital row and another copy preserves it. For T₁ on a positive block b of height h, the class of b Tₕ₋₁ stays within the same set after another Tₕ. Applying that set to a numeral always gives n. For the other levels substitute all five possible operands into the second equation. There are just three triples of consecutive height tags, (e,o,n), (o,e,o) and (e,o,e). For example at odd height at least three, an odd single b gives b Tᵢ₋₂ in n or E, then b on that set gives n, then n on e gives E.

The first input column leaves n or O. Either on another numeral gives n. [parity41.py](../parity41.py) verifies the table inclusions and checks the surrounding numerical applications. The two parts of the proof matter equally. Closure of the rows alone would not justify termination.

Run `python3 -m unittest test_round12.Mathematics.test_tables` and `python3 round12.py`. The ledger parameter identifies a tower in syntactic traversal order. The proof does not give the resulting index.
