# A reversal stack can survive its own feedback

Fix M = C₃, R a b = b a, K a b = a. [Five examples](../results/cases41.csv) below all fail to return a Church numeral at input three. More strongly they have full β-normal forms with one leading binder and a variable head in the body. The externally supplied numeral is fixed throughout each calculation.

| Case | Seed | Update on x | Steps at three | Final height at least |
|---|---|---|---:|---:|
| 250 | K | x M R | 27 | 9 |
| 265 | M | x R M x M | 3 | 25 |
| 266 | M | x x R M M | 3 | 26 |
| 282 | M | x (x R M) M | 3 | 26 |
| 350 | M | x R M M | 9 | 109 |

## Three rules for feeding a result back in

Use S for any odd numeral of index at least three. Build E₀ = S, Eᵢ₊₁ = R Eᵢ. Write X for Eᵢ at positive height, P for Eᵢ^p at positive height and odd p ≥ 3. Powers denote iteration. As in [note 101](101-odd-reversal.md), Eᵢ² N is numerical for any odd numeral N of index at least three. Indeed Eᵢ N = Eᵢ₋₁^q for q the index of N, and Eᵢ² N = Eᵢ₋₁^(q−1) (S S) by the diagonal Eⱼ Eⱼ = S S. The induction begins at E₁ N = N S.

Consequently applying either X or P to N lowers the height by one and leaves a long odd power if the new height is positive. At the bottom the index is at least 27. The new rules concern nonnumerical arguments.

1. Eᵢ R = R Eᵢ₋₁ = Eᵢ. A plain tower keeps its height.
2. Eᵢ^p R = Eᵢ^(p−2) (S S) for odd p ≥ 3. Indeed the first step gives Eᵢ, the second gives its diagonal. The remaining odd power on a numeral lowers the height by one.
3. P P = Eᵢ^(2p−2) (Eᵢ Eᵢ₋₁). The inner pair reduces by cancellation to E₁ S = S S. Even iteration finishes at a numeral. The checker uses the diagonal only when the two operand expressions are identical. A shared lower bound on heights would be insufficient.

In all three rules a numerical result has index at least 27. Positive height precludes a Church numeral because Eᵢ^p expands to λz.z [Eᵢ₋₁]ₚ. The copies are normalizable by induction on height. The body keeps z at the head and cannot acquire the second leading binder.

## A trace with a reset

Case 250 starts with K and reaches M on its first update. The second gives R²⁷ and the third gives E₂₇ since the trailing R preserves the plain tower. Each update then drops two levels, passing through long powers at heights 25, 23, …, 1. On update 17 the tower becomes a numeral followed by R. We have lost its exact index, but it is at least 27. Update 18 builds another plain tower at least that high. Nine more steps can only subtract eighteen, leaving at least nine.

[oddloop41.py](../oddloop41.py) evaluates the update syntax with a state for a numeral, a power of R, a plain or powered tower, or K with zero or one argument. Integer fields distinguish exact heights from lower bounds. A descent from a lower bound of one is refused. Repetitions must be exact and fit the work limit. A successful rejection requires a surviving positive tower.

Run `python3 -m unittest test_round16.Mathematics.test_feedback` for the five traces and refusal tests, or `python3 round16.py` for all sixteen matches. These witnesses need not be minimal.
