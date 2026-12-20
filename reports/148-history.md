# Case 268 passes its entire history as arguments

[Case 268](../results/cases41.csv) is `00010110000101011000000101110101101011010`. Write M = Cₙ.

    T a b = a b a
    X₀ = M
    Xᵢ₊₁ = Xᵢ T Xᵢ M
    answer = Xₙ.

**Theorem.** The answer always has a full β-normal form equal to a Church numeral. This also holds if the number of updates is any nonempty product of indices of application trees of M, at n ≥ 2. In particular at even inputs the state can leave the numerals and return two updates later.

## A block starting at a numeral

Fix a numerical state V = Cₚ. All numerals in this proof have index at least n ≥ 2 and parity n. This is preserved under application. Set H₀ = V and Hᵢ₊₁ = T Hᵢ. Then

    Hᵢ y = V y H₀ H₁ ... Hᵢ₋₁       (i ≥ 1).

Thus the first update from V gives Hₚ M. Applying a function at height i passes *every* earlier level to its result. It looks as if we need an unbounded table.

In the table below 0 denotes a numeral, and a positive result k denotes Hₖ^r with r at least n and of parity n. Call these long powers. Inputs can be numerals, individual Hⱼ or long powers of Hⱼ. Column A is a numeral or an odd positive j. Column B is an even positive j. A row is **one** application of Hᵢ.

| i | A | B |
|---|---:|---:|
| 2 | 1 | 0 |
| 3 | 0 | 2 |
| 4 | 3 | 1 |
| 5 | 2 | 0 |
| 6 | 1 | 5 |

For even n the four rows starting at three repeat indefinitely, replacing 3 in row 4 and 5 in row 6 by i−1. For odd n every row i ≥ 7 is constant, giving 0 at odd i and i−1 at even i.

## Checking the table without presupposing termination

Build the square through height h by first computing the new row on lower levels. Then compute the column of arguments Hₕ and its long powers, starting at row one. For each column use

    H₁ N = V N V = 0
    H₁ (Hⱼ^s) = Hⱼ^(ps) V       (s = 1 or long)
    Hᵢ₊₁ y = (Hᵢ y) Hᵢ.

Here 0 on the right means the numerical class. For the new column the iteration on V uses only the new row on lower levels, since every output of a positive row is strictly below its own index, **except row one**. For row one on lower arguments use the already constructed square. For h = 1 use H₁ N numerical to obtain the diagonal directly. In the last identity a numerical left result gives a long power of Hᵢ, and a long power acting on Hᵢ uses only levels through i. This proves that the following table calculation is finite.

The first row on an A input yields a numeral, with one exception. On an odd power or a single copy of H₅ for odd n it gives a long power of H₂. Indeed iteration of row 5 from a numeral alternates 2 and 0, while every other odd row either preserves numerals or has that same alternation with an even number of iterations. On a B input the first row gives a long power of H₁ or Hⱼ₋₁ where j is divisible by four, or of Hⱼ₋₁ for the constant even rows at odd n. Each of these operators sends H₁ and numerals to numerals. These first-row statements follow directly from the lower-argument rows just constructed. For the small square through height two use H₁ H₁ numerical and H₂ N = H₁^r, H₂ H₁ = H₁^r.

Now append H₁. In column A either a numeral or a long power of H₂ sends H₁ to a long power of H₁. In column B the result is numerical. This gives row two. Continue by appending one argument at a time.

* H₁^r H₂ is numerical after two applications and stays so. A numeral on H₂ gives 2. This gives row three.
* A numeral on H₃ gives 3 and H₂^r H₃ gives 1.
* H₃^r H₄ gives 2 and H₁^r H₄ gives 0.
* H₂^r H₅ gives 1 and a numeral on H₅ gives 5.
* H₁^r H₆ gives 0. For H₅^r H₆ the first application gives 0, the second gives 2 and they alternate. Thus even n returns us to row three's pattern. The same four calculations repeat with the higher indices. Odd n gives a constant row of zeros.

For odd n a constant zero row at odd i gives a constant i row next. Appending Hᵢ₊₁ then gives zero by that same constant zero row. This establishes the tail.

## Returning to the numerals

For odd n, Hₚ M is numerical except at p = 5. There it is H₂^s. For even n the result is H₁^s or Hⱼ^s with j congruent to three modulo four. In all cases s is long.

For a positive j, Hⱼ T = Hₚ H₁ … Hⱼ₋₁ is inside the table's classes. Write X = Hⱼ^s. We must now evaluate (X T) X M.

* At j = 1, H₁ T = Hₚ. After the next application we have either a numeral or a long odd-level power sending H₁ to a numeral, since p is even here. Further H₁ steps preserve these possibilities or give a numeral. In either case applying to X and then M yields a numeral.
* At j congruent to three modulo four and n even, at least one further Hⱼ acts after Hⱼ T. Thus X T is numerical or a long power of H₂. A numerical operator on X gives a long power of Hⱼ, which sends M to a numeral. A long power of H₂ on X gives a long power of H₁, also sufficient.
* At p = 5, X = H₂^s with s ≥ 3. After H₂ T, two further applications of H₂ give a long power of H₁, which is stable. That power sends X to a numeral. The final M preserves numericality. In fact the index is then greater than five because the final application has base n ≥ 3 and exponent at least n.

For odd n there is one detail about the clock. All indices starting at M arise by multiplication and exponentiation of earlier indices in the construction of powers, and every new **numeral** here arises by applying two numerals. In particular a numerical reset has index at least nⁿ, so p = 5 can occur only at the start with n = 5. That clock has at least five steps. At even n each pair of updates returns to a numeral, and every allowed clock is even.

Run `python3 -m unittest test_round16.Mathematics.test_history` for independently generated finite tables through height 30 and `python3 round16.py` for the syntax rule and small-input checks. The universal claim uses the induction above. No output-size estimate follows.
