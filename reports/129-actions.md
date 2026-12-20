# Case 81 and the disappearing third argument class

[Case 81](../results/cases41.csv) is `00010101011000000111001011011000110101010`. Write M = Cₙ, K a b = a and

    X₀ = M
    Xᵢ₊₁ b = Xᵢ (b Xᵢ (K b))
    answer = Xₙ M M.

**Theorem.** For every n the full β-normal form is literally a Church numeral, with no η reduction. There is a reason for using height n. At certain other heights the very same tower returns a constant function with an extra binder.

## A three-column calculation

Fix n ≥ 2. Let U range over numerals obtained from M by application, and use columns U, K U and K² U. Write u for the index of U. Applying one numeral to another raises the second index to the first, so either every index here is divisible by three or none is.

For X = Xᵢ and Y = Xᵢ₊₁ the update amounts to

    Y U       = X^(u+1) (K U)
    Y (K U)   = X (K² U)
    Y (K² U)  = X U.

The second equation uses the fact that a positive numeral on a constant function returns that constant function. The third uses two projections. Thus the three columns suffice forever.

Write just the number of constant wrappers in each output. X₀ has row (0,1,2). X₁ has row (1,2,0), a three-cycle. Now look at the first column of X₂. Starting in column 1, the rotation takes u+1 steps, ending in column u+2 modulo three.

* If 3 divides n, the rows repeat (0,1,2), (1,2,0), (2,0,1). Indeed every rotation raised to u+1 acts as itself. At height n the first column has depth zero, and the final M preserves numericality. At heights congruent to two, the first column would have depth two and that last M would leave a constant returning a positive numeral.
* Otherwise the first column of X₂ has depth zero or one. The other two columns have depths zero and one respectively. **The third output class disappears.** No later update can recreate it. The final M converts either surviving class into a numeral.

Inputs zero and one are checked directly. No step requires the actual value of a large output index.

## The general algorithm

[transform41.py](../transform41.py) discovers finite tables of applications. It tries a minimum k and modulus m, then checks every input residue separately. The test arguments are I, numerals carrying a residue and at least k iterations, and up to three or four layers of K around these. A state can itself be one of these values. Otherwise its row records what it returns on each argument class. An unknown cell makes no promise. In particular a state with an empty set of useful observations is never assumed to normalize.

The update is evaluated with the old row as the meaning of X. A lookup outside the recorded arguments returns an unknown. Concrete lambda closures can also retain unknowns in their environments. Discarding an unknown argument is valid. Every known new cell must be derived by those operations. This is induction on the **actual** tower height, even when two states have the same row but different behavior elsewhere.

Composition counts multiply, and numeral application uses exponentiation modulo m. For m = 2, 6 or 12 and exponents at least two, a base divisible by two has power zero modulo four, an odd base needs only exponent parity modulo four, and modulo three the same parity suffices for nonzero bases. All computed indices retain the input parity. A power can skip a cycle of abstract arguments only if the cycle starts by k and its length divides m. The outer tower uses the same test on rows. Its height is a product of one or more homogeneous numerical factors, so it is at least k and has a computable residue. An accepted answer must be a numerical class or K I. All smaller inputs are checked independently.

For 81 the automated proof uses k = 8, m = 12 and depth four. The larger domain of probes gives a transient of seven and period three in each branch. The hand proof uses fewer observations. This is a useful distinction when measuring proof difficulty. The checker also proves cases 155, 159 and 171. Run `python3 -m unittest test_round14.Mathematics.test_action` and `python3 round14.py`. Neither argument attempts to order the resulting growth rates.
