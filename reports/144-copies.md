# Case 117 doubles the argument list

[Case 117](../results/cases41.csv) is `00010101011000011101000000101101101101010`. Let M = Cₙ, A a b = b a a. Start at A, apply X ↦ M X exactly n times, and give the result two arguments M M. **Every input gives a Church numeral in full β-normal form.** No η reduction is used.

## Two forms of repetition

At n ≥ 2 the first update gives the n-fold composition of A. Each further update multiplies that count by n. Thus the program is

    (A^(n^n) M) M.

This is why it was invisible to the direct test for a tower of appenders. The program builds the iterator itself before supplying the bottom of the tower.

More generally, use A a b = b [a]ᵣ where brackets indicate r consecutive arguments, for any positive even r. Let N denote a numeral of index at least two. Put X₀ equal to any such numeral and Xᵢ₊₁ = A Xᵢ. The invariant is that Xᵢ N and Xᵢ Xᵢ are numerical for every N. The seed case follows from numeral exponentiation.

For the step, write X for the current state and Y = A X. If N has index q then N X X = X^q X. The first application uses X X, and the rest use X on numerals. Thus Y N is numerical by grouping the r arguments in pairs. On the diagonal,

    Y Y = Y [X]ᵣ = X [X]_(2r−1).

After X X there are 2r−2 copies, again an even number. This proves the invariant, following [the argument of note 135](135-runs.md).

The new [recognizer](../returns41.py) accepts any positive product of homogeneous clocks for the number of powering updates. Each clock is an application tree of M leaves, hence a numeral of index at least n. It checks the binder positions of all r copies and accepts any two or more numerical tree arguments. The proof uses no upper bound on the resulting height.

Run `python3 -m unittest test_round16.Mathematics.test_examples` and `python3 round16.py`. Universal replay checks n = 0,1 separately. The invariant supplies numericality and gives no formula for the output index.
