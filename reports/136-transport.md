# Moving a repeated argument through a tower

The remaining rules of [orbit41.py](../orbit41.py) prove strict numericality in full β-normal form without η. Write M = Cₙ, I b = b, K a b = a, Z = K I. Take n ≥ 2. Zero and one are checked separately by the caller. Case numbers refer to the [stable index](../results/cases41.csv).

## Case 103 and a commuting equation

Let T a b = b (a b), X₀ = M and Xᵢ₊₁ = Xᵢ T. The result is Xₙ I M. Feeding T to the right of a long application is usually difficult. Here two open equations settle it.

    T a T = T (a T)
    T a I = a I.

X₁ = Tⁿ and X₂ = Tⁿ T. The first equation implies (Tʲ T) T = Tʲ⁺¹ T by induction on j. Thus Xₕ = T^(n+h−2) T at every h ≥ 2. The second equation deletes all those copies when I arrives. The answer is T I M = M M, exactly C_(n^n).

The checker tests both identities with a fresh a. It allows T to depend on M, a height given by any product of homogeneous numerical clocks, and a final argument U for which T I U reduces to an application tree of M's. This proves numericality without requiring a growth formula for other T.

## Case 180 enters a closed class after one step

Start from K M with Y b = X (b X) b. The first update reduces to λb.M b, hence to M by β reduction under the binder. From then on the [right argument theorem](116-right.md) applies. Mark b with one and X and M with zero. Each application inherits its right mark, and no application joins two ones. The outer mark is one. Therefore every subsequent state fixes Z, the final argument. This proves output zero. The test allows any update with the same first reduction and marking property, and also a numerical final argument.

## Case 321 reuses a bound across a second loop

X₀ = M and Y b = X (K b) X b. The result is Xₙ iterated n times on M. The [stack bound](110-depth.md) proves by induction that each X maps Kʲ N to a stack with at most j wrappers over a positive numeral N. Indeed X (K b) has at most j+1. If at least two remain, two more arguments remove two. With one remaining the next argument exposes a numeral which acts on b. With none, the numeral iterates X on b and the inductive bound applies as often as needed. In particular every X preserves depth zero through arbitrarily many repetitions. The checker reuses the weight calculation of note 110 for any admissible update.

## Case 182 has one spare argument

Here X₀ = K M, Y b = bⁿ X and the answer is Xₙ (λa.a M). This appends n copies of M to Xₙ₋₁. Use depth zero for numerals of index at least two and K M. At depth i ≥ 1 admit Xᵢ and its positive composition powers.

Application stays at depth at most the maximum h. A positive-depth operator strictly lowers a positive maximum. To see this, induct on h. Xₕ on a lower argument uses only lower values, and so do its powers. Now Xᵢ on an argument of depth h iterates that argument on Xᵢ₋₁. Each of those applications is of a top-level operator on a lower value. After the first Xᵢ application, further copies stay lower by induction if i < h and by the top-level result if i = h. At the base a numeral builds powers or returns a numeral or constant, and K M returns M.

Hence n−1 of the arguments suffice to reach depth zero. One more turns either base possibility into a numeral. Further numerical arguments are harmless.

## Case 338 leaves at most one level

Write R a b = b a. Now X₀ = R and Y = Xⁿ M. The result is Xₙ iterated n times on M. The first step builds Rⁿ M, of depth n in the [reversal hierarchy](107-return.md). The same strict decrease just proved applies to the constructor Y b = b X, with a single application in place of n. Thus each subsequent step at positive depth decreases it by at least one, since the argument starts at zero depth and all copies of the operator have the same depth. Xₙ has depth at most one, so even one application to a numeral gives a numeral. The checker allows other homogeneous numerical seeds for the inner repetition and other homogeneous final clocks and operands.

Run `python3 -m unittest test_round14.Mathematics.test_diagonal` and `python3 round14.py`. These claims concern the indicated families. In particular the commuting test does not apply to cases 100–102, where the argument T itself changes with the current state.
