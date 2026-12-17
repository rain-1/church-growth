# Six arrangements of three leaves

Write Cₙ = λf z.fⁿ z. We ask for full β-normalization without η and measure unshared BLC bits. Choose a binary application tree E with leaves x,y,y. There are three possible positions for x and two parenthesizations. Define

    Bₓ = λy.E
    S x = x Bₓ
    F n = n S n

All six programs cost 29 bits. They agree on termination at zero and one. At two their domains separate permanently.

| E | BLC of F | Exact domain |
|---|---|---|
| y (y x) | 00010110000110000110011011010 | all |
| y (x y) | 00010110000110000110011101010 | {0,1} |
| x (y y) | 00010110000110000111001101010 | {0,1} |
| (y y) x | 00010110000110000101101011010 | {0,1} |
| (y x) y | 00010110000110000101101101010 | all |
| (x y) y | 00010110000110000101110101010 | {0,1} |

At zero the result is C₀. At one the first iterate is β-equivalent to B with x = C₁, which normalizes in each case. The [persistence calculus](20-persistence.md) checks the four failures by a single rule. Here we prove both totality results. In fact the positive seed and the finite iteration count can be chosen independently.

## The rank that stays on the right

Take Bᵤ y = (y u) y. Assign rank zero to positive Church numerals. For each value u at rank a−1, assign rank a to all positive composition powers of Bᵤ. Powers act by repeated application. We work up to β-conversion and a rank is a witness, with no uniqueness requirement. Each expression normalizes by construction. On a fresh variable q, Bᵤ q has variable head, and applying Bᵤ again preserves that property. The same argument under the remaining binder normalizes a composition power.

**Application preserves the rank of the operand.** Induct on the sum a+b of operator and operand ranks. A numeral acting on another gives a positive numeral. Acting on a positive power it multiplies the repetition count. This settles a=0.

For a positive a, first apply a single Bᵤ to v of rank b.

    Bᵤ v → (v u) v

The inner application has rank sum b+a−1. By induction it produces rank a−1. The outer application now also has rank sum a−1+b, so it produces rank b. Any finite positive number of these steps keeps rank b. This completes the induction, even when b exceeds a by an arbitrary amount.

Consequently x Bₓ takes a witness of rank a to one of rank a+1. Starting from Cₙ at positive n, we can give the output a witness of rank n. An increasing rank here certifies membership in an increasing family of normalizing expressions. The decreasing measure inside the application proof is the sum of two ranks.

## The rank that drops after a collision

For Bᵤ y = y (y u) use the same construction of levels with this new B. Every positive power again normalizes on a fresh variable. Prove closure of levels 0 through d under application by induction on d.

The base case is numeral exponentiation. Suppose closure holds below d.

1. A level-d operator takes a lower operand v to a lower result. For one step v (v u), both v and u are lower. Apply lower closure twice, then repeat for powers.
2. Apply any positive-level operator to a level-d operand v. In v (v u), u is lower. Step 1 therefore applies twice. Later iterations stay lower by step 1 or lower closure.
3. A numeral applied to a level-d power simply repeats it. The remaining applications are in the induction hypothesis.

This proves closure without needing to compute the enormous exponents. In particular x Bₓ is again in the union of levels.

## A different way to use the same six trees

The six programs (Cₙ B Cₙ) Cₙ with B x y = E are **all total**. Here the step is B itself. Put X₀ = Cₙ and Xᵢ₊₁ = B Xᵢ. For positive n, four cases preserve the property of mapping positive numerals to positive numerals.

* y (x y), x (y y) and (x y) y follow from numeral closure.
* (y x) y iterates x on a numeral seed, so the property again suffices.

For y (y x) and (y y) x, a positive numeral y produces a positive composition power of x. Every Xᵢ with i positive sends neutral normal forms to neutral normal forms once Xᵢ₋₁ normalizes. Indeed y heads the body in both cases. Induction on i with a fresh y proves Xᵢ normalizes. Thus a positive power of Xᵢ normalizes by iteration on a fresh variable. Powers of X₀ normalize by [neutral powers](12-closure.md). Zero is checked separately.

## Replay and limits

On goblin run `python3 -m unittest test_rank.RankTests.test_six_permutations` and `python3 replay27.py results/exploratory/scan29.csv`. [rank.py](../rank.py) recognizes the two families and the six numeral actions. The tests check the orientation of every tree. These ranks certify termination. They do not bound the shortest proof or determine the bit size of the output.
