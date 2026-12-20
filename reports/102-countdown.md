# An initial stack, a long countdown and a finite boundary

Use full β-normalization without η. Write M = Cₙ, P = M M = C_(n^n) for positive n, I = λx.x and K = λx y.x. Define S₀ = I, Sⱼ₊₁ = K Sⱼ. **S₁ is Church zero.** These conventions correct the seed and stack indices in the original description of round 6.

[stacks41.py](../stacks41.py) proves the following family returns S₁ on n ≥ 2 whenever its finite checks succeed. The program iterates a step H times on the given seed. H is the product of the indices of the nested numerical iterators. They are homogeneous trees of M. Hence H has the parity of n, and any non-leaf factor is at least nⁿ.

## First step and countdown

Here t is I or x I. The state after the first step is S_d. The last column counts arguments on the head x.

| Step on x | Seed | d | r |
|---|---|---|---|
| x x K t | M | nⁿ | 3 |
| x (x K) t | M | n² | 2 |
| x (x (x K) I) | M | n² | 1 |
| x ((x K) t) | M or P | index of seed | 1 |

A positive numeral sends I to I, so either tail gives I at the seed. Iterating K builds the indicated stack, and iterating the operation of adding n binders n times gives n² binders. Iterating a nonempty stack as a function leaves that same constant function.

The search requires H ≥ d and H ≥ n². At every depth greater than r the leading x discards all r arguments. This removes exactly r binders and does not inspect the arguments. Consequently

    J = floor((d−1)/r)
    b = d − r J
    remaining moves = H − 1 − J.

After J countdown moves the state is S_b with 1 ≤ b ≤ r.

## Finite proof

The checker reduces the step on all of S₀ through Sᵣ and needs every answer to stay inside the table. It also checks that two moves from S₁ return to S₁. It suffices to check d modulo 2r to know b and the parity of J. The parity of H is that of d. For r = 2 a square d is 0 or 1 modulo four.

For r = 1 the remaining move count is nonnegative. For r ≥ 2 we have d ≥ 4, so at least two moves remain. Try the smallest permitted count of the right parity, either 0 or 1 for r = 1 and 2 or 3 otherwise. If the result is S₁, every additional pair preserves it. This proves the claim without counting all H steps.

## Example and limitations

Case 151, `00010101011010100001010110100000110001010`, iterates x ↦ x x K I on M with H = n^(n^n). At n ≥ 2 it builds nⁿ binders then removes three per move down to the finite table. Inputs 0 and 1 are separately checked by the caller. Sixteen expressions in [round 6](../results/round6.csv) used this test. It decides only the recognized shapes with closed boundary tables. Run `python3 -m unittest test_round6.Examples.test_examples` and `python3 round6.py`.
