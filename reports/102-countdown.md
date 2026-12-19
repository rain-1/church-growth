# An initial stack, a long countdown and a finite boundary

Some 41-bit programs iterate a step over a seed M=Cₙ or P=C₂ whose height grows like n, n² or nⁿ, while the *visible* state is a short stack that counts down to a fixed boundary. [stacks41.py](../stacks41.py) proves these always return Church numerals.

Use full β-normalization without η. Let the tower be t=op^[j] seed at the top level of F=λx.t. The step op must have one of the homogeneous shapes recognised in `proves` (depth one, two or three), and the factors in front of the step give the grade: all M gives height min(2,j), any other factor gives height three (n, n² or nⁿ, all nondecreasing on n≥2).

## The claim

`boundary(step, r)` evaluates the finite part exactly: starting from the state S₁=I it applies the step (via `reduce_pass` in [tier35.py](../tier35.py)) until the state re-enters the list S₁,…,S_{r+1}, building a transition table, and requires that two steps from S₁ return to S₁. Then for every d with 1≤d≤2r the parity conditions on d (a square is 0 or 1 mod 4 when r=2 and depth 2) and the spare moves are checked so that the state after d binders is exactly S₁. If all checks pass, `stacks41.decide(F)` holds and F Cₙ is a Church numeral for every n.

**Soundness.** The height grade lower-bounds the number of iterations for n≥2; the finite table is evaluated concretely, and the remaining binders d are handled by the exact transition count. The seed must be M or P so that the initial state is the identity stack. Inputs below the minimum are checked concretely by the caller (`point` in [round6.py](../round6.py)).

## Limitations

Only the three listed step shapes and the two seeds are recognised; everything else stays open. The proof is numericality under full β-normalization without η, not a growth comparison, and it needs the boundary table to close within 24 moves per state.

## Example and check

    00010101011010100001010110100000110001010
    F = λa.((((a a) a) λb.((b b) λc d.c) λe.e) a)

is accepted by `stacks41.decide(F)` and recorded as `yes, countdown, input 2` in [the ledger](../results/round6.csv); direct evaluation confirms numerals at inputs 0, 1 and 2. Sixteen of the 359 expressions were proved numerical this way. Run `python3 -m unittest test_round6.Examples.test_examples` and `python3 round6.py` to replay the ledger.
