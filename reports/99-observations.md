# Induction from a conjunction of observations

A tower term hidden inside a 41-bit program can be proved numerical without a formula for its height. [induct41.py](../induct41.py) searches for a **conjunction of finite observations** that is preserved by one step of the tower and that forces a Church numeral at the end.

Use full β-normalization without η, M=Cₙ. A program F is λx.B. A *tower* is a subterm t = op^[j] seed of B at binder depth d, where every op^[i] has the same shape (`homogeneous` in [proof37.py](../proof37.py)). Replacing every occurrence of t under the outer binder by a fresh variable X (`substitute`) turns B into a body over X.

## The claim

Fix a tower and a start s. Run the abstract algebra over values built from I, K, D, N (a numeral above the input cutoff), constants c, closures l, applications a and powers p (`algebra` in [induct41.py](../induct41.py)). Evaluate seed and op, apply op s times to the seed value v, then collect the invariant: every pattern in a fixed grammar (`patterns`) whose expansion at v is fixed (no free X) and bounded is recorded with its value. Up to twelve times, apply op to X (twice in a parity proof) and keep exactly the recorded patterns that still map to the same values. If all of them survive, the step is abstractly an invariant of the conjunction, and the body is evaluated at X; the result must read as a numeral (N, zero, or pass the two-binder test in `accepts`).

**Soundness.** The invariant patterns are closed under the step, so by induction the conjunction holds after every number of iterations from the start. The final body evaluation uses only those facts, so the normal form of F Cₙ has the numeral shape for every n for which the concrete prefix of s steps was checked separately. With `split`, the two parities of s are certified independently, which is exactly the `(0, a, b)` parameters in the ledger: tower index, then one start per parity class.

The cutoff bounds both the height and every symbolic exponent from below. A homogeneous application tree of M has an index at least n with the same parity for n ≥ 2. A nested chain multiplies such indices, retaining these properties. In the split proof each parity starts at or below the cutoff with matching parity and advances by two steps. The power rule uses a fixed point or a two-cycle reached by the cutoff. The symbolic X denotes the same state throughout each implication, while two occurrences of the numeral class can represent different indices. A syntactic λz.g z is contracted only when z is absent from g and g is already known to be an abstraction, so this follows from β alone.

## Limitations

The pattern grammar is finite and the fuel is 40,000 steps, so the prover is incomplete: a preserved conjunction outside the grammar leaves the case open. The start values are searched only up to the minimum (two or four in round 6), and inputs below the minimum are verified concretely by the caller. The result is a numericality proof under full β-normalization without η; it is not a growth comparison.

## Example and check

    00000101011100000011001110101100001100010
    F = λa b.(((a λc d.d (c d)) a) λe.e (λf.f))

is proved always numerical by `induct41.decide(F, 2, False) == (0, 1)`, meaning tower zero and start one. In fact, for U = λe.e I the tower satisfies X₀ = M and Xᵢ₊₁ b = b (Xᵢ b). Then X₁ U = U (M U) = M U I = I, because U I = I. This observation persists at every subsequent step and the unused outer binder turns I into C₀. The input zero is checked separately. Run `python3 -m unittest test_round6.Examples.test_examples` for this and the other proof families, and `python3 round6.py` to replay all 359 rows of [the ledger](../results/round6.csv) without timers. Exact start values can depend on the Python build; the verdicts do not.
