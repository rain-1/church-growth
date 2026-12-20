# 7 · Discover a conjunction of inductive observations

[Guide](README.md) · [Search and algebra](../../induct41.py) · [Original proof](../99-observations.md) · [Benchmark driver](../../reach_church.py)

**Goal.** Establish literal Church outputs uniformly on a tail by learning a finite collection of facts about a changing function. The full function need never be identified. The key design choice is to let different observations support each other during induction.

## A single observation that survives forever

Case 1 has a state X₀ = M = Cₙ, update Xᵢ₊₁ b = b (Xᵢ b) and final expression λz.Xₙ U, where U = λe.e I and I is identity. Since U I = I, for n positive

    X₁ U = U (M U) = M U I = I.
    Xᵢ U = I   implies   Xᵢ₊₁ U = U I = I.

The output is λz.I = C₀. Even though the functions change, the entire proof on the tail fits in X U = I. At input zero the stated expression must be checked directly. The implementation uses a lower bound of two here and also checks input one.

## Find a place to generalize

Walk beneath the input binder and at most two further binders. Detect a nested numerical iterator applied to a seed. Its factors are homogeneous application trees of M. For n ≥ 2 each has index at least n and parity equal to n's parity, by induction using index bᵃ for application. Their product has the same properties. Thus the number of updates is at least the input cutoff and has known parity if n does.

A target below output binders must ignore those binders. Replace occurrences of the same target at the chosen depth by a new state variable X, beyond the original input variable. Keep the remaining expression as a consumer to test after learning. Enumerate starts s from zero through the input cutoff. Either prove preservation by a single update, or use one start of each parity and prove preservation by two updates.

## Construct possible lemmas

Evaluate the seed and take s steps. Represent numeral class N, I, K, duplicator D, constants, lambda closures, powers and residual applications. Evaluate closure bodies on supplied arguments. I returns its operand, K adds a constant wrapper, D duplicates, N builds a positive power. Reduce a residual expression by a stored fact when one matches. Powers can be evaluated through a fixed point entered by the cutoff or through a two-cycle in a parity branch.

Build a finite library of arguments including N, I, C₀, K N, K, D, K C₀, and ten expressions formed from the input or state, such as λe.e I. Write P(X) for an abstract positive power with the permitted count. The pattern generator tries the following shapes with the indicated library and state extensions.

    X a                  (X a) b               X (a b)
    P(X) a               P(X) (X a)            X a b c

Single arguments can include K X, the two-argument patterns allow X and P(X), and the last shape uses just N,I,X. Instantiate each pattern at the initial state. Retain the bounded results which are fixed symbols independent of X or finite constant wrappers around such symbols. N here still allows different numerical indices at different uses. Also record when the state is known to have a lambda representative.

## Delete facts until they imply themselves

1. Assume all remaining facts at an arbitrary X, apply the update once or twice, and call the result Y.
2. If the lambda assumption was used but the result no longer guarantees it, drop that assumption and retry. It is needed for simplifying λz.X z by β alone.
3. Re-evaluate every pattern at Y under the old assumptions. Keep only those reproducing their old result. A failed evaluation loses that candidate.
4. If any fact disappeared, **test again**. An earlier success may have relied on a deleted premise.
5. At stability run the final consumer with X still symbolic. Require a numeral class, K I, or a successful [two-binder test](02-numerals.md).

The invariant contains the base state by construction. The last pass proves the conjunction implies itself after the stride, so ordinary induction proves it for every reachable index in the branch. Parity and the lower bound ensure that the desired count belongs to a proved branch. The consumer uses only its retained facts. This is why a finite set of observations can support an unbounded result.

```python
import blc, induct41, round6

F = blc.parse("00000101011100000011001110101100001100010")
assert all(round6.point(F, n) for n in range(2))
p = induct41.decide(F, 2, False)
assert p is not None
print(p)  # tower number followed by the induction start
```

The implementation uses a 40,000-application fuel allowance per algebra instance, a structural guard of 90 traversal iterations and at most twelve pruning passes. An omitted observation can prevent discovery. On the [longer retry](../161-reach.md), parity-split observations recovered cases 1, 2, 10, 75 and 97. Success certifies shape, with no numerical formula required.
