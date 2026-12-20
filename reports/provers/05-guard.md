# 5 · Guess how many arguments force a loop

[Guide](README.md) · [Cyclic application prover](../../guard41.py) · [Budget proof](../122-guard.md) · [Uniform tails](../123-diagonals.md)

**Claim.** For a given Church input, exclude a literal Church output by proving weak-head divergence either directly or after one or two identity arguments. The internal recurrence may itself reach a lambda. This is the reason to infer a *delay*.

## The puzzle in case 66

Write M = Cₙ, K a b = a and X₀ = M. The update and answer are

    Xᵢ₊₁ b = Xᵢ Xᵢ (b (K b))           answer = Xₙ M M.

For n ≥ 2 put P = M M = Cₚ, p = nⁿ, A = X₁ and B = X₂. Then A b = P (b (K b)), and A (K b) = P b. Thus A A = P (P A) is a p²-fold composition of A. Write q = p². The critical pair satisfies

    B (K B) = Aᑫ B
    A B     = P (B (K B)).

A positive numeral applied to anything can expose a lambda. Treating every repeated call as immediately divergent would misdescribe this one. Ask instead whether **one further argument always forces divergence**. If u has that property, u (K u) diverges, so A u has the property too. Positive iteration preserves the corresponding observation. The two equations can therefore justify the same delayed assertion that they use.

## Execution with conditional hypotheses

Use interned nodes for numerals, identity, constants, lambda closures, powers and H_d. The last denotes terms that fail at weak head after any d closed arguments. Numerals use the [packed arithmetic and orbit rule](04-dag.md). Keep a cache of completed application pairs, a set of currently active pairs and a set of pairs that were actually cut.

1. Choose a common delay d from 0,1,2. Evaluate the program body with the input bound to its packed numeral.
2. On entering an active pair (g,x), record that pair as a cut and immediately return H_d to its caller.
3. Otherwise mark the pair active and execute its rule. A closure evaluates its body in the extended environment. Identity returns the operand. A constant returns its stored value. A positive numerical operator forms a power, and a zero operator returns identity. Applying H_e gives H indexed by max(0,e−1). Every positive power of H₀ or H₁ satisfies H₁ because its outermost copy receives an argument.
4. Remove the active mark. For **every** pair used as a hypothesis, its actual result must be H_e with e ≤ d. Discard the whole attempt on any failure. A constant that ignores a recursive operand can therefore still return normally.
5. Look for H₀ at the final expression and then after each of two successive applications to I. The default driver tries inputs 0 through 5, cutoff 6, modulus 2 and a budget of 1,500 uncached applications per attempt.

The internal delay d and final probe count are independent. If the probe count is zero the original application diverges at weak head. With probes the conclusion is weaker. Every Cₖ I and Cₖ I I normalizes, so divergence of either rules out Cₖ at the original root.

## Why this circular-looking proof works

For a natural budget j, read H_d(j) as excluding a weak-head result in **fewer than j** head contractions after d arguments. At zero this is vacuous. Smaller delays imply the claim for larger delays because a suffix cannot bypass the initial head computation. Interpret captures and power bases at the same budget. All these conditions weaken at smaller budgets.

Cut the recursive dependencies. The remaining finite calculation is sound at a fixed budget given its cut premises. The head-length lemma in [note 115](../115-spine.md) says that reducing internally cannot increase a finite remaining head cost. A lower bound after such reductions therefore holds before them.

Prove the cut premises simultaneously by induction on j. At j+1 weaken inputs to j. A recurring pair must have a closure or composition power as operator because only those rules recurse through application. Expose that lambda representative and spend **one head contraction** with the test operands still attached. The remaining finite derivation uses the cut assertions at budget j, giving at least j more steps. The return check ensures the delay suffices. This proves all assertions at every finite budget, excluding a finite return.

```python
import blc, guard41

a = blc.parse("00010101011000000101110110011000110101010")
b = blc.parse("00010101011000000110000101101110110101010")
assert guard41.check(a, 3, 6, 2, 1) == (0, 1)
assert guard41.check(b, 4, 6, 2, 0) == (0, 1)
```

These checks give particular witnesses. The [diagonal argument](../123-diagonals.md) goes further and proves divergence on every input from three and four respectively. On the [pooled comparison](../161-reach.md) guarded applications recovered 103 of 184 negative cases. A failed cut says nothing about whether a different delay or argument pattern would work.
