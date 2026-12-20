# 18 · From one bad input to the entire domain

[Guide](README.md) · [Propagation search](../../diagonal41.py) · [Fixed diagonal](../123-diagonals.md) · [Alternating domain](../124-domains.md) · [Profiles](../../results/domains13.csv)

**Result.** Prove an exact set of inputs on which a function returns a numeral. Every excluded input in this particular procedure is proved to diverge at weak head. Thus its positive set is simultaneously the domain of full normalization and the set of numerical inputs. That coincidence requires proof. A normal but nonnumerical output belongs to the first set only.

## One expression, two infinite branches

For case 278 take M = Cₙ, K a b = a and

    A b = M (b (K b))         T x = x x M x         answer = T^⟨n⟩(A).

For n ≥ 2 and a numeral U of index at least two, A U = K U and A (K U) = M U. Thus A alternates between a numeral and a constant returning a numeral. Also A A = M (M A), which acts as n² compositions of A.

When n is odd, A^⟨n²⟩(M) is a constant returning a numeral. Its application to A finishes the first T step at a numeral. Every later T on a numeral is a tree of numerical applications. When n is even, A^⟨n²⟩(M) is a numeral C_q with q ≥ 2. Hence T A is a q-fold composition power of A.

Why does this second branch fail? For Y any p-fold composition power of A with p ≥ 2, expand

    A Y      = M (Y (K Y))
    Y (K Y)  = A^⟨p−1⟩(M Y)
    M Y      = A^⟨np⟩.

After the first copy acts on K Y, the next copy is A applied to another power of A of length at least two. Claim that every such A Y diverges after any one further operand. At finite head budget zero this holds vacuously. The displayed recurrence spends the head contraction of A Y and invokes the claim at the smaller budget. For any u satisfying this one-operand property, u (K u) diverges immediately at weak head. Thus A u again satisfies the property, and M preserves it under positive iteration. These facts cover all remaining copies. The [guarded proof](05-guard.md) now gives the claim at every budget.

Consequently Y Y diverges after any one operand, and T Y provides M and then Y. The second update diverges. T sends a divergent state straight back to the head, so all later states diverge too. Zero and one succeed by direct evaluation.

## How the algorithm lifts a small proof

Read the application spine beneath the input binder, recording trailing operands. Factor the possible tower into seed, state update and homogeneous numeral counts. The counts give a total height at least n on n ≥ 4. Search for one of three sufficient shapes, with an offset recording the extra levels needed to transfer a local failure to the final result.

1. **Offset zero.** An update with state X at the head preserves head divergence of X. A divergent state at height j suffices at every height at least j.
2. **Offset one.** An update returning a lambda has a head prefix X G independent of the new operand. If X G diverges, the next state diverges after every argument. In particular supplying G reproduces the condition. Require at least one final operand.
3. **Offset two.** For Xᵢ₊₁ b = b L(Xᵢ,b) with L(a,b) = λc.c a b, test the diagonal Dᵢ = Xᵢ Xᵢ. Allow extra arguments after c a b. Require two final operands that are numerical trees of the input.

For the third rule, L(a,b) L(a,c) reduces to a a c b. Hence Dⱼ exposes Dⱼ₋₁ with trailing operands, propagating divergence up the diagonal. To reach the diagonal from Xₕ U V with U,V numerical of indices at least two, the first update of L(Xₕ₋₁,U) on V gives V Xₕ₋₁ U. Its second inner application of Xₕ₋₁ feeds a freshly built L to a previous L with the same first capture Xₕ₋₂. The displayed identity exposes Dₕ₋₂. All remaining copies put their argument at the head and additional trailing operands cannot rescue divergence. [Note 123](../123-diagonals.md) expands this reduction in detail.

## Complete the certificate

Build each target by substitution at heights one through five with a 400-unit size guard. Try moduli 2, 6 and 12 at cutoff four. For every required residue, the [guarded checker](05-guard.md) may choose delay zero, one or two. Require **zero final probes**, since a probed rejection would give the wrong propagation premise. Try all residues divergent, or just one parity with [DAG acceptance](04-dag.md) of the other. The driver also tries direct residue classifications without propagation.

Individually classify every input below max(4, height+offset). A positive needs an actual numeral proof and a negative needs an unprobed divergence proof. Return a string for this prefix, two signs for the tail in absolute even,odd order, then height, offset, modulus and delays. Missing any sign invalidates the complete certificate.

```python
import blc, diagonal41

a = blc.parse("00010110000101011010110100001110011000110")
b = blc.parse("00010101011000000110000101101110110101010")
assert diagonal41.complete(a) == ("++-+", "-+", (2, 0, 2, (1,)))
assert diagonal41.complete(b) == ("++++-", "--", (3, 2, 12, (0,)*12))
```

Case 278 is defined exactly at zero and the odd inputs. Case 68 is defined through three. Its height-three diagonal plus offset two proves the result from five, leaving input four to the separate prefix proof. The difference between where a theorem starts and where failure starts is easy to miss. Of [136 complete profiles](../128-round13.md), 76 used propagation and 60 used direct residue tests. Its failure cannot rule out recovery or establish a first failure.
