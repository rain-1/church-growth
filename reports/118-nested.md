# Cases 70 and 328 fail after one more argument

Use full β-normalization without η to read Church numerals, and call by name for observing the head. Write g ∘ h for λc.g (h c). [Cases 70 and 328](../results/cases41.csv) share the same tower

    X₀ = M = Cₙ
    Xᵢ₊₁ b = b (b ∘ Xᵢ).

The first answer is Xₙ M M. The second is M Xₙ M. **At n = 3 for case 70 and n = 2 for case 328, supplying one further arbitrary argument gives weak head divergence.** A numeral on I would normalize, so both fail the strict test. We make no claim of immediate divergence of the unprobed results.

## A class closed under composition but hostile to itself

B means weak head divergence. L means divergence after any argument. Let N and H have the following application rows, with unconstrained cases omitted.

| Operator / operand | B | L | N | H |
|---|---|---|---|---|
| B | B | B | B | B |
| L | B | B | B | B |
| N | L | L | N | H |
| H | L | L | N | L |

Both B and L take even an unconstrained argument to B. The rows use the finite observation budgets of [note 106](106-tables.md). In particular B suffices wherever L is required. N includes every numeral of index at least two by idempotence of the rows. It is a specification used to prove divergence. It makes no promise of numericality.

By composing rows we see that N ∘ N satisfies N and each of N ∘ H, H ∘ N and H ∘ H satisfies H. Yet **H applied to H gives L**.

1. X₁ satisfies H. On B or L its body gives B. On N the composition with M is in N, giving N. On H the composition with M is in H, giving L.
2. X₂ therefore maps N to H and H to L. Indeed the compositions with X₁ are in H for both arguments. It sends L to B.
3. At two, case 328 gives X₂ (X₂ M), in L. At three, case 70 gives (M ∘ X₂)³ M. The successive labels are H, L, L.

## Automation

[nested41.py](../nested41.py) retains concrete closures and can test a class when an application needs it. A closure may capture other closures. To prove a row for λx.E, check E under each constrained argument assumption. If the answer is itself a lambda the checker may prove another row for it recursively. This is the step needed for the inner composition above.

As in note 106, at finite budget k a lambda is tested on arguments at every smaller budget j. Its head contraction leaves the body at budget j. All captured assumptions remain available by weakening. An application of a table row uses the same budget for its two operands and conclusion, justified by the prefix lemma there. A concrete β step can also be performed and its conclusion transported back by head expansion. Thus each completed finite proof is valid at every budget, even with nested closures. Unfinished attempts, recursion limits and fuel exhaustion are inconclusive.

The executable search uses the four tables of note 106 with separate A and Q classes, including one where both rows coincide with H. Table 2, which also has a stronger A row, is tried first. The proof above suffices with H alone. The evaluator may keep an abstraction concrete until needed or try assigning a row immediately. It tests zero, one or two arbitrary probes. Two probes suffice for rejection because Cₖ I I normalizes. The ledger records probe count, table index and whether eager assignment was used.

Run `python3 -m unittest test_round12.Mathematics.test_tables` and `python3 round12.py`.
