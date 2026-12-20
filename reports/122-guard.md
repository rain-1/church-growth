# A recursive call can return a lambda and still prove divergence

Cases 66 and 68 of the [original list](../results/cases41.csv) both use X₀ = M = Cₙ and ask for Xₙ M M, with K a b = a.

    66    Xᵢ₊₁ b = Xᵢ Xᵢ (b (K b))
    68    Xᵢ₊₁ b = b (λc.c Xᵢ b)

Case 66 diverges at weak head from three onward. Case 68 does so from four onward. Below these thresholds the answers are Church numerals in full β-normal form, without η. [Note 123](123-diagonals.md) proves the uniform statements. Here we give a hand proof for 66 and the soundness argument for the shared automatic rule.

## Why an immediate divergence assumption fails in 66

Suppose n ≥ 2. Write P = M M = C_p, A = X₁ and B = X₂. Superscripts denote functional iteration. Then

    A b = P (b (K b))
    A (K b) = P b
    A A = P (P A) = A^(p²)
    B b = A^(p²) (b (K b)).

Set q = p². The critical call is B (K B). One expansion gives

    B (K B) = A^q B
    A B = P (B (K B)).

A B immediately leads to an abstraction because P is a positive numeral. The same holds for the whole A^q B. The recursive call can return a lambda.

Write L for divergence after any single argument. If u satisfies L then so does A u. Indeed u (K u) diverges at weak head, and applying a positive numeral to it gives a function diverging on any input. Also P sends L to L. The two displayed equations therefore reproduce the L assumption on B (K B) after at least one head contraction. The budget argument below makes this implication noncircular.

It follows that B B = A^q (B (K B)) satisfies L. Consequently X₃ b diverges on every b. Each higher level inherits this property because its first call is Xᵢ Xᵢ. In particular Xₙ M M diverges for n ≥ 3. Direct reduction checks the remaining inputs.

## What the automatic prover guesses

[guard41.py](../guard41.py) evaluates applications of abstract operators to abstract operands. If a pair is requested while already being evaluated, the prover records a hypothesis for that pair. H_d means that d arbitrary closed arguments suffice to force weak head divergence. The search tries d = 0, 1, 2. When the original request finishes, the result must be H_e with e ≤ d. Every such obligation must succeed. A cycle that returns an ordinary function fails this check.

The final program is tested on its own and then with one or two copies of I. Direct failure proves weak head divergence. A probed failure rules out a Church numeral since Cₖ I and Cₖ I I both normalize. The probe count describes the **final expression**. The delay describes an **internal hypothesis**. In 66 these are zero and one.

## The finite-budget proof

Let H_d(k) mean that after d arbitrary arguments there is no weak head normal form in fewer than k head contractions. At zero every term qualifies. Smaller d gives a stronger condition since extra arguments cannot shorten the head computation up to its first abstraction.

At budget k interpret each ordinary node as a term reducing by β to the indicated form. Closures have the recorded body with captured terms from their environment classes. Constants, identity, numerals and positive composition powers have their usual lambda representations. H nodes have the meaning just given. Every class weakens at smaller budgets. Repeated occurrences of a class may denote different terms.

First cut the recursive calls, using their promised H labels as premises. What remains is a finite derivation. Every operation is valid at a fixed budget.

* Ordinary application can reduce the operator and operand to their representatives, then use β reduction. No reduction of an H operand is required. The [head length lemma](115-spine.md) says that reducing anywhere cannot increase the finite time to weak head normal form. Thus a lower bound obtained after reductions holds before them too.
* An H operator consumes one argument, decreasing d down to a minimum of zero. Every positive power of H₀ or H₁ satisfies H₁ because its outermost copy receives an argument.
* Numerals, powers and iteration use the arithmetic and orbit rules below. An unneeded argument can be discarded even if a proof found divergence inside it.

Prove all cut hypotheses simultaneously by induction on k. The base is vacuous. For k+1, the inputs can be weakened to k. Every recurring pair has an operator which is a lambda closure or a composition power. Other node kinds cannot recursively evaluate an application in their own rule. Reduce to that representative, retaining any extra test arguments, and contract its outer redex **at the head**. The remaining finite derivation with cut premises at k gives at least k further steps on the required arguments. The paid head step gives k+1. Reductions used to expose the representative cannot invalidate this bound by the same head length lemma.

This proves the hypotheses at every finite budget. The main derivation can now use them at any budget. A final H₀ cannot have a finite weak head computation. Caching shares finite subderivations and never removes the need to check a cut.

## Why unbounded counts are allowed

An index below the cutoff is exact. At or above it we retain a lower bound and a residue modulo 2, 6 or 12. The cutoff is at least four. Positive iteration counts multiply when powers compose. Applying Cₐ to Cᵦ gives index b^a. For b = 0 or 1 handle the result separately, with the zero iterator handled before powering. Otherwise a capped base or exponent guarantees a capped result. Modulo three a nonzero base needs only exponent parity, and modulo four an even base gives zero from exponent two onward while an odd base needs only parity. The smaller moduli follow as well.

When iterating a stored operator the checker follows the sequence of **classes**. A repeated class allows skipping full periods because every member has the indicated successor class. For an inexact count the cycle must start by the cutoff and its period must divide the modulus. These conditions justify using one representative for an entire infinite residue class.

Resource limits give no verdict. Run `python3 -m unittest test_round13.Mathematics.test_guard` and `python3 round13.py`. In the [ledger](../results/round13.csv) the five parameters are probes, number of distinct hypotheses, cutoff, modulus and delay.
