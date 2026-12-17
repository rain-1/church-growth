# Six inputs still suffice through 34 bits

[Counts](../results/34/summary.csv) · [Every new strict verdict](../results/34/strict.csv.gz) · [All second-pass cases](../results/34/resolutions.csv) · [Numerical growth frontier](../results/34/frontier.csv)

For a closed binary lambda program f let success at n mean that f Cₙ has full β-normal form exactly Cₖ = λa b.aᵏ b for some k ≥ 0. No η. Failure includes divergence. We count only program bits.

**Census theorem.** Through 34 bits success on 0 through 5 implies success on every input. The [32-bit example](30-six-inputs.md) keeps the bound sharp. Every acceptance has an all-input argument, and each rejection has a witness at most five. An unfinished evaluation never counts as a rejection.

| Bits | Programs | Always numerical | Rejected | Needed a second pass |
|---|---:|---:|---:|---:|
| ≤32 | 2,148,823 | 283,278 | 1,865,545 | See [earlier census](32-census.md) |
| 33 | 1,761,907 | 220,671 | 1,541,236 | 58 |
| 34 | 3,288,605 | 407,845 | 2,880,760 | 87 |
| Total | 7,199,335 | 911,794 | 6,287,541 | |

The new tiers target the strict numeral question. They leave general domain classification and eventual numerical output after exceptions for separate work. A rejection witness need not be the first failure.

## A map can be the induction hypothesis

At n ≥ 2 let P consist of terms reducing to Church numerals of index at least two. Let H consist of terms taking every member of P into P. We can apply a map in H to a numeral in P even without knowing a formula for the map. Also P is contained in H by exponentiation. For X in H and Cₖ in P, Cₖ X is again in H by composition.

[carrier.py](../carrier.py) executes the program on abstract values. At a repeated update it tries the following argument for either class S. Prove the current seed belongs to S. Replace it by an arbitrary member of S. Prove one step maps that member back into S. Any remaining number of steps is now safe. To prove that a closure belongs to H, apply it to an arbitrary P and require a P result. No assumption that every H is a numeral enters this test.

For example the 33-bit `010001101000000101100101101101010` applies B B to Cₙ where B t a = a (a t a) a. If t is in H and a in P then a t a belongs to P, hence B t is in H. So n iterations of B from M=Cₙ stay in H. In B B M = M (M B M) M the inner result is precisely this map, which can now be iterated n times on M. This proves normalization to a numeral even for an index too large to expand.

The other tactic follows a deterministic orbit until an abstract value repeats. Abstract equality only asserts membership of the same class. Every transition must work on **all** members, so an abstract cycle gives a valid classification of all future positions. We track a lower bound on the count and a residue modulo 1, 2, 6 or 12. For powers modulo 12 the residue of the exponent suffices once the exponent is at least two, by reducing separately modulo three and four. The other moduli divide 12. A lookup requires that we reached the cycle and that its period divides the available modulus.

We keep I and C₀ separate. Optional compression recognizes K x = λy.x and the [nonempty lists](06-families.md) of members of P. Applying a list to a numeral, another list or I gives a member of P. A numeral acting on a list repeats it at least twice. If a list is applied to λz.z L with L itself a list, the result is a repeated list after the first operand, then a numeral if any operands remain. The code distinguishes singleton from longer lists. A numeral acting on a constant function gives that constant function. Forgetting a representation can lose proofs, so the prover retries without compression. These rules and the index interpreter solve most of the second pass.

## Small structural rules

[higher.py](../higher.py) recognizes the following families after checking inputs zero and one on all positive-tail acceptances. Write M=Cₙ, Z=C₀, D x=x x, R x y=y x. Function superscripts denote repeated action. Write Kʲ X for j unused outer binders.

* **Peeling.** From Kⁿ M, n applications of x ↦ x I or x ↦ x (K x) return M. From K² M, n applications of x ↦ x I give M at two and I thereafter. Two final M operands always yield a numeral.
* **Wrapping.** Iterate x ↦ x (y K I) n times on M where y is M or x. The first result is Kⁿ I. Each further step removes one binder, leaving K I = Z.
* **Reversal.** (Rʲ X) Y gives Y (Rʲ⁻¹ X) for j ≥ 1. The final Z, K Z or K M discards the argument. In one case the extra outer binder around I makes Z. The variant λx y.y (K x) also works with K M. In the self-application of Rⁿ (K M), including the case where a final D triggers it after one reversal, the two reversal counts decrease alternately until K M wins and returns M. In the D case the two starting counts after duplication are n−1. Optional final M gives a numeral.
* **Fixed arguments.** From K M, both updates a ↦ λb.b (a b) and a ↦ λb.b a b preserve the answer M at I. For a ↦ λb.b a I maintain that a I and a M are in P and that a sends those intermediate values into P. More precisely a sends I and every X in P into P by induction, since X a I iterates a a positive number of times from I.
* **Shells.** States are X or K X with X in P. For a ↦ a (K (a a)), a ↦ M (a (K a)), a ↦ a (K (a M)) and a ↦ a (K (M a)), inspect the two states. In the first three cases a wrapped state returns a numeral and a numeral returns a wrapped state. In the fourth, K X returns X directly and X returns K (M X). The third also admits seed I, sending it to K M. The constant update a ↦ K (a a M) sends I to K M and K X to K (X M). The final M always gives a numeral.
* **Three shells.** The updates a ↦ a a (K a) and a ↦ a M (K a) cycle M, K M, K² M. At input five the count 5⁵ is two modulo three. The final M leaves K M, a nonnumeral. Starting instead from I with a ↦ a (K² a) cycles I, K² I, K I. The count n² is zero or one modulo three and a trailing M gives M or Z. The count nⁿ at five gives I after the trailing M.
* **Erasure.** Contracting closed redexes in four accepted programs gives I, even though a discarded argument may itself diverge. The remaining arithmetic acceptances use [index extraction](29-indices.md), sometimes beginning at input one.

See the [two head-divergence proofs](36-divergence.md) and [the self-application growth theorem](36-loops.md). [Note 37](37-stacks.md) covers the list, left-stack, odd-power and trailing-argument cases. These are mathematical proofs with executable recognizers. They have not been formalized in a proof assistant.

## Replay on goblin

Run `python3 extend.py 33 34`, then `python3 order34.py`, `python3 browse34.py` and `python3 -m unittest discover` with assertions enabled. The scan stores its temporary per-size ledgers under work/. The input column is a counterexample on negative rows and a proof parameter on positive rows. The compressed strict ledger is the increment over [32 bits](../results/32/programs.csv.gz). Program strings retain leading zeros. The [growth table](../results/34/laws.csv) and [membership file](../results/34/members.csv.gz) concern the always-numerical subset across all sizes through 34. Blank law IDs mark open growth work.
