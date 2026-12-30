# Buchholz ordinals for Church Growth

This is a Lake project inside [Church Growth](../README.md). It imports the parent library by relative path. The parent stays independent of Mathlib. The bridge pins Lean and Mathlib v4.37.1.

- [357. The second row is Bachmann–Howard](../reports/357-buchholz.md) explains the ordinal addresses of the six programs.
- [357a. How to round a collapse argument](../reports/357a-rounding.md) proves the notation system has no gaps.
- [358. The smaller notation pays for the comparison](../reports/358-uniform.md) gives a uniform numerical comparison theorem and the explicit threshold for the 61-bit program.
- [359. Bounding the hydra](../reports/359-upper.md), [359a. Two 65-bit programs](../reports/359a-race.md) and [359b. Linear rescaling](../reports/359b-linear.md) separate the mathematical rank construction from the Lean implications of a controlled descent.
- [360. The PA consequence](../reports/360-pa.md) and [360a. The one-unit shift](../reports/360a-shift.md) distinguish the checked comparisons from the external metatheorem about PA.
- [374. The fourth call can use the other normal form's size](../reports/374-fourth.md) proves the 87-bit versus 90-bit comparison unconditionally in Lean and bounds a family of seed-two launches.

[379. A strict bound pays for the odd call](../reports/379-feedback.md) proves the 83-bit versus 82-bit comparison in the parent project. [Submissions](Bridge/Submissions.lean) uses confluence and combines the two comparisons. [Updated replay](../reports/audit379/bridge.txt)

[455. One more round beats a third copy](../reports/455-leap.md) generalizes the tree ranking to arbitrary positive seeds and variable paint ceilings. [Leap](Bridge/Leap.lean) proves four shorter BBλ witnesses and an infinite family of three-bit improvements. [Replay](../reports/455-replay.txt#L266-L335)

[533. Let the operand choose the first branch](../reports/533-branch.md) improves the lower bound to a shift of four. [Branch](Bridge/Branch.lean) proves the numerical and path bounds. [537. How much is one more branch worth?](../reports/537-gap.md) proves an exact threshold for bounded adaptive calculations. [BranchSize](Bridge/BranchSize.lean) controls changing requests and [Reset](Bridge/Reset.lean) proves the threshold without assuming row monotonicity. [AfterFirst](Bridge/AfterFirst.lean) checks the conditional arithmetic of [538](../reports/538-first.md). [Replay](../reports/533-replay.txt)

[541. Counting waiting siblings and copied contexts](../reports/541-compress.md) uses the [index-sensitive comparison](../Church/Pressure.lean) to prove exact cutoffs after two more branch steps, in [SiblingPressure](Bridge/SiblingPressure.lean) and [ContextPressure](Bridge/ContextPressure.lean). [The new physical construction](../reports/544-restart.md) remains below those thresholds. [Replay](../reports/539-replay.txt)

[548. How much depth can a table replace?](../reports/548-width.md) proves the joint constructor threshold for adaptive nested loops in [Width548](Bridge/Width548.lean). [550. Bachmann–Howard at five and a crossover at ten](../reports/550-crossover.md) applies it to the [seven-constructor row](../reports/549-seventh.md). [Crossover](Bridge/Crossover.lean) checks the numerical theorem for arbitrary row lengths, separately from the physical compiler. [Replay](../reports/546-replay.txt)

## Reproduce

From the repository root with the pinned Lean toolchain available, run

~~~sh
cd OrdinalBridge
lake exe cache get Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Cardinal.Ordinal Mathlib.SetTheory.Ordinal.CantorNormalForm
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
~~~

Lake can build dependencies from source. The cache step saves time. To include a second type checker, run `./replay.sh` here after fetching the cache. It repeats the checks and pipes the selected declarations and their dependencies from Lean's `leanexport` to `nanoda_bin` using [the parent configuration](../nanoda.json). That configuration rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.

The [comparison replay](../reports/audit87/comparison.txt) checked 101 axiom lists and passed both leanchecker and Nanoda. Nanoda checked 11,729 declarations including dependencies. The [earlier replay](../reports/audit87/bridge.txt) checked 85 axiom lists and 11,371 declarations before the ranking proof. See the [audit](Audit.lean) and [export list](replay.sh).

## Proof map

| Starting point | What to look for |
|---|---|
| [Hull](Bridge/Hull.lean), [Small](Bridge/Small.lean), [Collapse](Bridge/Collapse.lean) | The actual least omitted ordinal construction including the ω index. `concrete` supplies the laws in [Base](Bridge/Base.lean). |
| [Epsilon](Bridge/Epsilon.lean), [Principal](Bridge/Principal.lean), [Approach](Bridge/Approach.lean) | The gap below the next initial ordinal and the supremum of finite iterations. The parameter k represents positive level k+1. |
| [Meaning](Bridge/Meaning.lean), [Occurrence](Bridge/Occurrence.lean) | Ordinal evaluation, order reflection, addition and inversion through sums. |
| [Support](Bridge/Support.lean), [Round](Bridge/Round.lean), [Pull](Bridge/Pull.lean), [Surj](Bridge/Surj.lean), [Exact](Bridge/Exact.lean) | The concrete `notationIso` and both directions of `exposed_iff`. |
| [Rows](Bridge/Rows.lean), [Endpoint](Bridge/Endpoint.lean) | The ordinal-indexed recursion, cofinality, `comparison`, `record_rows`, `program61_BH` and `records_BH`. |
| [Benchmarks](Bridge/Benchmarks.lean) | `level` for all positive finite levels and simultaneous numerical bounds on the actual λ-programs. |
| [Uniform](Bridge/Uniform.lean), [Dominance](Bridge/Dominance.lean), [Beyond](Bridge/Beyond.lean) | `BH_strict_all`, `beyond61` and the four simultaneous bounds. |
| [Hydra61](Bridge/Hydra61.lean) | `index`, `calls`, `counter` and `hydra` give successor-row bounds on saved applications and all normalizing paths of the 61-bit function. [Replay](../paper/61/README.md) |
| [Control](Bridge/Control.lean), [Race](Bridge/Race.lean) | `ceiling61`, `linear_prefix`, `compare_clocks` and `square_vs_linear` take a rank chain as a hypothesis. `beat_at` checks the power-clock lower bound unconditionally. |
| [Review](Bridge/Review.lean), [Ranking](Bridge/Ranking.lean) | The premise of `compare90` is proved by `rank90`. The joint theorem `review87vs90` checks both literal terms and the strict comparison. |
| [Play](Bridge/Play.lean), [Logical](Bridge/Logical.lean), [Spacer](Bridge/Spacer.lean), [Keeps](Bridge/Keeps.lean) | One raw move becomes a nonempty physical descent with mass growth bounded by the larger of five and the seed. The simulation can ignore extra waiting branches. |
| [RankOps](Bridge/RankOps.lean), [Visible](Bridge/Visible.lean), [Legal](Bridge/Legal.lean), [Descent](Bridge/Descent.lean) | Operations on principal lists, visible maxima, legality, quadratic comparison cost and strict rank descent. |
| [Gap](Bridge/Gap.lean), [ForestBound](Bridge/ForestBound.lean) | `gap_bits` uses the full 90-bit output length as a request. `compare_tree`, `compare181` and `compare_clock` apply the argument to more programs. |
| [Cantor](Bridge/Cantor.lean), [Shift](Bridge/Shift.lean), [Peano](Bridge/Peano.lean) | `first` identifies $B_1$ with $\varepsilon_0$. `shift` translates the iteration and branch conventions. `below_epsilon` gives uniform bounds for all later inputs. |
| [Confluence](Bridge/Confluence.lean), [Length](Bridge/Length.lean), [Speed](Bridge/Speed.lean) | Unique normal forms, the depth bound per contraction and `no_selector` for arbitrary successful traces. |

The conventional name Bachmann–Howard refers to the concrete Buchholz address in [report 357](../reports/357-buchholz.md#what-the-row-names-mean). That report distinguishes the comparison of ordinals from the external identification with the strength of a formal theory. All numerical comparisons here use the project's specific fundamental sequences.
