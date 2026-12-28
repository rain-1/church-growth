# Buchholz ordinals for Church Growth

This is a Lake project inside [Church Growth](../README.md). It imports the parent library by relative path. The parent stays independent of Mathlib. The bridge pins Lean and Mathlib v4.37.1.

- [357. The second row is Bachmann–Howard](../reports/357-buchholz.md) explains the ordinal addresses of the six programs.
- [357a. How to round a collapse argument](../reports/357a-rounding.md) proves the notation system has no gaps.
- [358. The smaller notation pays for the comparison](../reports/358-uniform.md) gives a uniform numerical comparison theorem and the explicit threshold for the 61-bit program.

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

The verification run on kbld.uk built the library, checked the axiom lists of 40 declarations and replayed the module with `leanchecker`. Nanoda checked 10,892 declarations with no errors. That count includes dependencies. The [audit](Audit.lean) and [export list](replay.sh) give the public statements checked.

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

The conventional name Bachmann–Howard refers to the concrete Buchholz address in [report 357](../reports/357-buchholz.md#what-the-row-names-mean). That report distinguishes the comparison of ordinals from the external identification with the strength of a formal theory. All numerical comparisons here use the project's specific fundamental sequences.
