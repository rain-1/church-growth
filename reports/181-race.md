# Which old holdouts can still win?

[The stronger 45-bit witness](173-quadratic.md) leaves a finite question at 41–44 bits. Can a shorter strict program already beat $F_{\omega^\omega}(n)$ at matching inputs? The [58-bit third tower](174-third.md) gives another reason to study the same sources.

We require a literal Church numeral $C_k=\lambda f x.f^k x$ in full β-normal form at every $C_n$ starting at zero, with no η rule. Compare the running maximum of k, or equivalently the maximum of $5k+6$ against the reference size in bits. Each new positive proof below places the index below some fixed $F_{\omega^j}$ eventually. A single failure at any input excludes the source from both strict competitions. A conditional bound only assumes a numeral is returned. It gives no universal numericality verdict.

## A read-only second pass

The [overlay](../results/race41.csv) has one line for every **original source** in the [41](../results/41/frontier.csv), [42](../results/42/frontier.csv), [43](../results/43/frontier.csv) and [44](../results/44/frontier.csv) frontiers after round 19. Some have the same reduct. We retain all their bit strings and ranks so two people can compare results even if they simplify differently.

| Bits | Original | Strict yes with bound | Strict no | Conditional bound | Growth unresolved here |
|---:|---:|---:|---:|---:|---:|
| 41 | 20 | 4 | 2 | 4 | 10 |
| 42 | 399 | 1 | 1 | 213 | 184 |
| 43 | 924 | 0 | 1 | 485 | 438 |
| 44 | 2,212 | 0 | 3 | 1,193 | 1,016 |
| Total | 3,555 | 5 | 7 | 1,895 | 1,648 |

Thus **1,907** of these previously open sources can be set aside for both growth races. The remaining **strict numericality** question covers 3,543 of them, including 14 at 41 bits. This is a different count because a bound on a numerical output can be much easier than establishing that the output is always numerical. For example, on a positive result one can repeatedly apply a height block to the input numeral until the height vanishes. The resulting index bounds the original one even though this procedure would be a poor way to identify the original number of binders.

**Scope.** These numbers cover the previously unresolved numericality frontiers only. The far larger population of already numerical programs needs its own growth audit. Neither the 1,648 nor the ten at 41 bits is an exhaustive list of potential winners among all programs. The [earlier lower bound](172-minimum.md) still gives 41 bits as the floor for each race, relative to the earlier census.

## The ten new 41-bit exclusions

| Zero-based rank | Reason |
|---:|---|
| 170847530 | [A parity induction at height 65,536](176-parity.md) gives the wrong shape at two. |
| 208255933 | [A tower seeded by its own builder](180-builder.md) is numerical on every input. |
| 221763933 | [A duplicate of one block application](179-clocks.md) has a conditional height bound. |
| 221778995 | [A square of zeros](179-clocks.md) gives the constant zero. |
| 221780940 | [An internal β contraction reveals a clock of length 3n](179-clocks.md). |
| 221789483 | [An alternating observation](178-diagonals.md) gives n on odd inputs and zero on even ones. |
| 221828519 and 221830900 | [The word interpreter](169-words.md) bounds both without deciding literal shape. |
| 221834218 | [A demanded copy of the exact starting call](178-diagonals.md) forces weak-head divergence at every input from two. |
| 221838418 | [A pairwise identity for constant arguments](178-diagonals.md) gives $n^{u_{n^n}}$ with $u_0=n,\ u_{i+1}=u_i^{u_i}$ for positive n. |

[The dispatcher](../race41.py) compares forward β reducts of the source and the actual theorem patterns. It tries a second reduction order, simplifying both children before contracting the outer application. This matters when an outer self-application would duplicate a redex and bury an easy iteration. It also recovers the length of a repeated body without a fixed count. The other rules are the word and [block](170-blocks.md) tests, the [structural arguments](171-races.md) and their shared growing-power counterexample at three. The narrow η route is used only for a conditional bound. Full β confluence justifies the common-reduct transfers. The code dispatches to hand proofs and does not check the inductions themselves.

## Which types did the old proofs actually use?

In [the arrow prover](../arrows41.py), `max_order=1` permits P, the numerical routines, as an extra iteration invariant. Order two adds T, transformations of P. Order three adds endomorphisms of T and is the unchanged default. The other rules, including the right-base block class, can operate at all three settings. This limits the available invariant tags, without imposing a type order on every subexpression of an untyped program.

We repeated proof search on the 16 entries labeled `right` or `arrow` in the [41-bit proof archive](../results/41/proofs.csv.gz), allowing the right-base rule and a second attempt splitting input parity. All 15 right-base cases passed already with P. The sole arrow case at rank 212276627 failed at that setting and passed with T. It is precisely [the shifted 41-bit diagonal](167-landmarks.md). This is a measurement of one search procedure and budget. It does not show that the underlying proof requires any minimum type order. [The transformer budget theorem](177-budget.md) explains why the sort of state carried by a loop is useful when seeking an ordinal bound.

## Replay

```sh
python3 race41.py
python3 race41.py --csv | cmp - results/race41.csv
python3 -m unittest test_race41 test_omega_ladder test_product_clock
```

The tests reconstruct all source ranks and decisions, check the arrow experiment and run finite β checks on the short observations. Research computations for this pass ran on kbld.uk. This is an exploratory overlay. The original published census streams and frontier files have not been rewritten.
