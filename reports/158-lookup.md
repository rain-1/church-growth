# Let a closed-term proof answer a question about a function

[Round 18](../results/round18.csv) rejects **665 more programs** using the closed-term index from [Lambweh](https://github.com/rain-1/lambweh/blob/master/reports/76-lookup.md). The 641 separate proofs use only the closed part of that database. Church verdicts and local contributions are disabled during replay.

For example, the 44-bit function

    00010110000110100001110011000011100111000110

itself normalizes. At input one the checker isolates this required full-normalization problem

    010001101000000101110000111100111100011010

The latter **halts at weak head** but has no full normal form. Testing only for a head loop would miss this witness. In fact 37 of the 117 full queries in the ledger return a lambda at weak head.

## Transfer lemma

Let F be closed and n a natural number. The question is whether every F Cₙ has full β-normal form literally equal to a Church numeral, without η. Run a finite sequence of β-contractions on F Cₙ. To refute universal numericality it suffices to find a required subproblem by the following rules.

1. For a required full-normalization problem λx.B, open the binder with a rigid variable and require full normalization of B. For a rigid head with arguments, each argument must fully normalize.
2. Free rigid names in such a problem can all be identified. Reclose with one lambda if needed. If the resulting closed problem has no full normal form, the original one has none.
3. At a required application, a **closed operator prefix** must at least reach weak head. Divergence at weak head there suffices. Failure to normalize fully at such a prefix alone does not suffice.

For the first rule use the decomposition of normal order under a lambda and under a variable head. For the second, renaming free variables to one free variable preserves every constructor position and every redex position. Choose fresh bound names. Contraction commutes with the renaming, and a normal form would rename to a normal form. The third follows because trailing arguments cannot be consumed before the operator exposes a lambda. Confluence transfers failure back across the initial finite reductions. This last distinction protects terms such as (λx.I) Ω from an invalid rejection.

[The algorithm](../round18.py) also supports testing F Cₙ I I. Every numeral applied to I and I normalizes to I. A divergent probe would refute numericality without necessarily proving that F Cₙ itself diverges. All 641 published proofs succeeded **without probes**. Thus every rejected program here has an actual missing input in its full-normalization domain. The witness is zero for 647 programs and one for 18. We make no general claim that it is the first.

## Accounting

| Original bits | New rejections | Still open |
|---:|---:|---:|
| [41](../results/41/frontier.csv) | 0 | 31 |
| [42](../results/42/frontier.csv) | 60 | 437 |
| [43](../results/43/frontier.csv) | 181 | 1,035 |
| [44](../results/44/frontier.csv) | 424 | 2,420 |
| Total | 665 | 3,923 |

There are [3,644 distinct open expressions](../results/remaining44.csv). This rule tests only a few inputs and a bounded set of reductions. It gives no evidence for universal numericality after a miss. It also leaves all 31 source programs at 41 bits open.

## Reproduction

Keep Lambweh in `../lambweh` or set the `LAMBWEH` environment variable to its checkout. Run `python3 round18.py` and `python3 -m unittest test_round18`. The closed file used here has SHA-256 `45d0397fc882eb6403e465370fefcbc4d41e3b9a4f8585833ec3b478ef02dea1`. Its underlying assessments include mathematical arguments checked by programs and external proof exchange. This replay relies on those results. It does not rerun their entire census.

The parameters record a source, a probe bit and the required closed term. Both programs are binary integers prefixed with a sentinel 1 to preserve zeros. Replay checks source simplification, regenerates the demanded goals and checks the appropriate verdict on the exact key. Across all 3,109,043,653 positions at 41–44 bits only the expected 665 previously open positions changed. The 93 tests in `python3 -m unittest test_census44 test_round{5..18}` passed.
