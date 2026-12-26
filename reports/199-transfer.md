# Which proofs travel to longer programs?

A transfer experiment for the [strict census](213-finish41.md). We test **literal** Church output on every Church input from zero, using full β-normalization without η. A refutation can use any single input. All counts here refer to original closed BLC sources, including distinct sources with a common reduct.

## Two different tests

First take the 84 residual strict questions at 39–41 bits. Try [the ε₀ program templates](../epsilon.py) and [the self-application recognizer](../polymorphic.py) independently on each source and on its output from `tier35.simplify`. **Zero matches** for both methods on both representations. This tests those two implemented syntactic recognizers. It says little about what ordinals could be assigned using other proofs.

For the converse experiment, take the nine decision modules in [the dispatcher](../census41_finish.py) and run them on the 3,529 residual strict questions at 42–44 bits from [the previous pass](181-race.md). Give them the original terms, with each rule free to make its own β reductions. No case number or rank goes to a prover. Each applicable rule returns a theorem label. Refusal leaves the question open. We check for disagreement before saving the first decision.

| Bits | Tried | Always numerical | Counterexample | Still open |
|---:|---:|---:|---:|---:|
| 42 | 397 | 3 | 0 | 394 |
| 43 | 923 | 5 | 1 | 917 |
| 44 | 2,209 | 45 | 0 | 2,164 |
| **Total** | **3,529** | **53** | **1** | **3,475** |

The [54 new decisions](../results/strict41-transfer.csv) all come from the 1,891 sources with conditional growth bounds. None comes from the 1,638 that lacked such bounds. This is a retrospective transfer check on known frontiers. We inspected some matches while developing the methods, so this is not a blind estimate of performance for future sizes.

| Theorem family | 42 | 43 | 44 |
|---|---:|---:|---:|
| [Marked heights](191-marked.md) | 3 | 1 | 33 |
| [Descending stacks](188-columns.md) | 0 | 4 | 0 |
| [Descending numerical maps and extra operands](205-odd.md) | 0 | 0 | 10 |
| [Rigid positive height at seven](190-clocks.md) | 0 | 1 | 0 |
| [Reversal with an extra level](194-reversals.md) | 0 | 0 | 1 |
| [Periodic heights](195-clock-colours.md) | 0 | 0 | 1 |

## Two transfers by hand

**An exclusion.** Rank 717931370 at 43 bits is

```text
0001011001011000000110010110111011001101010
λn.n (n (λa b.b (b n a)) (n n)) n
```

Compared with case 39.212 the initial block now starts from $M M$ instead of $M=C_7$. This changes the orbit. Put $X_0=M M$, $X_{i+1}b=b(b M X_i)$. Apply $X_7$ seven times to M. In [the threshold-and-residue notation](190-clocks.md), with large counts coded as $60+(k\bmod60)$, the successive pairs of height and count are

```text
(0,7) → (6,61) → (5,109) → (1,109) → (0,103)
      → (6,109) → (5,109) → (1,109).
```

The seed is numerical and the body still has a rigid argument head. Positive final height therefore implies a normal form with only one leading binder. The intermediate zero at the fourth step would have given the wrong verdict had we stopped there.

**An inclusion.** At 44-bit rank 1441082390 the source is $D(\lambda a b.a\,b\,(a\,b\,(a\,b\,a)))$, with $D x=x x$. This is precisely the three-copy clock from [note 195](195-clock-colours.md). The 41-bit version revealed the same clock after an internal contraction. The proof transfers even though the programs have different lengths and ranks. No numerical evaluation of a tall clock is involved.

## Replay

From the repository root, using the existing archives,

```sh
python3 census41_finish.py --templates
python3 census41_finish.py --transfer
python3 census41_finish.py --transfer --csv | diff - results/strict41-transfer.csv
python3 -m unittest test_census41_finish
```

The next frontier starts at 42 bits. The two older decisions brought the original 399 down to 397. Three applications of the marked-height rule leave 394.
