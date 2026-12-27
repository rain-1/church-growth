# Eight remaining candidates at 42 bits

The two clocks in [the previous comparison](267-record-race.md) produce the same partial function. Following their update rule settled three of the eleven possible challengers to R and seven more strict questions in the saved 43–44-bit lists.

[All ten decisions and proof paths](../results/demand-race.csv) · [Eight surviving candidates](../results/demand-pending.csv) · [Updated lookup](../demand_race.py)

## What changes with one operand?

At $M=C_n=\lambda f x.f^{[n]}x$, start a tower at M. Write a for its previous level and b for the new argument. Test for a literal Church numeral in full β-normal form at every input including zero, without η. The table gives three related update bodies. The old and new input positions are easy to miss in a bit string.

| Update body | Source | Behavior |
|---|---|---|
| $b\,a\,b\,a$ | 42.338 and 42.342 | Identical answers at 0, 1, 2. Weak-head divergence everywhere thereafter. |
| $b\,(b\,a)\,b\,a$ | 42.332 | Numerical at every odd input and at 0, 2, 4. Weak-head divergence at every even input from 6. |
| $b\,a\,M\,a$ | 44.1963 | Normalizes everywhere. The first nonnumerical answer is at 5. |

The programs also use different clocks. [The height theorem](271-clock.md) separates clock length from the update for the first two families. In particular at the **same odd input and the same height** from three onward, the first update diverges and the second returns a numeral after the two final M operands. An infinite branch of row 332 beats every primitive recursive function along the odd inputs. In contrast the first two sources have only three numerical answers, with a [last index above $F_6(2)$](272-last-value.md).

For the third update, the constant middle operand prevents multiplication of two unknown exponents in the application table. [The shape checker](273-operand.md) can then follow all the calls needed at height 3,125. The result has a normal form with only one initial binder.

## What was automated?

The [demand prover](270-power-demand.md) finds five of the ten rejections directly, three at 42 bits and two at 44. It proves terminating subcalculations and looks for cycles among **required** unfinished calls. This also handles two different identity probes. [The colour calculation](../power_colours.py) discovers and verifies the all-height odd table for row 332. The full phase diagram, growth analysis and the all-input argument for the last update are mathematical proofs in the linked notes.

Four further rejections are transfers of [two earlier divergence proofs](268-record-divergence.md). Row 43.99 reaches the growing sequence of power demands at input two. Rows 43.183, 43.186 and 44.391 share the coupled builder calculation at four. The checker verifies a common forward β reduct and the finite offset induction where required. We do not claim these transfer witnesses are minimal.

## Accounting and replay

| Exact bits | Strict yes | Strict no | Open | Newly settled |
|---|---:|---:|---:|---:|
| 42 | 48,788,821 | 403,785,622 | 25 | 3 |
| 43 | 89,014,048 | 751,900,186 | 485 | 3 |
| 44 | 165,096,759 | 1,408,233,824 | 1,169 | 4 |

The prior [42-bit audit](267-record-race.md) already excluded 17 of the remaining 25 by conditional bounds. The unresolved comparisons are **56, 140, 177, 321, 323, 345, 349 and 352**. This gives no new whole-size growth claim at 43 or 44 bits.

We reused saved frontiers, with rank and source checks through the prior rounds. The published historical tables are unchanged. The new CSV contains only new decisions. The default 39–44-bit lookup trusts the recorded single-source operand result. The full audit compiles and executes its C++17 checker, and replays all five cyclic proofs.

```sh
python3 demand_race.py
python3 demand_race.py --lookup 000101010110011000000101011011010110101010
python3 demand_race.py --csv | cmp - results/demand-race.csv
python3 demand_race.py --pending | cmp - results/demand-pending.csv
python3 -m unittest test_power_demand test_round5_42 test_record_race
```

Run from the repository root with Python and a C++17 compiler. The computations ran on kbld.uk. This is a computer-assisted research result with handwritten arguments, without Lean verification.
