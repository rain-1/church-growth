# The eighth pass continues the sweep

[Round 8](../round8.py) applies the [same rules](103-wide-mod.md) to the next 5,510 remaining expressions — the rest of 43 bits and part of 44 bits — on a six-core machine in timed chunks. It resolves **1,879** of them: 1,144 always numerical and 735 rejections. By program count the 43-bit frontier drops from 2,795 to **2,418** open and the 44-bit frontier from 6,882 to **5,376**.

The distribution is unchanged: `observations` (1,086) and the demand rules dominate the positive and negative sides, with `wide-dag` mid-range rejections (14) still picking up isolated cases. Combined with [round 7](103-wide-mod.md), the sweep has resolved **2,553 of the 10,387 still-open expressions**, leaving **8,508**, of which 163 are at 41 bits.

## Reproduce and check

The search ran on `riverdragon@kbld.uk` as chunked `worker.py` runs over `results/remaining44.csv`, writing partial CSVs that were merged and deduplicated by reduct. Run `python3 round8.py` to replay all 5,510 rows of [the ledger](../results/round8.csv) without timers (verdicts were re-verified locally on Python 3.13; a handful of rows whose proof parameters depended on the Python build were re-solved locally or left open). Run `python3 -m unittest test_round8` for the controls. The 44-bit slice is the largest remaining block (5,376 open programs); the 163 hard 41-bit spines still need a growing-tower induction.
