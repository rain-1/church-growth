# The ninth pass

[Round 9](../round9.py) applies the [same rules](103-wide-mod.md) to the next 4,033 remaining expressions, all inside the 44-bit slice. It resolves **177** of them (136 numerical, 41 rejections), dropping the 44-bit frontier from 5,376 to **5,199** open programs. Combined with [rounds 7 and 8](104-round8.md), the sweep has resolved **2,730 expressions**, leaving **8,331**, of which 163 are the hard 41-bit spines.

## Reproduce and check

Same chunked remote search as [note 104](104-round8.md); partial CSVs merged by reduct. Run `python3 round9.py` to replay all 4,033 rows of [the ledger](../results/round9.csv), and `python3 -m unittest test_round9` for the controls. Two rows whose proofs depended on the remote Python build were left open after local re-verification. The remaining 44-bit block (5,199 programs) is still the largest; the 163 41-bit spines need a growing-tower induction rather than cycle folding.
