# Fourth round at 42 bits

**22 of 68 decided, leaving 46.** Of the [original 394 questions](228-census42.md) we have now answered 348. The same six procedures decided another 81 programs at 43 and 44 bits. Strict numericality is complete through 41 bits. Row 38 [normalizes everywhere](239-feedback.md) and its numericality remains open.

Strict means that for every natural n, starting at zero, applying the closed program to $C_n=\lambda f x.f^{[n]}x$ gives a literal Church numeral as its full β-normal form up to α-renaming, without η. A single input with no such result suffices for a negative. This round's negatives are shape obstructions. They do not establish divergence. The growth rankings are unchanged.

| Bits | Incoming | New yes | New no | Open now | All yes | All no |
|---:|---:|---:|---:|---:|---:|---:|
| 42 | 68 | 21 | 1 | 46 | 48,788,809 | 403,785,613 |
| 43 | 527 | 3 | 30 | 494 | 89,014,042 | 751,900,183 |
| 44 | 1,249 | 19 | 29 | 1,201 | 165,096,740 | 1,408,233,811 |

The [ledger](../results/strict42-round4.csv) includes every program still open [after round three](251-round3.md), its exact BLC source, rank, decision, witness when applicable and all matching rules. The first six remaining 42-bit rows are 38, 56, 61, 76, 96 and 97 in [source order](../results/42/frontier.csv).

## Which arguments travel?

Each cell gives **all hits / exclusive hits**. All methods ran independently. Exclusivity is relative to the six methods on this incoming set. These are selected holdouts from earlier passes, so the numbers measure additional reach on these frontiers.

| Proof method | 42 bits | 43 bits | 44 bits |
|---|---:|---:|---:|
| [Descent through a tower of operands](253-descent.md) | 8 / 8 | 2 / 2 | 10 / 10 |
| [Pairing powers on opposite sides](252-pairing.md) | 5 / 4 | 1 / 1 | 7 / 5 |
| [Finite collapse of a stack](254-collapse.md) | 4 / 4 | 0 / 0 | 0 / 0 |
| [Inference of depth-preserving maps](255-maps.md) | 3 / 2 | 0 / 0 | 0 / 0 |
| [A constant that lowers height](257-constant.md) | 2 / 2 | 0 / 0 | 0 / 0 |
| [Residue clocks and fresh variables](256-residue.md) | 2 / 0 | 30 / 30 | 33 / 31 |

The last row is a warning about pruning a portfolio after testing it at a single size. At 42 bits both answers were redundant. At 43–44 bits removing that method would lose **61 of 81** decisions. It can discard an enormous numeral's index while retaining enough information to detect a wrong binder or a malformed body. Seven programs have their first failure at seven or eight and recover on the very next input. The [gap table](256-residue.md) distinguishes first failures from witnesses that may have earlier exceptions.

Two highlights among the positive proofs are a bound that goes from unbounded to 9, 8, 1 and finally 0 in five levels, and a pair of different self-applications that reduce to exactly the same iteration scheme. The lone negative at 42 bits is [row 314](252-pairing.md). It succeeds at zero, one and every even input. Moving the duplication to the other operand gives row 316, numerical everywhere.

## Checks and limitations

The [driver](../census42_round4.py) checks the preceding ledger before applying this pass. A full replay reproduced the saved CSV byte for byte. All 80 tests in the 42-bit suite passed. Applying the new procedures to decisions in the three earlier passes gave 51 agreements (36 positive, 15 negative) and no conflicts.

For the 43 new positives the independent graph reader with budget 4,096 returned 121 numerals and exhausted its budget 180 times on inputs zero through six. At the 60 saved negative witnesses it saw seven failures and exhausted its budget 53 times. A further check with the residue evaluator on simplified sources at modulus 60 and budget 30,000 saw 12 short results and 47 malformed bodies. Row 820 at 43 bits remained inconclusive there and relies on the pairing proof. This latter check shares code with one method. A timeout counts as no evidence either way. These are handwritten mathematical arguments with executable sufficient tests, without proof-assistant verification.

```sh
python3 census42_round4.py --transfer
python3 census42_round4.py --lookup 000101010110000000010111001110111010101010
python3 census42_round4.py --replay --transfer --csv > /tmp/round4.csv
cmp /tmp/round4.csv results/strict42-round4.csv
python3 -m unittest discover -p 'test_*42*.py'
```
