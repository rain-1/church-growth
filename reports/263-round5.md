# Fifth round at 42 bits

**13 of the remaining 46 programs decided.** We proved ten universally numerical and found three counterexamples. This settles 361 of the [original 394](228-census42.md) strict questions. The same three procedures settled 34 more at 43–44 bits.

Strict numericality requires a literal Church numeral as the full β-normal form on every Church input from zero onward, up to renaming and without η. All three new negatives at 42 bits have **full normal forms on every input**. Their failures concern output shape. The growth ordering is unchanged. Strict numericality is complete through 41 bits.

| Bits | Incoming | New yes | New no | Open now | All yes | All no |
|---:|---:|---:|---:|---:|---:|---:|
| 42 | 46 | 10 | 3 | 33 | 48,788,819 | 403,785,616 |
| 43 | 494 | 6 | 0 | 488 | 89,014,048 | 751,900,183 |
| 44 | 1,201 | 19 | 9 | 1,173 | 165,096,759 | 1,408,233,820 |

## What worked?

| Method | 42 bits | 43 bits | 44 bits |
|---|---:|---:|---:|
| [Moving pairs with a checked dependency graph](262-levels.md) | 2 | 5 | 27 |
| [Finite relations on height residues](259-colours.md) | 2 | 0 | 0 |
| [Numerical restarts](260-restarts.md) and [long powers](261-long.md) | 9 | 1 | 1 |

All three methods ran independently. Every hit in this round was exclusive. These are additional decisions on already filtered sets. The figures measure reach on those specific holdouts.

The most portable method verifies a whole system of simultaneous equations between moving heights. Row 200 used 132 such equations. The method had difficulty when relative height differences grew without bound. For rows 108 and 266 the finite relation prover could instead forget exact height, track four colours at even inputs and use an odd diagonal lemma.

| 42-bit rows | Result and reason |
|---|---|
| 108, 266 | Yes. A four-colour table controls the effect of a constant argument. |
| 124 | Yes. After building a tower, each further odd-input update removes exactly one level. |
| 126, 128 | No. First failure at three, then every larger odd input. Each premature return to a numeral starts another tower. |
| 127, 130 | Yes. Long powers erase an argument or leave a power exactly one level below the operator. |
| 161, 240 | Yes. At odd inputs these updates cycle through heights zero, one and two. |
| 200 | Yes. An iterated builder in argument position reduces to a neighbouring pair. |
| 210, 399 | Yes. Both simplify to the same repeated word of appends. |
| 310 | No. First failure at seven, then every sixth input. The output has one extra binder. |

The [ledger](../results/strict42-round5.csv) contains all 1,741 programs left [after round four](258-round4.md). The earliest open 42-bit rows remain 38, 56, 61, 76, 96 and 97 in [source order](../results/42/frontier.csv). In particular the [neighbour problem](247-barriers.md) remains open.

## Checks

All 89 tests in the 42-bit suite passed. Replaying all passes reproduced the ledger byte for byte. Testing the procedures on previous decisions gave 30 agreements with no conflicts. At inputs zero through six the graph reader with budget 4,096 returned 103 numerals on the 35 new positives and exhausted its budget 142 times. The [residue evaluator](256-residue.md) at modulus 60 and budget 30,000 checked 164 numerical answers out of 175 at inputs two through six. It exhausted its budget or declined the calculation on the other eleven.

At the 12 negative witnesses neither evaluator produced an answer within these limits. The arguments above supply the evidence there. These are handwritten proofs with executable sufficient tests. There is no Lean verification of this pass.

```sh
python3 census42_round5.py --transfer
python3 census42_round5.py --lookup 000101010101101000000101101100011000101010
python3 census42_round5.py --replay --transfer --csv > /tmp/round5.csv
cmp /tmp/round5.csv results/strict42-round5.csv
python3 -m unittest discover -p 'test_*42*.py'
```
