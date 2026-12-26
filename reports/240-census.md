# A second pass at 42 bits. What survives seven application provers?

**120 of the 214 remaining sources decided.** We proved 101 always return Church numerals and found 19 counterexamples. That leaves **94 strict questions open** at 42 bits. The [new ledger](../results/strict42-next.csv) includes every incoming source, all matching methods and the witnesses. It extends [the earlier ledger](../results/strict42.csv) without changing its results.

For each closed program P, supply the Church numeral $C_n=\lambda f x.f^{[n]}x$ at every natural n, including zero. The test asks whether the full β-normal form of $P C_n$ is always literally some $C_k$, up to α-renaming. No η rule. A single failure suffices for a negative verdict. This distinction matters here. All 19 new negative results at 42 bits concern output shape. Eighteen witnesses are at three. The exception is [row 98, with first failure at ten](232-diagonal.md). Three of the nineteen have [exact numerical domain 0, 1, 2](234-obstruction.md) despite normalizing everywhere.

## The strict census

| Bits | Incoming | New yes | New no | Open now | All yes at size | All no at size |
|---:|---:|---:|---:|---:|---:|---:|
| 42 | 214 | 101 | 19 | 94 | 48,788,764 | 403,785,610 |
| 43 | 623 | 79 | 5 | 539 | 89,014,027 | 751,900,153 |
| 44 | 1,503 | 188 | 3 | 1,312 | 165,096,658 | 1,408,233,782 |

The three 42-bit totals sum to 452,574,468. Of the 214, 138 had a conditional growth bound already. That subgroup supplied 74 positive results and 13 negative results. Of the 76 without such a bound we settled 27 positively and six negatively. Across both passes, 300 of the [394 starting questions](228-census42.md) are settled. The complete strict census still ends at 41 bits. This pass makes no new claim about the order of growth rates.

## Which ideas travel?

Each cell gives **all successes / exclusive successes** for that method on the corresponding incoming set. Exclusive means no other module in this pass got the same case. When several rules inside one module apply only its first proof is recorded.

| Proof method | 42 bits | 43 bits | 44 bits |
|---|---:|---:|---:|
| [Number of operands remaining](236-supply.md) | 36 / 34 | 8 / 8 | 40 / 40 |
| [Rank of composition words and stack rules](234-obstruction.md) | 36 / 11 | 14 / 6 | 19 / 7 |
| [Delayed operands and cyclic stacks](233-flow.md) | 35 / 6 | 37 / 27 | 100 / 74 |
| [Self-application and bounded suffixes](232-diagonal.md) | 30 / 10 | 14 / 5 | 31 / 7 |
| [Odd powers and exact height](237-odd.md) | 15 / 15 | 5 / 5 | 2 / 2 |
| [Closed columns of the application table](238-columns.md) | 8 / 8 | 4 / 4 | 1 / 1 |
| [Correlated choices under duplication](235-correlated.md) | 5 / 5 | 18 / 18 | 33 / 33 |

At 42 bits 89 sources matched one module, 17 matched two and 14 matched three. Every module contributes exclusive results. Counting only first hits would obscure the strength of the delayed-operand method at the larger sizes. Conversely the small correlated interpreter has **no overlap** with the other six here. The larger sizes are transfer checks on already available data, without any claim of a blind statistical benchmark.

One common calculation emerged. Unwind an iterator just far enough to identify its next operands. Attach a height to a whole family of values. Then ask what application does to that height. Upper bounds suffice for some positive proofs. [Composition words](234-obstruction.md) give an **equality** $d(A B)=\max(d(A)-1,d(B))$, with exactly d identity operands needed to reach a numeral. [Reversal towers](237-odd.md) require a different law. On the [first remaining source](239-feedback.md) even the parity of the height has a closed application rule. Preserving which arguments are copies of one another is a separate improvement that can sit above these methods.

## Where the frontier begins

Rows are one-based in [the original frontier](../results/42/frontier.csv). Ranks are zero-based among all closed sources of exactly that bit length.

| Row | Rank | BLC |
|---:|---:|---|
| 38 | 307089819 | `000100010110110100000010110110010111010110` |
| 56 | 312395961 | `000101100001011010100001110000101101110110` |
| 61 | 313755907 | `000100010110110011010000001011001101110110` |
| 64 | 314028502 | `000101100001100111010000111001011011000110` |
| 76 | 320315718 | `000100010101011010110101000000101101110110` |

[Row 38](239-feedback.md) is proved to normalize at every input and to return a numeral through 1,024. It stays open because strict numericality requires a proof for every input. An inconclusive search gives no negative verdict.

## Reproduce

From the repository root, run

```sh
python3 census42_next.py --transfer
python3 census42_next.py --lookup 000101011000000110011001101100011000011010
python3 census42_next.py --archive --replay --transfer --csv > /tmp/strict42-replay.csv
cmp /tmp/strict42-replay.csv results/strict42-next.csv
python3 -m unittest discover -p 'test_*42*.py'
python3 feedback42.py --limit 1024
```

The [driver](../census42_next.py) joins the sources by program and checks ranks and the previous overlay. The replay option reruns the earlier strict overlays. The archive option scans the packed ledger for **42 bits**, checking its histogram and the 399 original exceptions. Both checks passed and the full replay matched the saved file byte for byte. The `matches` field separates independent methods by `|` and encodes each as `module/rule/input`. The primary method follows a fixed order. A conflict aborts the run.

Running all seven methods over the earlier decisions gave 111 agreements with no contradictory verdicts. For new positive results a separate 4,096-budget graph evaluation at inputs zero through four returned 381, 275 and 667 literal numerals at 42, 43 and 44 bits respectively. The other 517 checks exhausted the budget, as did all 27 new negative witnesses. This is a consistency check only. The mathematical arguments in the linked reports justify the unbounded claims. They are handwritten proofs with executable checkers, without proof-assistant verification.
