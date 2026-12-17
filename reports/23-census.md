# All domains through 29 bits

For every closed BLC term F of at most 29 bits we classify the set of n ≥ 0 where F Cₙ has a full β-normal form. Cₙ = λf x.fⁿ x. Neither input size nor application overhead is charged to the program. Distinct syntax trees count separately, even when they define the same function. Scores use unshared BLC bits without η.

| Domain | Exactly 29 bits | Through 29 bits |
|---|---:|---:|
| All inputs | 156,016 | 352,805 |
| Empty | 265 | 663 |
| {0} | 63 | 115 |
| {0,1} | 15 | 36 |
| {0,1,2} | 1 | 4 |
| Total programs counted | 156,360 | 353,623 |

These counts follow from exhaustive enumeration and the certificates described below. Every domain is an initial segment or all inputs. Thus recovery after any failure needs at least 30 bits. The [31-bit recovery and 33-bit internal gap](08-gaps.md) give upper bounds of 31 and 33 respectively. A recovery after failure at zero need not be an internal gap.

## A fourth first-failure champion

The unique new tie is `00010110000110000110100000110`. It starts at K = λx y.x and applies x ↦ x δ once per input unit, where δ x = x x. The states are K, K δ, δ, δ δ. K δ is λy.δ and the next application exposes δ. The first three scores are 7, 10 and 8. Thereafter the endless head loop δ δ has only more arguments pending. The [failure ledger](../results/failures.csv) records all four ties through 29 bits.

## Evidence

The [historical 103](../results/exploratory/scan29.csv) had incomplete domain proofs at the previous revision. [Replay](../results/proofs29.csv) now gives 28 total, 46 nowhere defined, 15 first failing at one and 14 first failing at two. The new tie at three already fell to the earlier projection rule.

* [Six arrangements](19-ranks.md) and [unused binder counters](21-layers.md) give the positive inductions. Totality also requires an independent zero check.
* [Persistence](20-persistence.md) and [returning arguments](22-returns.md) prove the negative tails. Each preceding input must normalize.
* [first_failure.py](../first_failure.py) checks distinct canonical closed encodings against the total count from the BLC recurrence, replays the positive policy or exact cutoff and checks the finite prefixes. A missing sampled size is compatible with proved totality. No timeout counts as a failure.

## Transfer to 30 bits

Freeze the rules and compare the [old 273](../results/exploratory/scan30.csv) with the [remaining 151](../results/frontier30.csv). The [122 new proofs](../results/transfer30.csv) give 19 empty domains and 103 nonempty finite domains. This measures reuse on the next size. The search is incomplete at 30 bits, and does not settle whether a gap exists there.

## Reproduce on goblin

    python3 atlas.py --bits 29 --jobs 6
    python3 study.py
    python3 first_failure.py
    python3 replay27.py results/exploratory/scan29.csv
    python3 frontier.py 29
    python3 frontier.py 30
    python3 -m unittest

The 29-bit frontier prints only the header. The transfer test compares the exact set difference at 30 bits and replays each certificate. Parallel enumeration preserves generator order. This is Python verification with accompanying mathematical proofs. There is no independently formalized Lean kernel here.
