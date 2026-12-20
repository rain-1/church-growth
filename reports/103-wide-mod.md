# Wider moduli and exact mid-range scans

The [sixth pass](97-frontier.md) stopped at 41-bit expressions. The seventh pass re-runs the same proof rules over **all** remaining frontier rows, not just the 41-bit slice, and adds two cheap extensions of the shared evaluator. [round7.py](../round7.py) drives the search; [dag41.py](../dag41.py) is [dag38.py](../dag38.py) with a wider choice of modulus.

Use full β-normalization without η, M=Cₙ. In `classify(f, n, cap, mod, budget, mode)` the iteration counts are packed as `cap+(k−cap) mod mod`, and a detected cycle of period p may only be folded when `p` divides `mod` (`iterate` in [dag38.py](../dag38.py)). The original code only allowed mod ∈ {2,6,12}, so loops of period 5, 8, 10, … were reported unknown even when a short cycle existed.

## The new rules

* **wide-mod** (`dag41.py`, mod ∈ {24,60,120,840}): the same cycle folding, now accepting periods that divide the wider modulus. A positive proof needs `+` on every input in `[cap, cap+mod)` plus the concrete points below `cap`, exactly as in the hybrid rule of [note 102](102-countdown.md).
* **wide-dag / wide-div**: one exact evaluation with a large cap (1000) at each input n=2..9 and a large budget. The capped scans only see inputs below their cap; an exact mid-range evaluation catches failures at inputs 4–9 that every abstract scan missed.
* **deep-demand**: the argument-demand prover of [note 100](100-demands.md) with a larger budget (150,000 steps) and the same probe arguments.

## Limitations

A wider modulus costs one abstract evaluation per residue, so the positive rule is only tried for a few (cap, mod) pairs. The exact mid-range scan is bounded by its budget; exhaustion leaves the case open. All verdicts are strict numericality tests under full β-normalization without η.

## Census update

The pass processed the first 1,713 remaining expressions (all 164 at 41 bits, all 751 at 42 bits, and part of 43 bits) and resolved **674**: 373 always numerical and 301 rejections. By program count the open frontier at 41–44 bits drops from 11,812 to **11,133**:

| Bits | Newly decided | Still open |
|---:|---:|---:|
| [41](../results/41/frontier.csv) | 1 | 448 |
| [42](../results/42/frontier.csv) | 312 | 1,008 |
| [43](../results/43/frontier.csv) | 361 | 2,795 |
| [44](../results/44/frontier.csv) | 5 | 6,882 |

The [10,387 remaining expressions](../results/remaining44.csv) start with 163 at 41 bits. Run `python3 round7.py` to replay the [ledger](../results/round7.csv) (1,713 rows) without timers, and `python3 -m unittest test_round7` for the controls. The search itself was run on a six-core machine in chunks with wall-clock timeouts; verdicts were re-verified locally on Python 3.13, and rows whose proof parameters depended on the Python build were re-solved locally. These checks complement the mathematical arguments and do not provide a formal verification.
