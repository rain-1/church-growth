# A larger closed index finds 368 more missing inputs

The [50-bit Lambweh reader](https://github.com/rain-1/lambweh/blob/master/reports/142-lookup50.md) lets us take a program from one census, supply an argument, and ask the other census about the resulting computation. [Round 19](../results/round19.csv) found a missing input for **368 programs**, including eleven of the previous 31 holdouts at 41 bits.

| Source bits | Newly rejected | Still open for universal numericality |
|---:|---:|---:|
| [41](../results/41/frontier.csv) | 11 | 20 |
| [42](../results/42/frontier.csv) | 38 | 399 |
| [43](../results/43/frontier.csv) | 111 | 924 |
| [44](../results/44/frontier.csv) | 208 | 2,212 |

The [combined list](../results/remaining44.csv) has 3,297 distinct simplified expressions, down from 3,644. The 347 new proofs cover 368 original sources via β simplification. Among proofs, 151 witnesses are zero and 196 are one. Among sources, 169 fail at the recorded zero and 199 at the recorded one. A witness at one need not be the first failure.

## Input one saves seven bits

The first ledger row concerns the 41-bit function

    01000110100000010111010010110011000111010

Let $I=\lambda z.z$. The Church numeral $C_1=\lambda f z.f\,z$ costs eleven bits. Applying the function to $C_1$ costs 54 bits, including the application. Contracting the η wrapper in $C_1$ gives $I$ and brings the application down to 47 bits.

    01010001101000000101110100101100110001110100010

This program reaches a lambda in ten head contractions, then fails full normalization. The η transfer therefore shows the original application also has no β-normal form. We make no prediction about how many head contractions it takes from that shorter calculation.

## Why the transfer is safe

We ask for full β-normalization without η, with the result literally a Church numeral. A missing full normal form refutes this property regardless of output shape. In the first pass we try inputs zero, one and two on the original function, taking the first four terms of a head trace. On each term and its size-bounded β simplification we apply the [demand rules of round 18](158-lookup.md). We may open a lambda with a rigid variable and require every operand under a rigid head. A closed operator prefix must reach weak head. Merely knowing that such a prefix lacks a full normal form is insufficient.

The second pass allows finite η contraction on each head reduct of the **whole application** before testing demands. The [wrapper lemma](https://github.com/rain-1/lambweh/blob/master/reports/139-eta.md) preserves existence of a β-normal form in both directions. Thus if a required problem fails, the contracted application cannot normalize and neither could the original. The theorem does not preserve literal Church shape. In particular $C_1$ is a numeral and $I$ is not. We use this transformation only to refute full normalization.

The first pass gave 147 proofs and the second 200 more. Every successful lookup was a full-divergence query. Of the 347 targets, 91 reach a lambda, 253 diverge at weak head, and three still have an open weak-head question. No step treats an unknown as a negative result. [The program](../round19.py) uses the frozen closed sweep through Lambweh note 140 with the Church companion, later additions and user overlays disabled. It cannot consult the numericality result being tested.

## Replay

Place both repositories side by side or set `LAMBWEH` to the Lambweh checkout. Build the closed index there once, then run in Church Growth

    (cd ../lambweh && python3 build_lookup50.py)
    python3 round19.py
    python3 -m unittest test_round19 test_census44.Ledger

The ledger parameters encode the source, a zero or one indicating the η pass, and the closed query. A sentinel 1 preserves leading zeros in both integers. The replay checks β simplification back to the recorded expression, reconstructs the demand and repeats the lookup. The publication test checks every representative at its rank. The census test scans the packed status streams and remaining ranks. These checks rely on the prior census and the mathematical transfer argument. The experiment ran on tiamat when goblin was unavailable.
