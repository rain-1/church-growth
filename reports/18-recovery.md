# Eight more recoveries and a self-application that returns its own code

For closed F we use full β-normalization of F Cₙ without η and count unshared BLC bits. A recovery means an undefined input followed by a defined one. An internal gap also has a defined input before the failure.

## A switch hidden inside self-application

The 32-bit program `00010001101000010101101101000110` returns δ A on input n, where

    δ x = x x
    K x y = x
    A x = x Cₙ x (K x).

It diverges at zero. For **every positive input** its normal form is K A, of size 25+5n. It returns the very function used in its self-application with one extra unused binder.

Indeed A A reduces to A Cₙ A (K A). Now A Cₙ gives Cₙ Cₙ Cₙ (K Cₙ). At positive n the first three numerals combine to a positive numeral by exponentiation. Iterating the constant function K Cₙ a positive number of times returns K Cₙ. The remaining expression (K Cₙ) A (K A) reduces to Cₙ (K A) and then K A. Expanding K x as λy.x, the variable-headed body of A has no redexes. The two outer lambdas, three application nodes, two x leaves, K x and Cₙ cost 4+6+4+5+(5n+6) bits.

At zero C₀ C₀ reduces to I and A C₀ reduces to I. So A A reaches A (K A). In turn

    A (K A) → (K A) C₀ (K A) (K (K A)) →* A (K A) (K (K A)).

This is an endless head reduction with a growing stack. The direct reductions of A C₀ above can be done at the head.

## A general positive-input simplification

For n positive, Cₙ (K X) Y reduces to X in any surrounding context. Only the outermost constant application matters. X can depend on the input and on surrounding binders. [recoveries.py](../recoveries.py) removes the unused binder with a de Bruijn index adjustment and runs the positive-input prover on the resulting program. Zero must be tested on the original. No inference from a positive reduct is used at zero.

Two 31-bit instances take B = Cₙ (K Cₙ) δ. At zero B gives δ, and at positive n it gives Cₙ.

| BLC | Result expression | Positive score |
|---|---|---|
| 0001000110100101100011000011010 | δ B | 5 n^n + 6 |
| 0001010110001100001101000011010 | B δ | 4 · 2^n |

Both give δ δ at zero. The second size follows by expanding the complete binary tree in [note 11](11-delayed-input.md).

## Exploratory scan

The [saved frontiers](../results/exploratory) contain the following numbers of rows before the extra recovery check.

| Bits | Rows | Observed recoveries | Observed internal gaps |
|---:|---:|---:|---:|
| 29 | 103 | 0 | 0 |
| 30 | 273 | 0 | 0 |
| 31 | 664 | 2 | 0 |
| 32 | 1,480 | 6 | 0 |

These are filtered frontiers. They exclude programs covered by the domain checks in frontier.py, including the earlier [31-bit example](08-gaps.md). The scan looks at inputs 0 through 5 with a budget of 450. Only a certified D followed by a measured size counts. For all eight rows the checker reproduces divergence at zero and proves normalization on arbitrary positive inputs. Seven simplify by the new switch rule. For the self-application above the existing positive prover already succeeds.

To reproduce on goblin run

    for n in 29 30 31 32; do python3 frontier.py "$n" > "results/exploratory/scan$n.csv"; done
    python3 recoveries.py
    python3 -m unittest test_words

The absence of a measured internal gap here does not exclude one on a missing or later input. Only the [exhaustive domain proofs through 28](17-binders.md) give a lower bound. The smallest recovery lies in 29–31 bits and the smallest internal gap in 29–33 bits.
