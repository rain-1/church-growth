# Three programs with the same size and three different answers

On input Cₙ = λf x.fⁿ x, evaluate F Cₙ to full β-normal form, up to renaming, with no η rule. Say the answer is a **numeral** if this form is exactly Cₖ for some k ≥ 0. Identity I is therefore different from C₁. Divergence counts as failure. The score is the unshared BLC length.

Here are three members of [law 139](../results/growth/laws.csv). They all score 5n+6 at every positive input.

| BLC | Program | When is the answer a numeral? |
|---|---|---|
| 0010 | λn.n | Always |
| 00010110001100010 | λn.n (λx.n) I | Every input except zero |
| 000001110000110110 | λn f.n (λx.x f) | Only zero |

The first returns Cₙ. The second returns its seed I at zero and Cₙ after any positive number of constant steps. The third has normal form

    λf z.z f … f      with n arguments

because the step appends one f. Its two binders and head cost six bits. Each argument costs five, exactly the cost of a link in a Church numeral. At every positive input the head is the wrong variable. The first and third programs even agree in size at **every** input. No amount of size sampling can distinguish them.

## The census

The [output ledger](../results/numerals.csv) records every closed program through 29 bits. Rows count syntax trees, including constant programs. The [viewer](../results/growth/index.html) filters the placed members of each size law. Search by program to see the result for an unplaced member too.

| Predicate | Through 29 bits | Exactly 29 bits |
|---|---:|---:|
| Always a numeral | 49,459 | 20,737 |
| Eventually a numeral, with a proved earlier failure | 21,178 | 9,020 |
| Infinitely many failures | 282,671 | 126,427 |
| Earlier failure, tail open | 315 | 176 |
| **Total** | **353,623** | **156,360** |

The first question is decided for **every** program. The eventual question is complete through 24 bits. Its open counts at sizes 25 through 29 are 7, 18, 40, 74 and 176. The third row includes the 818 programs with finite domains. The all-input class has 49,159 placed members spanning just 72 size laws. In 23 of those laws, some other member fails the all-input test. The remaining 300 all-input programs have unplaced growth. The [fastest placed law](26-ackermann.md) passes the all-input test, as does the [tower that keeps dropping to a line](24-strata.md).

## Two distinct uses of a finite exception

For the growth order, admit F whenever there is an N with F Cₙ normalizing for all n ≥ N. Keep the exact domain as separate information. Dominance means a strict inequality at every input from some common threshold onward. Changing finitely many answers, even replacing them by divergence, preserves every comparison. Increase the threshold past the last changed input in either program. This also proves invariance of eventual numeral status. For two eventual numeral programs one may compare their decoded integers directly, since k ↦ 5k+6 is strictly increasing.

By [the domain census](23-census.md), this admission rule adds no programs through 29 bits. It already matters at 31 bits. Replace the I of the middle example by Ω = (λx.x x)(λx.x x). The resulting `0001011000110010001101000011010` diverges at zero and returns Cₙ thereafter. It belongs alongside the identity in law 139. [The one-hole construction](03-domains.md) can even hide an exception arbitrarily far out. An infinite set of holes such as [the alternating example](08-gaps.md) remains outside this order.

[The grouping routine](../strata.py) accepts independently certified cofinite rows, recognizes the 31-bit recovery family in mixed rows, and simplifies positive-input switches before looking for a formula. A cofinite certificate alone supplies no size formula. The current atlas still requires a formula valid from eight. A later exceptional input can require a separate comparison threshold. No example outside the census contributes to these counts.

## How hard can the question be?

Even with a promise that F is total, both numeral predicates are undecidable in general. Fix a machine and input. Encode a configuration by a finite state, current symbol and two lists for the tape to the left and right. Finite case distinctions and list operations give a closed lambda step function. A missing cell reads as blank. Make halted configurations fixed points. Apply Cₙ to the step function and initial configuration to simulate precisely n steps. Select I if the configuration is halted and C₀ otherwise.

This program always normalizes. If the machine never halts, every output is C₀. If it halts, the entire tail is I. Either proposed decision procedure would therefore decide the halting problem. The small census gives a finite testing ground for incomplete provers.

## Reproduction

On goblin run the following from the repository root after generating results/atlas.csv.

    python3 numerals.py
    python3 strata.py
    python3 -m unittest test_numerals test_strata

The ledger columns always and eventually are separate verdicts. Rule and input document the strict test. A rejection gives one witness, which need not be the first. For partial domains see [failures.csv](../results/failures.csv). A successful rule gives the start of the universally proved part, with smaller inputs checked directly. [Note 28](28-exchange.md) explains the proof engine, the two hardest finite counterexamples and the limits of these checks.
