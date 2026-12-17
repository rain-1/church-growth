# Every numerical program through 32 bits

[Offline atlas](../results/32/index.html) · [Counts](../results/32/summary.csv) · [All program records, gzip CSV](../results/32/programs.csv.gz) · [Top ten](../results/32/leaders.csv) · [Open domains](../results/32/frontier.csv)

Download the HTML file and open it in a current desktop browser. Its data is embedded. Enter any BLC program through 32 bits to inspect the verdict. The leaderboard concerns the always-numeral class. The pairwise size comparison includes a wider set of output shapes but requires a proved position in that order.

We enumerate closed binary lambda programs by bit length. Only the program counts against the budget. At n ≥ 0 the input is Cₙ = λf x.fⁿ x. We seek a full β-normal form up to renaming, without η. A numerical success requires exactly Cₖ for some k ≥ 0. Distinct programs count separately even if they compute identical functions.

## What is settled

| Length | Programs | Always numerical | Numeral tail after exceptions | Infinitely many failures | Tail open |
|---|---:|---:|---:|---:|---:|
| Through 29 | 353,623 | 49,459 | 21,178 | 282,671 | 315 |
| 30 | 293,840 | 39,244 | 17,009 | 237,242 | 345 |
| 31 | 522,913 | 67,231 | 28,995 | 425,781 | 906 |
| 32 | 978,447 | 127,344 | 53,533 | 795,596 | 1,974 |
| **Through 32** | **2,148,823** | **283,278** | **120,715** | **1,741,290** | **3,540** |

Every strict verdict is decided. A tail open row has a proved failure already. [Six inputs suffice](30-six-inputs.md) gives the sharp finite test and two unusual counterexamples. The **283,278** numerical programs all have symbolic eventual index formulas. The [top ten](31-leaders.md) are strictly ordered above all remaining numerical programs.

| Length | Total | Finite domain | Cofinite with holes | Domain open |
|---|---:|---:|---:|---:|
| Through 29 | 352,805 | 818 | 0 | 0 |
| 30 | 292,776 | 1,001 | 0 | 63 |
| 31 | 521,288 | 1,451 | 5 | 169 |
| 32 | 974,399 | 3,588 | 7 | 453 |
| **Through 32** | **2,141,268** | **6,858** | **12** | **685** |

The domain asks only for full normalization. It can stay open even after a single earlier nonnumerical answer has settled the strict question. The twelve proved cofinite exceptions all fail at zero only. Three produce numerals on every positive input. All twelve take part in the size order. The first recovery could still be at 30 bits. The [685 open domains](../results/32/frontier.csv) prevent inferring the absence of internal gaps.

## Two overlapping views of growth

The [ordered atlas](../results/32/laws.csv) places 2,103,515 programs into 5,975 distinct eventual size laws, 983 strictly separated blocks and 5,676 layers. Use the [definitions and ordering algorithm](24-strata.md) with this edition's IDs. Law 364 crosses law 366 forever. Law 332 has the six-way split. Law 5974 is the former 28-bit numerical champion. The still larger law 5975 adds an unused lambda, which loses numerical status.

Of the numerical programs, 280,994 occur in this ordering, spread across 168 laws. Convert a size s to an index by (s−6)/5. The other 2,284 have [separate exact recurrences](../results/32/indices.csv) from [the new interpreter](29-indices.md). These include nine leaders above the former numerical champion. The first missing pairwise growth classifications still occur at 23 bits. The order of the ten leaders is proved by bounding the remaining expressions directly. There is no claim of a complete ordering of every recurrence or a maximum for the unrestricted output-size problem.

## Reading the certificates

The compressed ledger has one row per closed program in generator order. Keep the program column as a string to preserve leading zeros. Join its law number to laws.csv and the [branch ranks](../results/32/branches.csv). Blank law numbers have no position in that subset. Join unranked numerical rows by program to indices.csv. The [domain supplement](../results/32/domains.csv) covers rows needing additional processing beyond a total baseline with a strict verdict. A finite cutoff k means domain [0,k). A cofinite row lists the excluded inputs.

For always=yes, input gives the start of a proved universal range, with the preceding prefix checked separately. There are 281,829 direct abstract inductions, 1,390 symbolic reductions, 37 residue proofs and 22 structural inductions. For always=no, input is one certified witness and need not be minimal. The counts are 1,702,050 size mismatches, 156,608 shape mismatches, 6,858 finite cutoffs, 13 point divergences, 12 cofinite holes, two [exchange proofs](28-exchange.md), one list parity failure and one three-cycle. The eventually column asks whether every sufficiently large input gives a numeral. Missing information remains open.

## Replay and checks

Run from the repository root on goblin with Python 3.13 and the standard library.

    python3 atlas.py --bits 32 --upto 4 --jobs 8 --output tier32
    python3 census32.py
    python3 leaders.py
    python3 browse32.py
    python3 verify32.py
    python3 -m unittest

The first command produces a baseline. Its mixed label includes individual counterexamples. It is not the final domain classification. The second checks that the BLC enumeration matches the input stream and uses the per-size count recurrence. It then rechecks finite prefixes, attempts stronger domain proofs, proves numerical status, groups the known size laws and extracts remaining indices. Intermediate per-size files stay in tier32. The optional `--reuse` on the second command assumes those files match the current baseline and prover.

On goblin a second build from the same baseline reproduced the entire results/32 folder byte for byte. All 52 tests passed. The separate concrete checks gave the following counts.

| Check | Matches | Evaluator limit | Arithmetic limit |
|---|---:|---:|---:|
| Numerical shape at 0–4 for all accepted programs | 1,353,823 | 62,567 | 0 |
| Ordered programs of sizes 30–32 at n=8 | 1,594,122 | 121,126 | 40,156 |
| Additional generated recurrences at 2–4 | 454 | 891 | 5,387 |

There were no measured discrepancies. These checks exercise the implementation. They cannot prove universal statements by sampling. The result depends on the Python checkers, the corresponding mathematical arguments and the correctness of their implementation. There is no Lean verification.
