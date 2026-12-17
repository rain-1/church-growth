# Church Growth

What functions live in tiny binary lambda programs? For a closed program F we study

    s_F(n) = bits of the full beta-normal form of F Cₙ

where Cₙ = λf x.fⁿ x, starting at zero. Only F counts toward the program budget. We count unshared BLC bits with no eta reduction. Outputs can have any shape. If no normal form exists the value is undefined. A failed search leaves the value unknown.

[First results](reports/README.md) · [Census](results/summary.csv) · [All profiles](results/atlas.csv) · [Sample leaders](results/observed.csv) · [Example programs](results/examples.csv)

## Three questions

1. What is the domain? Keep partial functions. A single diverging input refutes totality. Proving mixed behaviour takes a converging input as well.
2. Among total programs of at most b bits, what is the largest output at input n? The [12-bit envelope](reports/02-growth.md) is exact for all n. The larger leaderboard uses only measured scores of proved-total programs and reports missing scores.
3. Which functions eventually dominate others? A sample maximum cannot answer this. The [iteration hierarchy](reports/02-growth.md) gives an infinite strict chain. The [one-hole construction](reports/03-domains.md) shows how far out a failure of totality can hide.

## Exact domains through 28 bits

All 197,263 closed programs through 28 bits have domain proofs. Counts include distinct syntax trees with the same behaviour and programs that ignore their input.

| Verdict | Exactly 28 bits | Through 28 bits |
|---|---:|---:|
| Total | 88,981 | 196,789 |
| Nowhere defined | 238 | 398 |
| Mixed | 51 | 76 |
| Open | 0 | 0 |

The [474 non-total programs](results/failures.csv) first fail at zero (398), one (52), two (21) or three (3). Every domain through 28 bits is an initial segment or all inputs. The smallest internal gap needs 29 to 33 bits. The [33-bit example](reports/08-gaps.md) misses every odd input from three onward.

The [99 former holdouts](results/initial28.csv) have a [rule-by-rule ledger](results/proofs28.csv). Read about [finite words of operations](reports/15-words.md), [a weight that survives erasure](reports/16-weight.md) and [infinite binder chains](reports/17-binders.md). Beyond the census, [eight recoveries](reports/18-recovery.md) have proofs covering all positive inputs. Earlier investigations are preserved in the [notebook](reports/README.md) and [pilot](results/pilot/summary.csv).

Columns 0–4 give exact sizes, D for proved absence of a full normal form, or ? for missing size. A total row can contain ? even when a proof guarantees a finite answer. The positive policy and judgment count describe one proof search, with zero checked separately. They do not measure shortest proofs.

## Reproduce on goblin

Python 3.13 standard library. Run from a checkout on goblin.

    python3 atlas.py --bits 28 --upto 4
    python3 study.py
    python3 first_failure.py
    python3 gaps.py
    python3 replay27.py results/initial28.csv
    python3 frontier.py 28
    python3 recoveries.py
    python3 -m unittest -v
    python3 atlas.py --program 000101100001101010 --upto 5

The census overwrites results by default. Use --output with a different folder for experiments. The individual program command prints the same fields as a census row. The stack evaluator limits shared states, so a larger input can be much harder than a very large answer represented compactly.

The BLC utilities and normal-form counters come from [Lambweh at c14ede9](https://github.com/rain-1/lambweh/tree/c14ede9). The positive-input prover adapts its iterate_classes.py, free-variable calculation and numeral recognizer to a universally quantified input. This repo runs independently. The proofs rely on the Python implementations and mathematical arguments. No Lean verification is claimed.
