# Church Growth

What functions live in tiny binary lambda programs? For a closed program F we study

    s_F(n) = bits of the full beta-normal form of F Cₙ

where Cₙ = λf x.fⁿ x, starting at zero. Only F counts toward the program budget. We count unshared BLC bits with no eta reduction. Outputs can have any shape. If no normal form exists the value is undefined. A failed search leaves the value unknown.

[First results](reports/README.md) · [Census](results/summary.csv) · [All profiles](results/atlas.csv) · [Sample leaders](results/observed.csv) · [Example programs](results/examples.csv)

## Three questions

1. What is the domain? Keep partial functions. A single diverging input refutes totality. Proving mixed behaviour takes a converging input as well.
2. Among total programs of at most b bits, what is the largest output at input n? The [12-bit envelope](reports/02-growth.md) is exact for all n. The larger leaderboard uses only measured scores of proved-total programs and reports missing scores.
3. Which functions eventually dominate others? A sample maximum cannot answer this. The [iteration hierarchy](reports/02-growth.md) gives an infinite strict chain. The [one-hole construction](reports/03-domains.md) shows how far out a failure of totality can hide.

## Exact domains through 26 bits

[All nine 21-bit holdouts](reports/04-invariants.md) are total. The [first-failure maximum](reports/05-first-failure.md) jumps from zero at 23 bits to two at 24 bits. The [135 non-total programs](results/failures.csv) include five maximizers. See the [original pilot](results/pilot/summary.csv) for the earlier 88 open cases.

At exactly 25 bits, 14,307 programs are total, 21 are nowhere defined and six terminate only at zero. The [list invariant](reports/06-families.md) and [collision theorem](reports/07-collisions.md) resolve the frontier. Every domain through 26 bits is an initial segment or all inputs. A [33-bit counterexample](reports/08-gaps.md) misses every odd input from three onward.

At 26 bits, [orbit proofs](reports/09-orbits.md) and [divergence certificates](reports/10-forks.md) close every case. At 27 bits, a [new first failure at three](reports/11-delayed-input.md) gives a lower bound. [52 domains remain open](results/frontier27.csv).

All 60,847 closed terms of at most 26 bits, counted as syntax trees, including programs that ignore their input and distinct programs with the same behaviour.

| Verdict | Count | Meaning |
|---|---:|---|
| total | 60,712 | Proof for arbitrary positive inputs and separate check at zero |
| nowhere | 116 | Divergence proved on every input |
| mixed | 19 | Fourteen domains {0} and five {0,1} |

Columns 0–4 give exact sizes, D for proved absence of a full normal form, or ? for missing size. A total row can contain ? even when a proof guarantees a finite answer. The positive policy and judgment count describe one proof search, with zero checked separately. They do not measure shortest proofs.

## Reproduce on goblin

Python 3.13 standard library. Run from a checkout on goblin.

    python3 atlas.py --bits 26 --upto 4
    python3 study.py
    python3 first_failure.py
    python3 gaps.py
    python3 frontier.py 27
    python3 -m unittest -v
    python3 atlas.py --program 000101100001101010 --upto 5

The census overwrites results by default. Use --output with a different folder for experiments. The individual program command prints the same fields as a census row. The stack evaluator limits shared states, so a larger input can be much harder than a very large answer represented compactly.

The BLC utilities and normal-form counters come from [Lambweh at c14ede9](https://github.com/rain-1/lambweh/tree/c14ede9). The positive-input prover adapts its iterate_classes.py, free-variable calculation and numeral recognizer to a universally quantified input. This repo runs independently. The proofs rely on the Python implementations and mathematical arguments. No Lean verification is claimed.
