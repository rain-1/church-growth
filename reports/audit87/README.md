# Audit of the Church Growth results

[87-bit submission](../../REVIEW-87.md) · [Original proof revision](https://github.com/rain-1/church-growth/tree/33c0bb1c1560868d9f7b99a67294d19f0b8584c5) · [Core transcript](core.txt) · [Ordinal transcript](bridge.txt)

**Updated result.** The [comparison revision](https://github.com/rain-1/church-growth/tree/801f17c381d5f66a025171dc96781440347a1729) proves the former premise `Rank90`. [The joint theorem](comparison.txt#L229-L242) checks both sources, both lengths and a strict comparison. [The gap](comparison.txt#L247-L254) holds for all full normal endpoints. [Report 374](../374-fourth.md) explains the proof.

We found no discrepancy between the proposed 87-bit source, the full β-normalization question and the checked bound. The source and bound are joined in [one theorem](core.txt#L95-L106).

Three parallel AI-assisted reviews covered the witness, the ordinal argument and the community conventions. The separate parser was written for this audit. Nanoda is an external proof checker operating on the same formal proof. Independent human review and a second formalization remain welcome.

[The later four-program replay](../audit379/bridge.txt#L247-L274) includes both submissions and formalizes the 82-bit comparison via the 83-bit program. The table below describes the earlier revision.

## What was checked

Let $C_n=\lambda f x.f^{[n]}x$, $B_i=D_0D_i0$, $E(i)=F^B_{B_i}(i)$ and p denote an output numeral's index. All rows use [these branches](../352-branches.md). The [six literal programs](../355-lean.md#what-was-checked) are encoded in [Records.literals](../../Church/Records.lean). The four functions take an extra Church input outside the program budget. Both closed witnesses include the seed in their budget.

| Claim | Scope of the evidence |
|---|---|
| 61 and 68 bits | [Two](../../Church/Two.lean) and [Three](../../Church/Three.lean) prove numerical answers on all positive inputs. At zero [both give the identity](../../Church/Beta.lean#L271-L278). For 61 bits $p>E(n-5)$ from 7. For 68 bits $p>E(n-4)$ from 6. |
| 65 and 69 bits | [strict65 and strict69](../../Church/Two.lean) cover all inputs including zero. The growth inequalities are $p>E(n-5)$ from 7 and $p>E(n)$ from 3 respectively. |
| 87 and 94 bits | [bb87 and bb94](../../Church/Records.lean) give unshared normal-form lengths at least $5\cdot2^{(F^B_{B_i})^{[4]}(4)}+6$ for $i=11,12$ respectively. [all_answers87](../../OrdinalBridge/Bridge/Review.lean) applies the bound to any reachable full normal form. |
| Ordinal interpretation | [comparison and record_rows](../../OrdinalBridge/Bridge/Endpoint.lean) give $\mathrm{BH}=B_2<B_{11}<B_{12}<\psi_0(\Omega_\omega)$. [above87 and above94](../../OrdinalBridge/Bridge/Benchmarks.lean) additionally give numerical bounds for each row from 2 through the respective i. |
| The 61-bit function against fixed rows | [program61_BH](../../OrdinalBridge/Bridge/Endpoint.lean) gives $p>F^B_{\mathrm{BH}}(n)$ from 7. For each fixed x **strictly below** $\psi_0(\Omega_\omega)$, [beyond61](../../OrdinalBridge/Bridge/Beyond.lean) gives $p>F^B_x(n)$ for $n\ge\max(7,\mathrm{sizeOf}(\mathrm{notation}(x))+5)$. The threshold depends on x. |
| Linear rescaling at 61 bits | The [numerical implication](../../OrdinalBridge/Bridge/Control.lean) takes a controlled descent. The [tree ranking](../359-upper.md) and [improved paint bound](../359b-linear.md) supply it by hand. |
| PA consequence | [no_selector](../../OrdinalBridge/Bridge/Speed.lean) rules out selecting successful lengths under an eventual fixed-row bound. [Report 360](../360-pa.md) uses external results of Buchholz and Wainer and arithmetic trace coding to draw the PA conclusion. The Lean project does not formalize a PA proof calculus. |
| Relative size of the 87-bit normal form | [82-bit comparison](../350-audit.md#comparing-the-actual-82-bit-entry) is handwritten. The [90-bit source, launch and normal form](../../OrdinalBridge/Bridge/Review.lean) are checked unconditionally. The [ranking proof](../../OrdinalBridge/Bridge/Ranking.lean) now supplies `Rank90` and discharges the comparison. The 94-bit lower bound alone cannot order the two outputs. |

The audit concerns the main hydra theorems above. It does not certify the permutation census, the swap arguments or the exhaustive small-program searches. It establishes no best possible witness, reduction strategy complexity or priority.

## Checks outside the proof kernel

* [The fresh parser](../../cg_independent87.py) reads positive indices directly, checks scope and exact exhaustion and re-encodes the source. It evaluates lexical closures with the copied operator left opaque to recover height 16 and three final twos. The operator itself is separately applied to symbolic arguments. It matches three source literals, checks numeral lengths 0 through 64 and rejects all 87 single-bit changes as submissions for this witness. Some changes could of course denote other valid programs. It also recovers height 4 from the 90-bit reference and now checks both literals in the joint theorem.
* [The earlier checker](../../verify_87.py) instead uses explicit substitution and replays the finite prefix in [350](../350-audit.md). [The branch compiler](../../hydra_buchholz.py) and [its replay](../../check_buchholz.py) exercise the later Buchholz construction. The 87-bit launch uses 18 raw moves, 84 trims and 68 fans. The 94-bit launch uses 14, 87 and 74. These are certificate operations.
* Both Python suites passed, 15 tests total. [The rank exercise](../../upper61.py) checked 1,291 small trees, including 4,368 repetitions and 13,760 copies. The later Lean proof covers the three-copy setting independently of these tests. The general upper bounds for the 61-bit function still use handwritten arguments.

## Comparison replay

Starting from a clean archive of the [new proof revision](https://github.com/rain-1/church-growth/tree/801f17c381d5f66a025171dc96781440347a1729), we repeated the independent Python decoding, both Lean builds, both axiom audits, both leanchecker replays and both Nanoda checks. We used the same tool versions as below, rebuilding project sources with the pinned external dependency cache. The core still passed with 4,412 declarations. The [updated bridge transcript](comparison.txt) records 101 axiom queries and 11,729 declarations checked by Nanoda. Only the three axioms permitted by the [configuration](../../nanoda.json) appear. The updated checker accepts the two literal strings in the joint theorem and rejects all 87 single-bit changes of the submitted witness. Run the [commands in report 374](../374-fourth.md#scope-and-replay) to repeat the comparison.

## Original reproduction record

We first rebuilt [the earlier revision](https://github.com/rain-1/church-growth/tree/99b9d96bbbda8b2564062e551652c56498932fab). The replay scripts needed a path fix to find Nanoda through Lake. We then repeated both checks from a fresh archive of `33c0bb1c1560868d9f7b99a67294d19f0b8584c5` with no project build objects. The core requires only Lean. The ordinal project reused an external dependency cache with all nine Git revisions checked against the [manifest](../../OrdinalBridge/lake-manifest.json), including Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. This was a fresh build of our sources with cached dependencies.

| Replay | Axiom queries | Nanoda declarations including dependencies | Result |
|---|---:|---:|---|
| [Core](core.txt) | 49 | 4,412 | Build, audit, leanchecker and Nanoda passed |
| [Ordinal extension](bridge.txt) | 85 | 11,371 | Build, audit, leanchecker and Nanoda passed |

These counts overlap. Nanoda checks the selected exports and their transitive dependencies. The [configuration](../../nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`. A type checker can accept a conditional theorem. Inspect its premises as well as its axioms.

The machine used Python 3.15.3, Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31. In a checkout of the proof revision run

~~~sh
python3 -BO cg_independent87.py .
python3 -BO verify_87.py
python3 -BO hydra_buchholz.py
python3 -B -m unittest -v test_buchholz test_hydra_87
python3 -B upper61.py
lake env lean --version
lake env nanoda_bin -h
bash replay-lean.sh
cd OrdinalBridge
lake exe cache get Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Cardinal.Ordinal Mathlib.SetTheory.Ordinal.CantorNormalForm
bash replay.sh
~~~

If Nanoda is unavailable, the [core](../../REVIEW-87.md#check-the-submission) and [ordinal](../../OrdinalBridge/README.md#reproduce) instructions give the Lean-only commands. For an outside review please record the revision and tool versions, identify the checks you ran, and quote the first failing command or the exact definition you dispute.
