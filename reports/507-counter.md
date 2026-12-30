# 507. Which programs need a counter in the proof?

**Update.** [The next proof](513-repeat.md) resolves the first remaining program and three more. The combined total is **2,601 exclusions** and **10,304 open**. The comparison below keeps its original five methods.

The five new provers exclude **2,597 of 12,905** candidates from [the previous round](501-round.md). At 38 bits 94 of the 517 have proofs. The most useful idea by number of proofs was to let a program **manufacture its own operators**. The cleanest example of a counter that changes termination is a machine that adds n units to its own countdown whenever it visits a particular state.

| Bits | Entering this round | Excluded, with independent proof matrix | Open, with BLC and ordinary syntax |
|---:|---:|---:|---:|
| 38 | 517 | [94](../results/round507/matrix38.csv) | [423](../results/round507/open38.csv) |
| 39 | 1,262 | [297](../results/round507/matrix39.csv) | [965](../results/round507/open39.csv) |
| 40 | 3,493 | [713](../results/round507/matrix40.csv) | [2,780](../results/round507/open40.csv) |
| 41 | 7,633 | [1,493](../results/round507/matrix41.csv) | [6,140](../results/round507/open41.csv) |
| **Total** | **12,905** | **2,597** | **10,308** |

These are survivors from [one particular routing failure](495-unrouted.md). The four original pools contained 2,803,829 programs. Of the 65,055,964 such programs at 38–46 bits, 46,513,370 are now excluded and 18,542,594 remain. The 42–46 pools and the separate [higher-order review list](../results/wild/review.csv) have not changed. The [93-bit construction](499-shorter.md) remains our smallest proved universal record. We have no improved minimum-size bound here.

## The question the provers answer

Supply a closed BLC program P with $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Only literal $C_k$ in full normal-order β-normal form scores k. There is no η rule in the scoring convention. Write

$$
R_P(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).
$$

We are looking for a record eventually strictly greater than every total computable function. Each new exclusion proves a computable upper bound on this record. For example, suppose we can compute $b(n)$ such that every hit from some input onward scores at most $b(n)$. Take its bounded maximum through N and include one fixed constant for earlier hits. The argument works even if we cannot determine what that constant should be. Normalization on a tail suffices too, since we can compute each normal form on that tail. A timeout is never a certificate.

## Five results to read

1. **[A program that scores 65,536 exactly once](508-peel.md).** At two it finishes a tower. At three it creates a huge normal form that misses the Church numeral test. From four a copied argument forces a weak-head loop. The same prover can also recognize a whole class of operators that build new compositions with computed parameters.
2. **[Two grammars for a single loop](509-residue.md).** At rank 32113963 the grammar synthesized for even n fails on odd n and conversely. Both grade the very same expression. They differ in which step of a two-cycle puts an obstruction in the right place. One other partial table handles an infinite family by leaving a single application unspecified.
3. **[When self-application refills the counter](510-orbit.md).** At rank 24668042 a circuit of length five consumes five calls and can add n. Every positive multiple of five diverges at weak head. Inputs $4,9,14,\ldots$ give the input back. Elsewhere two unbounded stacks cancel, or an exact tower of $n^{n-1}$ layers appears inside another iteration.
4. **[One safe argument clears the stack](511-clearing.md).** A recursive grammar closed under arbitrary application proves normalization with no bound on a repetition count. Three 38-bit examples score on the same positive inputs. From cutoff 12 their records are strictly ordered. Spending extra bits on more feedback rounds beats spending them on a larger initial value.
5. **[What a swap can destroy](512-strip.md).** Exchange the two arguments in the last construction and a demanded subterm can diverge. A lemma on pairs of towers propagates this through an unbounded loop. One accepted program still returns a lambda immediately on the entire tail.

## Measure proof reach before attributing it

We ran every method on every row. [Full counts by size](../results/round507/summary.csv). “Only” means the other four methods failed on this same row, under the search limits used here.

| Method | 38 bits | 39 bits | 40 bits | 41 bits | All hits | Only |
|---|---:|---:|---:|---:|---:|---:|
| [Compiled words and stacks](../peel508.py) | 28 | 182 | 470 | 865 | 1,545 | 1,487 |
| [Guarded tables with phases](../residue509.py) | 31 | 53 | 113 | 313 | 510 | 485 |
| [Matched counters and orbits](../orbit510.py) | 22 | 68 | 107 | 257 | 454 | 390 |
| [Clearing frames](../clear511.py) | 10 | 9 | 23 | 67 | 109 | 92 |
| [Demanded strip returns](../strip512.py) | 5 | 4 | 17 | 35 | 61 | 61 |

Exactly 82 rows have multiple proofs. At 38 bits just two do. Rank 27968845 has a phase and an orbit proof. Rank 33136999 has a compiled-word bound and an orbit proof, with a much more precise hand derivation of the exact tower.

The [controlled reruns](../results/round507/controls.csv) ask a different question. For each method, which of **its own successes** remain provable after removing a particular rule? These losses can overlap across rules. They depend on the budget, representation and available proof search. They do not prove necessity in a stronger calculus.

| Change to the method | Survive | Lost |
|---|---:|---:|
| Disable compilation under the second binder | 1,096 of 1,545 | 449 |
| Disable the two stack rules instead | 1,528 of 1,545 | 17 |
| Require one common table and a self-loop | 504 of 510 | 6 |
| Disable refill, equal-stack cancellation and fresh-index induction together | 282 of 454 | 172 |
| Disable templates in the frame prover | 0 of 109 | 109 |
| Use the old strip recognizer on original and simplified terms | 0 of 61 | 61 |

In particular the total for the table search would seriously overstate the benefit of parity. Keeping the same bank and six-step prefix, 504 successes have a single table with a stationary proof. The six remaining cases need different tables for the two parities **within this bank**. No case needed a two-step cycle with a single common table. The six ranks are 32113963 at 38 bits, 59347455 at 39, 103665147 at 40 and 185217537, 192464987, 205671903 at 41. Partial rows deserve further study. The unbounded stack calculations in the other provers have much larger measured effects.

## Reproduce

From the repository root, use Python 3 and the tracked input lists. The earlier block tests also compile a C++17 program with g++.

~~~sh
python3 -B -m unittest test_guard503 test_blocks505 test_tri506 test_odd37 \
    test_peel508 test_residue509 test_orbit510 test_clear511 test_strip512
python3 -B round507.py -j 4
python3 -B controls507.py
python3 -B residue509.py --synthesize 32113963
python3 -B residue509.py --synthesize 34779204
~~~

[The replay](../round507.py) reconstructs each original rank and display, recomputes all five judgments, checks each table witness in isolation and compares the output files byte for byte. Empty cells mean no proof. Most labels are replay instructions for a deterministic search. Only the phase labels encode explicit application tables. [The control script](../controls507.py) checks that all five provers decline the known universal construction and reruns the restrictions above. Add `--write` to either script to regenerate its files. The last two commands discover example table pairs without using the saved bank. These results have mathematical arguments and executable checks. No Lean certificate is claimed for this round.

The first open 38-bit term in this matrix was rank **22418547**, $\lambda m.m(m\,(\lambda a.a\,(\lambda b c.b\,c\,(\lambda d.c)))\,m)$. The extra payload now closes over the argument being consumed. [The follow-up](513-repeat.md) turns that relation into a second finite orbit.
