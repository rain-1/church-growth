# Scanning 3,109,043,653 more Church functions

We enumerated every closed binary lambda program F of each size 41 through 44. A **yes** means F Cₙ has a full β-normal form exactly λf x.fᵏ x for every n≥0, with k allowed to vary. No η steps. A **no** means there is an input on which that statement fails, possibly because the output has another shape. An **open** means neither conclusion was established. The input and the application to it do not count toward the size.

| Bits | Programs | Yes | No | Open | Largest recorded witness |
|---:|---:|---:|---:|---:|---:|
| [41](../results/41/frontier.csv) | 242,222,714 | 26,386,451 | 215,834,900 | 1,363 | 20 |
| [42](../results/42/frontier.csv) | 452,574,468 | 48,787,861 | 403,784,222 | 2,385 | 62 |
| [43](../results/43/frontier.csv) | 840,914,719 | 89,012,056 | 751,895,904 | 6,759 | 122 |
| [44](../results/44/frontier.csv) | 1,573,331,752 | 165,092,358 | 1,408,225,313 | 14,081 | 62 |
| **New sizes** | **3,109,043,653** | **329,278,726** | **2,779,740,339** | **24,588** | **122** |

The 24,588 open programs share 22,173 distinct reducts under the bounded simplifier. Before the final search the most frequent reduct appeared 1,288 times. The most frequent remaining one appears 114 times. These counts measure reuse for this simplifier, with no claim about the minimum number of proofs needed.

This is the strict numeral census. It leaves growth comparisons and the more permissive eventual-numeral question open. In particular these data cannot decide whether a new program outruns the 37-bit feedback example. A recorded witness need not be the first failing input. [The proof for 62 and 122](92-122.md) checks those prefixes separately.

## Where the work went

| Bits | After initial scan | After reduction and head loops | After word analysis | New distinct reducts |
|---:|---:|---:|---:|---:|
| 41 | 3,668,914 | 274,697 | 206,993 | 70,030 |
| 42 | 7,068,096 | 540,879 | 413,281 | 120,864 |
| 43 | 13,297,230 | 1,039,384 | 786,895 | 208,319 |
| 44 | 25,473,282 | 2,031,456 | 1,558,098 | 386,263 |

The first three columns count programs still undecided. The fourth counts subproblems passed to the Python provers for the first time, sharing across sizes. Each key is the BLC encoding of an actual forward reduct of F. A bounded simplifier can leave different keys for equivalent terms. It cannot turn a failed search into a verdict. By confluence a shared reduct implies the same full normalization and numeral behavior after any input.

[The list and rank rules](91-list-parity.md) also solved 27 earlier holdouts. The old frontiers now have [33 at 39 bits](../results/39/frontier.csv) and [162 at 40 bits](../results/40/frontier.csv). The last search across the four new sizes started with 42,774 open programs. It gives each input a fresh budget, including when a previous computation was inconclusive. [One loop alone](93-next-input.md) settled 1,288 of these.

The final pass supplied 8,694 proofs for distinct reducts, covering 12,822 programs by a repeating head segment and 2,792 by flow analysis. Exact matches against older ledgers closed another 2,572. Together these steps settled 18,186 programs.

## Three filters with different proof obligations

### Rigid heads and closed closures

[scan44.cpp](../scan44.cpp) enumerates in the order of `blc.generate`. For a fixed input it performs call-by-name head reduction with environments. When the spine empties at a lambda it opens the first two binders with distinct rigid symbols f and x. Thereafter the only permitted heads are f with exactly one argument, which continues the test, and x with no arguments, which completes it. Any other exposed shape is permanent under reduction of subterms. Running out of steps leaves this question open.

For positive certification, test 0 and 1 separately and interpret every n≥2 at once. The abstract input denotes a numeral with index at least two. A second class permits every positive index. Applying either class to a positive numeral yields a positive numeral, preserving a lower bound of two on the operand when present. On I or zero the result is that same object. Otherwise retain an iterator closure. In applying it, if the first step fixes the starting value, or a later step stabilizes within the guaranteed minimum count, every larger iteration stays in the same abstract value. Concrete closure identifiers compare equal only when they refer to the same stored closure. Repeated abstract values need only preserve membership in their class.

A closure may be recognized as numerical by opening two binders and proving the body is x or a nonempty f-chain ending in x. Fresh probes run on closed values. Recursive probing is disabled while those rigid names are in scope. An opaque result cannot witness a numeral, although a later operation may discard it. All these positive tests exhibit a reduction to a numeral for every represented input. Inconclusive interpretations have no negative force. The second pass also tries these tests after forward β passes.

### Repeating the part of the stack that was read

[refine44.h](../refine44.h) tests the three expressions F Cₙ, F Cₙ f x with rigid variables, and F Cₙ I I I. If the original result were a Church numeral, all three would have weak head normal forms. For the last one Cₖ I I I reduces to I even at k=0.

Start at an exposed lambda with stack height a. Record the minimum height b reached **after pops** during a nonempty segment. Suppose the same lambda reappears with height at least a and its top a−b arguments agree syntactically with the old ones. The segment can be replayed. Each pop consumes either one of those matched arguments or a newly pushed argument determined by earlier ones. The untouched bottom never matters. At the end the matched part is restored and the height has not decreased. Induct to obtain an infinite deterministic head reduction. This proves a rejection at that input. When the loop is on a probed expression, the conclusion concerns that probe. It need not imply weak head divergence of the unprobed result.

This pass rejected **8,337,875** programs. The height check matters even when all observed arguments match. A declining supply of arguments can eventually expose an unapplied lambda.

### Can a word ever reach the root?

[flow44.h](../flow44.h) uses one address per syntactic binder. In addition to lambda sites the abstract values include the rigid letter f and a word fᵏ x, including x. Analyze F Cₙ f x. Every possible lambda call adds its argument values to the binder set and includes the possible body results at the call. A letter applied to a word can produce a word. Evaluate a lambda body even with an empty argument set, since a discarded computation need never return.

At a fixed point every finite evaluation to a lambda, letter or word is covered. This follows by induction on its derivation, representing a closure by its site and each demanded variable by the binder set containing the result of its delayed argument. A rigid application can give a word only by the letter rule. Other rigid heads with extra operands can never become a lambda, letter or word under further application. They may safely contribute nothing. Merging sites can add spurious possibilities. Only the **absence** of a word after saturation proves rejection. An iteration cap is inconclusive.

The test rejected another **921,149** programs. It does not distinguish an infinite computation from a terminating output of the wrong shape.

## Data and reproduction

For each size the ledger `strict.bin.gz` contains one byte per zero-based rank in concatenated gzip members. Decode with that directory's `labels.csv`. For a rejection the input field gives a witness. For a positive proof it can indicate a tail threshold. `frontier.csv` lists every unresolved rank, original program and shared reduct. `proofs.csv.gz` records a representative for each new Python subproblem. Search earlier sizes as well for a reused reduct. Transfers record a source program from a prior census. Proof labels describe the checker that succeeded. They are not independent proof objects.

On Linux with Python 3.15 and a C++17 compiler, start in a clean checkout with no previous `work/` checkpoints. Keep assertions enabled. The native phases checkpoint disjoint intervals of up to 2²² programs. The Python passes use CPU timers and can leave different cases open on different machines.

```sh
g++ -O3 -std=c++17 scan44.cpp -o scan44
python3 phases44.py 41 42 43 44
python3 second44.py 41 42 43 44
python3 flow44.py 41 42 43 44
python3 prove44.py 41 42 43 44
python3 deepen44.py 41 42
python3 finish44.py 41 42 43 44
python3 extras44.py 41 42 43 44
python3 retry44.py 41 42 43 44
python3 publish44.py 44
python3 audit44.py
python3 audit44.py --replay
python3 audit44.py --proofs
python3 -m unittest test_census44 test_census40 test_continue40
python3 ranges.py lookup 0001010110011001011000000110110001100011010
```

The native replay matched the stored native bytes on every rank at 41–44. Against the 130,880,047 older 40-bit ranks the native pass reported 14,498,548 yes, 116,273,580 no and 107,919 undecided, with no contradictory decisions. Replay checks reproducibility, and a shared bug could survive it. The tests also compare the C++ enumeration against Python on small sizes and scattered intervals, check the positions of all open bytes and test the mathematical rules. There is no proof-assistant verification of the full census.
