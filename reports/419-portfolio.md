# 419. The 23 runtime feedback questions are settled

**All 23 lack a full β-normal form.** The [complete ledger](../results/feedback-final49.tsv) now covers all 326 programs selected by [the runtime probe](406-feedback.md). There are 293 full divergences and 33 smaller normal forms. The largest of those 33 has **78,439,391 bits**, at row 228. None beats [Melo](385-melo.md). The [150 unresolved programs](../results/open49.tsv) marked wrapper49 in the larger [455,033-program census](411-wrapper.md) remain open here.

Use ordinary β-reduction with no η rule, counting unshared BLC syntax bits of a full normal form. All these programs have 49 input bits. The probe asks what a closure would do on a fresh g and selected Church numerals. To compare sizes we must separately study what the original program actually supplies. The two questions give strikingly different answers.

For example, row 148 can turn a supplied numeral n and a rigid operator g into $g^{[n+1]}C_n$. Its actual launch builds an operator that copies **a whole list of composition depths** onto a new operand. This allows it to keep evaluating forever. [420](420-queue.md) describes the discovery and finite reduction rules. [421](421-cursor.md) proves the invariant, including a [Lean verification of the arithmetic](../Church/Cursor.lean).

## Where each proof lives

| Rows in the original probe | Argument | Count |
|---|---|---:|
| 4, 109, 110, 125, 126, 196, 197 | [Two recurrences for delayed arguments](415-delay.md) | 7 |
| 16, 18, 48, 60, 150, 274 | [Relays, argument transfer and accumulating binders](416-relay2.md) | 6 |
| 73, 87, 92, 114, 177, 261 | [Composition words, repeated pairs and an identity reserve](417-square.md) | 6 |
| 234, 272, 290 | [Two counters, a repeated subterm and a learned table](418-self.md) | 3 |
| 148 | [The cursor stays inside the new block](421-cursor.md) | 1 |

A full divergence is enough to exclude a BBλ score. Rows 109, 110, 125, 126 and 148 also diverge at weak head. Fourteen reach a lambda. For 114, 177, 261 and 290 the proofs here leave the weak-head question open. Those distinctions explain why an infinite reduction inside a subterm is only used after a proof of relevance or a check that normalization must reach that subterm.

## How well did the ideas travel?

We froze the new methods and ran them independently, including on programs outside the discovery set. The test population consists of original inputs with full verdict unknown in [Lambweh's archived halting panels](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7/results/halting). The [driver](../port49.py) saves every success in [this ledger](../results/port49.tsv). The last column contains the input to each rule's replay or the path to its recognized pattern. For the table it is the prefix before applying the fixed eight-state model. The six rule families happened to have disjoint successes on this sample.

| Bits | Full unknowns | Delay | Relay | Word | Table | Race or cycle | Cursor | Distinct successes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 45 | 23 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 46 | 101 | 0 | 0 | 0 | 2 | 0 | 0 | 2 |
| 47 | 557 | 1 | 10 | 11 | 3 | 0 | 0 | 25 |
| 48 | 1,169 | 3 | 5 | 15 | 23 | 2 | 0 | 48 |
| 49 | 2,341 | 8 | 31 | 30 | 14 | 2 | 1 | 86 |
| 50 | 5,013 | 8 | 44 | 34 | 76 | 2 | 0 | 164 |
| **Total** | **9,204** | **20** | **90** | **90** | **118** | **6** | **1** | **325** |

The table for 290 has the broadest raw coverage. It also reproduces 13 earlier answers at 49 bits. At that size the relay and word provers add 31 and 30 answers, respectively, and the table adds just one. The number of successful applications, the number of additional answers and the difficulty of the hardest proof measure quite different things.

There were [89 transfers in 413](../results/transfer49.tsv) and [32 more in 414](../results/roots49.tsv). After removing overlaps, this round adds **73** at 49 bits. Fifty are outside the 23 probes. The combined lists now give 190 full divergences and four normalizers on that archive, leaving 2,147 full questions there. This comparison does not account for unpublished solutions, other archives or subsequent work. It changes no Lambweh files.

## Scope of the comparison

The probe starts from 27,085 published sources and uses bounded closure and readback searches. The tally of 326 excludes sources containing a literal Church numeral of index at least two. The [separate exhaustive result for literal numerals](403-boundary.md) has different hypotheses. There may be further programs with powerful runtime operators outside these searches. The unrestricted 49-bit record question remains open here.

The recurring families have handwritten proofs. The programs use executable reductions, syntax tests, and finite table checks to recognize instances. Lean verifies the abstract part described in 421. A failure to find a witness has no implication for normalization.

## Replay

From the repository root the first commands check the new lemmas and run just the 23 original programs. The final commands include the larger comparison with [the pinned Lambweh checkout](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project. The joined ledger uses the previous results of [406](406-feedback.md), [412](412-clock.md), [413](413-bridge.md) and [414](414-roots.md), each with its own replay instructions.

~~~sh
python3 -BO delay49.py
python3 -BO relay2_49.py
python3 -BO square49.py
python3 -BO self49.py
python3 -BO cursor49.py
lean +leanprover/lean4:v4.37.1 Church/Cursor.lean
python3 -BO port49.py
python3 -BO port49.py ../lambweh > /tmp/port49.tsv
diff -u results/port49.tsv /tmp/port49.tsv
python3 -BO results49.py > /tmp/feedback-final49.tsv
diff -u results/feedback-final49.tsv /tmp/feedback-final49.tsv
~~~

**Follow-up.** [422](422-padding.md) and [423](423-copies.md) prove all four open weak-head cases divergent. [426](426-wrapper.md) revisits the separate wrapper questions and extends the comparison.
