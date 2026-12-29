# How much growth can one swap buy?

**Research proposal for Church Growth and Lambweh.** Find two programs of exactly the same cost, differing by one adjacent interchange of variable occurrences. Prove that as the input grows, one eventually beats every fixed-height tower of exponentials built on the other. Build an automatic prover that discovers why. Use it to attack the smallest program budget that can beat Melo.

There is a reason to take this bet. [Two 49-bit siblings](reports/428-affine.md) give outputs H and L with $H>L^{3\cdot10^{76}}$ on one input. We can now compute that separation from small termination proofs. **We do not know that the effect persists.** A reversal at the next input would be just as good a reason to study the mechanism.

## The experiment

Take a word w using both a and b. Let $B_w=\lambda a b c.w[a,b;c]$ act by nested application to c, so babb gives $b(a(b(b\,c)))$. Launch it in either form

~~~text
P(k,w) = (λu.u u) (λx.x^[k] B_w)
G(w)   = λn.(λu.u u) (λx.n x B_w)
~~~

On the Church numeral k, G reduces to P. The length of G depends on the counts of a and b alone. A swap holds those counts and the application tree fixed. [The weak-head theorem](reports/427-composition.md) removes one confounder altogether. All these calls reach a lambda. The difficulty lives under the binders.

For each w keep three distinct objects.

* $D_w$ is the domain of inputs giving a full β-normal form.
* $S_w(k)$ is the number of unshared BLC bits in that form, without η, when it exists.
* $M_w(n)=\max(\{0\}\cup\{S_w(k):0\le k\le n,\ k\in D_w\})$ is the running record.

This is the **normal-form size** track. Keep a second ledger for literal Church numeral outputs and their indices, using the [existing numerical score](reports/275-partial.md). A blank result, a proved divergence and a normal form of the wrong shape must stay distinguishable. A finite list of successes gives lower bounds on a running record. An upper bound must cover every possible contributing input.

**Main conjecture to hunt.** For some adjacent swap u to v, both domains are all natural numbers, both records are unbounded, and with $E(x)=2^x$,

$$
 \forall h\in\mathbb N\;\exists n_0\;\forall n\ge n_0,\qquad
 M_v(n)>E^{[h]}(M_u(n)).
$$

The first pair to test is babb and bbab. First try to prove eventual strict dominance, then domination of every fixed power, then the tower statement. If the seven examples are too similar, try to prove a uniform upper bound on the gap for their permutations. Also search for infinitely many lead changes or different domains. Each conclusion has a different proof obligation.

## First sprint · solve the seven as one problem

| Fixed input | Already below Melo | Open in the wrapper ledger | What the comparison controls |
|---|---|---|---|
| 3 | aab (140), aba | baa (136) | whether the current operand precedes or follows two copies |
| 2 | babb, bbab | abbb (14), bbba (13) | where the stored operand enters three copies |

1. **Build one exact machine.** Use composition words and boxes from [425](reports/425-wall.md). When the stored word is U and the current argument is V, the box rule for aab yields UUV and baa yields VUU. For abbb and bbba it gives UVVV and VVVU. Scan from the right. When a rigid variable takes an argument, keep a separate obligation to normalize that argument. Save the first few complete obligation trees for small controls and check them against direct β-reduction.
2. **Make the machine discover the proof for 140.** Compress repeated blocks and nested boxes. Synthesize an invariant that every active B run ends at a rigid variable and a rank counting boxes above a surviving B. Check the base, every transition and all side obligations. Reproduce the old bound with no lookup by program number.
3. **Attack 136, 13 and 14 in parallel.** The proof for 140 is directional. A variable moved to the left can let an active block get buried again. Track both ends of each block, what can cross a rigid variable and which earlier block paid for a new box. Try ranks over several rounds, then a multiset of outstanding ranks. In parallel search for a recurring *demanded* obligation that forces infinite readback. A growing intermediate expression or an ignored divergent argument proves neither outcome.
4. **Turn the first success into a family.** Vary the multiplicity or k in the successful rule. Try the other two cases without changing the verifier. For a normalizer, propagate the [affine prices](reports/428-affine.md) through repeated blocks by composing their maps. Use upper and lower bounds where exact pricing is unnecessary.

**Exit test.** A checker can recover 140, reject a deliberately reversed guard and reject a missing operand proof. Publish the outcomes for all seven, including the first failed invariant for each unresolved case. Aim for at least one new answer and an infinite family theorem. After two failed rounds on one case, switch to a related example that isolates the failing transition.

## Second sprint · discover a law of growth

The key missing step is the passage from one finite table at input k to a theorem at every input.

* Infer a grammar for the reachable blocks and a recurrence taking a launch at k to a launch at $k+1$. Require a checked simulation of the source at both the base and induction step. A fit to measured output lengths is only a way to suggest candidates.
* Try to prove that **every** finite application tree made of these composition operators fully normalizes. In parallel, search first for a counterexample among arbitrary trees, then among P itself. A counterexample to the larger conjecture can expose the missing invariant even if no launcher reaches it.
* For total families, derive lower and upper recurrences. Compare running records using monotonicity and iteration bounds. For partial families, separately prove which inputs score and how long gaps can last. Seek a separation from the actual recurrences before assigning a named fast-growing hierarchy level.
* Next carry the same proof mechanism to the [hydra and feedback grammar](reports/376-short.md). Ask whether changing only order can buy the extra feedback level that [the 87-bit comparison](reports/374-fourth.md) achieved by changing the program. Require a direct comparison theorem before announcing an ordinal jump.

## How to measure whether we built a better prover

Use the same generator and count as [427](reports/427-composition.md). Split by closed program length, so every permutation of a fixed $(k,i,j)$ stays in a single panel.

| P bits | Programs | Purpose |
|---|---:|---|
| Through 61 | 331 | Development. A single finite-call baseline proves 170 |
| 62–70 | 832 | First test after freezing rules and budgets |
| 71–87 | 9,664 | Replication and larger cases |
| 88–100 | 46,684 | Stress test if the method scales |

The same word can occur with a larger input in the next panel. Report transfer to unseen words separately, splitting by counts or by entire word families when evaluating generalization. These are prospective tests of the new methods. Prior repository searches may already have seen individual sources.

Run methods independently at matched CPU budgets. Also run the portfolio. Publish per-source proof sets, overlaps, unique wins, timeouts, memory, search time, certificate bytes and checker time. Plot the nondominated proofs by bytes and checking time. The cheapest proof found is an upper bound on difficulty. A small script asking for a colossal computation has a visible cost. Test the final deciders on unrelated [Lambweh holdouts](reports/426-wrapper.md) and deduplicate by original source. Freeze a separate panel before adapting to those results.

## The record question

Let $m$ be Melo's 49-bit normal-form length. Define $b_*$ to be the least bit cost of a closed normalizer with output strictly greater than m. [Two Lean-checked 51-bit programs](reports/385-melo.md) give $b_*\le51$. **Find a witness through 50, or prove that 51 is necessary.** A witness at 50 would still leave smaller budgets to check.

Start by closing [the 70 remaining wrappers](reports/426-wrapper.md), then expand to adjacent source grammars and reconcile with the full census. [The literal-numeral result](reports/403-boundary.md) covers just one class at exactly 49. Even solving every wrapper would leave other syntax, shorter sources and the 50-bit frontier. A halting ledger also leaves the question of how big its positive answers are.

Run two searches against the same source index. One seeks a large **lower** bound plus termination. The other proves exclusions, including conditional statements of the form “every finite readback of this source has at most m bits.” Such an exclusion can be proved by induction over hypothetical finite derivations, with all possible last rules covered. It leaves halting open. Retain the separate termination question, especially for the difficult cases. Require disjoint source accounting or verified joins before making any claim of optimality.

## How the two arms work together

The exploratory arm proposes recurrences, counterexamples and certificate recipes. A small checker replays them from the original BLC without the search heuristics. The formal arm starts with the word semantics, the affine composition identity and a general ranking rule in Lean. Then focus formalization on the first infinite separation and on any record witness. Label every result by its actual evidence.

The paper to aim for has three results that can stand on their own. A theorem about how rearranging one tiny program changes its domain or growth. An algorithm that derives the proof on unseen programs. A measured account of the difference between output size, search cost and checking cost. Resolving $b_*$ would be a fourth result. None of the first three depends on setting a record.
