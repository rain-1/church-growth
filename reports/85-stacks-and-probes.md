# Automatic strict-numeral scans at 39 and 40 bits

For a closed BLC program F ask whether the full β-normal form of F Cₙ is a Church numeral for **every** natural n, starting at zero. We do not contract η. A negative verdict has a specific input where normalization diverges or the output has the wrong shape. An open verdict carries no conjecture. This pass leaves the [38-bit growth frontier](84-ceiling38.md) alone.

| Bits | Programs | Proved yes | Proved no | Open | [First pass](../extend.py) open |
|---:|---:|---:|---:|---:|---:|
| 39 | 70,125,402 | 7,893,324 | 62,231,998 | 80 | 4,927 |
| 40 | 130,880,047 | 14,589,787 | 116,290,006 | 254 | 9,414 |

The [39-bit frontier](../results/39/frontier.csv) has 79 distinct simplified terms and the [40-bit frontier](../results/40/frontier.csv) has 253. Of the 334 programs, 252 have confirmed numerical outputs through seven. A question mark in the eight-character prefix records an inconclusive test. Case numbers are local to a size. For ease of reading L means lambda, digits are zero-based de Bruijn indices and a parenthesized pair means application.

**The first failure record has jumped from 8 to at least 38.** [The least-nondivisor theorem](86-least-nondivisor.md) describes every input of the new example. Its failures have a natural density of about 2.56768424%. The largest witness in the 40-bit ledger is 14. In general a listed witness need not be minimal. Neither ledger puts an upper bound on the first failure among unresolved programs.

## The two new induction procedures

[The second pass](../census40.py) applies existing deciders, also looking for a common forward β-reduct with a verdict from 35–38 bits. This transfers 1,020 and 1,229 verdicts respectively. Sharing a reduct preserves the full normal form if one exists, by confluence. There remain 465 programs in 416 groups and 1,136 in 1,008 groups. The following two automatic procedures give 635 + 4 stack proofs and 449 + 4 observation proofs, counting the extra runs on the original syntax separately. No case numbers are built into either prover. The earlier inputs through seven are checked separately.

### A stack with an unknown bottom

Use M=Cₙ, K a b=a, R a b=b a, D a=a a and I x=x. For either S=K or S=R write S^[k] for composition. Suppose an update U has the property

    U (S^[d] z) =β S^[p] z

for an entirely arbitrary z. It then changes any height h≥d to h+p−d. The checker [stack40.py](../stack40.py) proves the premise by computing with a fresh opaque marker. It will neither run the marker as a function nor assume it is a lambda. It may carry or discard it. The same marker must come out under precisely p wrappers. Substitution gives the induction, even when a dropped argument contains a copy of the entire stack. For instance D (K z)=z proves that self-application removes one layer.

When applying k updates the checker verifies that the last starting height still suffices for a decreasing run, or the first for a nondecreasing run. When the stack runs low, write s=d−p>0. The exit height is the unique r in [d−s,d−1] congruent to h mod s. If enough steps are available, the remaining count is (sk−h+r)/s. It suffices to know that count modulo a detected cycle after checking the transient. For an exact small count we can also stop inside the transient.

For n≥8 the heights and counters use a n^n + b n² + c n + d with integer coefficients. Lower bounds use n^n≥8⁶ n² for nonnegative a and expand at n=8, requiring nonnegative coefficients on the nonconstant terms. Residues are checked on all twelve classes. For powers modulo 12 the factors 3 and 4 suffice. Any base divisible by the prime in question stabilizes at zero for exponents ≥2, and units have period dividing two. This also works for divisors of 12. Unsupported divisions, signs and cycle lengths cause the proof to decline. An unknown numerical count means any integer ≥2. Only a certified fixed point reached by then can eliminate such a count.

Reversal stacks also allow cancellation of matched layers via (R a) (R b)=a b. A separate [point evaluator](../block40.py) extends [the shared power interpreter](../dag38.py) with literal C₃, erasure before evaluating an operand and lower bounds on very long K stacks. A positive stack has a constant outer abstraction and is unchanged by positive composition powers. Applying it spends one unit of the bound. On reaching the last guaranteed layer the interpreter declines to infer the unknown bottom. This exposes seven more counterexamples without expanding their binders.

### Observing an unknown map on itself

In [observe40.py](../observe40.py) the iteration state can be a partial table of observations. We test a map X on a generic numeral of index ≥2, I, zero, several constant functions, D and other probes. We also test X X. This last column is local to the **same** unknown X. Two functions agreeing on this finite table need not agree on one another. Each use of a new table gets a fresh identity. An opaque argument can establish an answer independent of the argument.

To advance a row, replace the old map by a variable realizing its guarantees. Compute Y=U X, then probe Y again, including Y Y. Only use the old self-column for the very same variable in both positions. Widen exact numerals to all large numerals, including inside constant functions. Retain only outputs from a finite list, a flag guaranteeing an abstraction, and blank entries for undecided applications. This proves that **any** realization of the old row produces a realization of the new one. Reaching an earlier row therefore proves a repeating sequence of guarantees, independently of whether the underlying functions repeat. On a failed trial a blank is always safe. A successful transition uses only justified entries.

Under the two output binders f and z, the word probe represents any fᵏ z, including z. A map already known to be an abstraction that takes an arbitrary word to a word can be forgotten down to that property for further compositions. The final test requires two abstractions and a word. In all interpreters λz.a z is simplified to a only for a proved abstraction, which needs just β. Ordinary numeral powers, the exact-small or modulo-12 counters and finite orbit skipping use the same rules as [note 43](43-six.md).

## Other tail rules

[Structural checks](../families40.py) combine several earlier inductions. As usual use n≥2 and verify 0 and 1 independently.

* **Long clocks.** A nonempty product of indices of application trees on M is at least n. At least n appends of M consume Kⁿ M or Rⁿ M by peeling or [depth descent](51-depth.md). D also consumes Kⁿ M. After exhaustion these operations preserve numericality. For X built from M by repeating X ↦ λb.X (b X) or X ↦ λb.b X X, the first D gives a numeral by the pair invariant below.
* **Words at I.** In [the word calculus](65-census37.md) write A b f=b (M f), B b f=M (b f). A nonempty composition word containing A or B retains a translation when acted on by a numeral or another word. M repeats the right word, and A and B append or prepend M. Thus self-application preserves this property. Acting on I, copies of M first preserve I, the first A or B gives M, and every remaining letter preserves numericality.
* **Ranks.** Extend [right-rank induction](51-depth.md) by allowing I, C₁ and K M at level zero. All blocks are abstractions, so C₁ acts like I here. K M on the left gives M, and on the right is preserved by a numeral. The result rank is at most the right rank. If the right argument is a numeral of index ≥2 the result is also one. These weaker conclusions still prove the induction because intermediate ranks can only drop. Forming a new constructor over a lower object and optionally applying that object to the constructor stays in the class.
* **Pairs at I.** Require X N and X (X^[k]) numerical for every large numeral N and every positive k, including the single X. A numeral and K M are valid seeds. For Y b=X (b X), Y N=X (X^[index(N)]), Y X=X (X X), so every power of Y sends X to a numeral, proving the second assertion for Y. For Y b=b X X, Y N iterates X from X, and Y (Y^[k]) applies Y repeatedly to X, then supplies X. In detail Y X=(X X) X is a power of X and Y on a power of X again produces a power of X. The final X gives a numeral. Both updates send I to X X. Equal syntax in both operands certifies a self-pair.

[The divergence replay](../div40.py) checks 53 and 77 proofs from lambweh. It can use a closed weak-head diverger directly as the operator with any input, or underneath a single unused input binder. The other proofs verify a head or full-normalization goal of the applied program. The same-reduct transfer uses a checked representative. These procedures are sufficient tests. Limits on time, recursion, abstract states and expression size confer no verdict.

## Using and reproducing the data

The [39-bit](../results/39) and [40-bit](../results/40) directories contain a byte per program, compressed with gzip. The byte indexes labels.csv. The zero-based offset is the rank in blc.generate order. The extra ledger resolutions.csv covers every initially open program. The lookup command below prints rank, verdict, proof rule and input. For positive verdicts the input generally gives a tail threshold. For open rows it is empty.

    python3 ranges.py lookup 000101011001011000000110110001100011010

[Range enumeration](../ranges.py) uses the existing exact counts to skip whole subtrees. At an application the right-subtree count is the width of one row of the Cartesian product. Quotient and remainder locate the two children. Only small subtrees need materializing. On goblin the first 13,740,338 rows at size 39 were also compared against the original generator and classifier, including the encoded terms. All matched.

Run these commands on goblin with assertions enabled and [lambweh at c14ede91](https://github.com/rain-1/lambweh/tree/c14ede91e3620163afc5ed3e2789ea8fa829404a). The restore command checks and extracts the published divergence certificates before rebuilding the ledger. The optional command `python3 div40.py ../lambweh search 39 40` rediscovers applied-program proofs. The operator proofs came from the earlier all40.jsonl working census and are included in the published bundles.

    python3 ranges.py 39 40
    python3 census40.py prepare 39 40
    python3 div40.py ../lambweh restore 39 40
    python3 resolve40.py refine 39 40
    python3 resolve40.py publish 39 40
    python3 div40.py ../lambweh replay 39 40
    python3 -m unittest discover

The proofs here combine mathematical arguments with executable case checks. There is no proof-assistant verification. Search budgets can affect which sufficient check fires. The [previous record atlas](75-atlas37.md) and growth comparisons remain unchanged.
