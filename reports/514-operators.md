# 514. What if the transition builds a new operator?

**186 of the 422 remaining 38-bit programs now have computable upper bounds on their running records.** The new methods exclude 5,215 candidates at sizes 38–41. The first fifteen 38-bit ranks in the incoming list are among them. One of the excluded programs is a particularly good reason to keep studying this side of the search. Its only score is a [tower of 28 threes](519-maps.md).

| Bits | Entering | First five methods, with matrix | Transfer rule added | Still open, with BLC and lambda syntax |
|---:|---:|---:|---:|---:|
| 38 | 422 | [183](../results/round514/matrix38.csv) | 3 | [236](../results/round514/after520-38.csv) |
| 39 | 965 | [496](../results/round514/matrix39.csv) | 2 | [467](../results/round514/after520-39.csv) |
| 40 | 2,780 | [1,545](../results/round514/matrix40.csv) | 3 | [1,232](../results/round514/after520-40.csv) |
| 41 | 6,137 | [2,974](../results/round514/matrix41.csv) | 9 | [3,154](../results/round514/after520-41.csv) |
| **Total** | **10,304** | **5,198** | **[17](../results/round514/proofs520.csv)** | **5,089** |

These lists continue [507](507-counter.md) and [513](513-repeat.md). They belong to the [unrouted pool](495-unrouted.md), which originally contained 2,803,829 programs at these four sizes. Across sizes 38–46 the corresponding count is now 46,518,589 excluded out of 65,055,964, with 18,537,375 left. The larger sizes and the [separate review pool](../results/wild/review.csv) are unchanged. The smallest proved universal record in this project remains [93 bits](499-shorter.md). There is no new minimum-size theorem here.

## The question

Give P the free input $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Score k only if full normal-order β reduction produces a literal $C_k$, without η. Write

$$
 R_P(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).
$$

Could this record eventually exceed every total computable function? To exclude P it suffices to find a total computable bound on all numerical hits from some cutoff onward. Take its bounded maximum through N and include one fixed constant for earlier hits. The existence of that finite constant suffices even when its value is unknown. A score bound, a proof of normalization, a proof of divergence and an exact domain calculation are distinct conclusions. The common guarantee in the table is just the record bound.

## How to describe a loop that writes its own next instruction

Imagine trying to follow $X_{i+1}=F X_i$ by looking for a repeated operator. A new closure can capture the entire previous state on every turn. Repetition of the concrete operator may never occur. The proofs below each discard different information.

1. **[Compile a new composition](515-factory.md).** A step can compute a word, then emit a composition containing arbitrarily many copies of it. Prove closure by induction on a pair of heights. The height may increase again at the next step. At rank 32067617 a self-application produces $n^n$, erases it on the next step and visits a succession of projections at steps $2,4,7,11,\ldots$.
2. **[Induct on what an operator does to one class](516-alternate.md).** Assume a fresh symbol maps numerals to numerals, or carries a failing call. Symbolically run one update and check that the new operator inherits that property. This covers the first eleven 38-bit entries. At 40 bits a numerical example appends a different number of arguments at every call and scores $2^{32}$ on input two.
3. **[Check that the next call is demanded](517-demand.md).** Guess a set of calls, then remove those that fail to force another member. A delay allows the operator to return a lambda before the recurrence becomes visible. Rank 24639935 gives a lambda immediately at every input and lacks a head normal form on every positive input.
4. **[Infer the closure grammar itself](518-flow.md).** A new lambda contributes its code and the classes of its captured arguments. Applying it can create more productions. Merge names in the search, then check every resulting obligation with no truncation. At rank 32117783 four power obligations suffice for a score cap. A sharper argument collapses a stack of length $2n^2$ to a cycle of length three.
5. **[Calculate with reversals](519-maps.md).** The multiplication table of two stacks of reversals is a subtraction with a one-unit correction. At rank 24668870 this explains why a program that scores $3\uparrow\uparrow28$ on input three never scores again.
6. **[Transfer a protected argument](520-seal.md).** The first survivor after the five-way run passed its argument through an unknown operator. A grammar closed under application proves that every member protects the argument given one more operand. This resolves rank 24666856 on every input, including zero, without assuming the program normalizes.

## Which ideas earn their keep?

Run the first five independently on **every** incoming source. An exclusive success means no other one of those five returned a proof. Of the 5,198 exclusions, 2,989 have one method, 1,899 have two and 310 have three. The sixth rule was developed on the residual list and is measured separately.

| Method | 38 bits | Exclusive at 38 | All four sizes | Exclusive across sizes |
|---|---:|---:|---:|---:|
| Word factories | 27 | 20 | 697 | 540 |
| Inherited operator behavior | 84 | 46 | 1,392 | 489 |
| Demanded calls | 43 | 8 | 2,571 | 806 |
| Closure grammar | 86 | 46 | 2,879 | 1,100 |
| Maps and reversals | 8 | 5 | 178 | 54 |

[Final counts](../results/round514/frontier.csv) · [Five-way comparison](../results/round514/summary.csv) · [Feature controls by size](../results/round514/controls.csv)

A second experiment removed one capability at a time and reran the affected method on its own successes. The last column counts old proofs that disappear even with the four other methods available. This measures **loss of existing coverage** at these budgets. It does not measure new successes that a different search order might find on formerly open rows. Losses across different experiments can overlap.

| Capability removed | Lost by method | Lost from five-way union |
|---|---:|---:|
| Closure search policies after the first | 1,913 | 633 |
| Inheriting a failing call | 626 | 381 |
| All factory instructions | 393 | 344 |
| Delaying a demanded call | 349 | 95 |
| Higher arrow classes in the word compiler | 80 | 72 |
| Numerical induction on the new operator | 88 | 72 |
| Computing the token inserted by a factory, retaining direct copies | 62 | 55 |
| Extra observations in the inherited behavior search | 150 | 46 |
| Reversal powers as a separate class | 44 | 19 |
| Adjusting one numerical clock | 113 | 13 |
| Recognizing reversal of a pure term | 9 | 6 |

The closure grammar has the widest reach here. The factory rule covers a particularly distinct set. Of its 393 losses, only 49 can be recovered by the other four methods. This favors keeping both a finite description of possible calls and an algebra for constructing new ones. The first still-open 38-bit source, rank 24667191, builds an operator that discards its own argument and reuses a captured self-application. The nonerasing transfer proof cannot directly handle that erasure.

## Reproduction

Run from the repository root with Python. The default commands compare against tracked files byte for byte. Use `--write` on the three analysis commands only when intentionally regenerating the tables.

~~~sh
python3 -B -m unittest test_factory515 test_alternate516 test_demand517 test_flow518 test_maps519 test_seal520
python3 -B round514.py -j 5
python3 -B controls514.py
python3 -B seal520.py
~~~

[The driver](../round514.py) reconstructs the source from size and zero-based rank, reparses the BLC and compares its printed term. It checks all five methods against the 93-bit positive control. [The controls](../controls514.py) measure the deletion experiments. [The follow-up](../seal520.py) consumes the intermediate `open` lists and writes `after520-` lists. Its own tests also require abstention on the positive control. A blank is an abstention. The labels identify successful proof searches that can be replayed from the source. These are mathematical arguments and executable checks, without Lean verification in this round.
