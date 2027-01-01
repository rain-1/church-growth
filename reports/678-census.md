# 678. The 33-bit search for a full round of diagonals

[The minimum-length theorem](681-ladder.md) · [14 remaining comparisons](../results/size678/rivals.csv) · [All 367 hard cases](../results/size678/comparison.csv) · [Replay](678-replay.txt)

**33 bits are necessary and sufficient** to beat both $A(A(A(n)))$ and $F_{\omega+1}(n)=A^{[n]}(n)$ eventually. The crucial witness was already in [the partial numerical notebook](277-feedback.md). Its failure at zero is simply a normal form of the wrong shape. In this experiment we can see the value of the four bits saved by allowing that answer.

On a free Church input $C_n=\lambda fz.f^{[n]}z$ score a closed program by the entire unshared BLC length of its full β-normal form, using normal order without η. Admit programs normalizing on every sufficiently large input. Compare at the same n. Use $F_0(n)=n+1$, $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$, $A(n)=F_n(n)$, and $F_{\omega\cdot2}(n)=F_{\omega+n}(n)$.

The 33-bit program H₁ wins against every shorter eligible program on **both** parities. It also wins against every other eligible program at exactly 33 **except possibly the 14** in the queue. It is not yet a certified outright champion. Any 33-bit witness for the next target $F_{\omega\cdot2}$ must be in that queue. [B](655-witnesses.md) supplies a 34-bit upper bound on the minimum length.

## Census at exactly 33 bits

| Pass | Primitive recursive ceiling | Other ceiling below $A(A(n))$ | Infinitely many failures | H₁ | Open after pass |
|---|---:|---:|---:|---:|---:|
| [Initial](../size678.py) | 1,755,440 | 534 | 0 | 0 | 5,933 |
| [Existing portfolio](../filter678.py) | 268 | 169 | 5,129 | 0 | 367 |
| [Automatic refinements](../results/size678/automatic.csv) | 106 | 26 | 97 | 0 | 138 |
| [Hand arguments](682-cases.md) and [ladder](681-ladder.md) | 74 | 15 | 32 | 1 | 16 |
| Deeper tail flow | 0 | 0 | 2 | 0 | 14 |
| **Total** | **1,755,888** | **744** | **5,260** | **1** | **14** |

Counts in the first four numeric columns are **new** decisions in that pass. They sum with the last open set to 1,761,907. At least 1,756,633 programs are eventually total. The 14 may include both ineligible programs and challengers. A label below the double diagonal need not be sharp. Four partial progression certificates in the automatic pass count as open until a stronger hand argument is available.

## What was enumerated

[The archive](../results/34/strict.csv.gz) supplies the source strings. We take all its exact 33-bit entries, reject duplicates or failed closed parse/encode round trips, and require equality with the independent grammar count `blc.count("bits",33)`. The strict yes/no column is carried for consistency checking only. A no there can mean nothing worse than returning the identity at zero.

For a source and its bounded forward β simplification we use the whole-answer theorem of [654](654-positive.md) and the [652](652-size.md) rules. Two shortcuts are worth specifying. A normal abstraction ignoring its argument has constant output. For a closed affine reduct, before the unique copy of the input fires, all other β contractions substitute at most once. Upon receiving its first argument the input can copy that argument n times. It contains no further input. Any ambient variables duplicated this way are rigid when normal order goes under those binders. All the remaining active binders are affine, including the numeral's second binder. Hence a linear node bound and a quadratic encoding allowance suffice. If the numeral never fires it already has linear size. The pretty-printer was extended for reducts with more nested binders than the short alphabet.

[Methods](../results/size678/methods.csv) includes the very easy programs as aggregate counts. [Frontier](../results/size678/frontier.csv) retains all 6,467 other sources, including the 534 already assigned a double-diagonal ceiling. The [ledger](../results/size678/ledger.csv) applies [tail flow](30-six-inputs.md), [demand](100-demands.md), the [fixed-clock test](673-seeds.md), [orbits](674-words.md), [arrow and collision rules](667-contracts.md), [passive templates](656-early.md), [erasure](661-first.md), [neutral contracts](662-second.md) and [seeded rules](663-seed.md). The [moving reset](278-reset.md) is excluded for genuine divergence on odd inputs from three, regardless of its huge successful values.

## The new proof searches

1. [679](679-recipes.md) reconstructs primitive recursive computations for the entire answer. It can certify some residue classes without certifying the others. It also repurposes a grammar of forced calls to refute full normalization and permits finite loops updating word maps while keeping their costs independent of word contents.
2. [680](680-questions.md) computes a set of simultaneous induction hypotheses by opening one more copy of the iterator. All 26 first successes require only two or three questions.
3. [682](682-cases.md) covers the remaining hand arguments apart from H₁. In particular [242](682-cases.md#a-return-missed-by-the-odd-residue-search) has an exact return to arithmetic after two steps. The extra binder in the intermediate state accounts for the nonnumerical odd answers.

4. On the final 16, [tail flow](30-six-inputs.md) with two guaranteed copies of the Church operator, call history of length two and variable forwarding proves **142 and 349** have no full normal form for any $n\ge2$. The graph closes after admitting the entire tail of possible Church bodies. This sharper divergence result comes from the same existing algorithm with a different search budget.

The [driver](../race681.py) indexes the [pending table](../results/size678/pending.csv) from one, stores the result of automatic search separately, and checks hand entries against [frozen source keys](../results/size678/manual.csv). A method records first success in this order. A representative is the tested term or an available forward reduct for the hand calculations. Some arguments use the original source directly. No finite timeout supplies a decision.

## What to try next

Two groups deserve different experiments. Rows 139 and 141 repeatedly square a binary operator. The old [141 analysis](288-square.md) rules out input four, which is **insufficient** here. A proof on an infinite progression would settle eligibility. Rows 359 and 360 share the exact outer shape of H₁, $(\lambda b.b(b b))T$. They move parentheses inside the update. A successful bound must read the residual operator itself when a round stops producing numerals. Neither resemblance supplies evidence of a win.

## Reproduction and limits

~~~sh
python3 -B size678.py 5
python3 -B filter678.py 5
python3 -B race681.py 5
python3 -B -m unittest test_size678 test_race677 test_seeds673 test_square670 test_knots664 test_first661 test_second662 test_seed663 test_words665 test_race666 test_race657 test_positive654 test_partial29.Partial.test_feedback test_demand517
git diff --exit-code -- results/size678
~~~

The [replay](678-replay.txt) used kbld.uk. The archive, earlier mathematical proofs and the [through-32 census](677-podium.md) are inputs. Full-size upper bounds and exclusions are computer-assisted mathematical results. The tests include finite attempts to falsify them, with inconclusive runs ignored. The handwritten arguments and the full census have not been verified in Lean.
