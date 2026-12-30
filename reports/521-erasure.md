# 521. Which arguments survive erasure?

**Rank 24667191 is solved.** On odd inputs the program returns a numeral. On positive even inputs it diverges before exposing a lambda. On the first nontrivial odd input the score is strictly between towers of nine and ten threes. The same choice of whether to erase or retain a recursive call led to an [exact finite set of failures](527-slot.md) in a different program and [a strict comparison of five running maxima](528-triangle.md).

The new methods exclude **57 of 236** at 38 bits, including the first twelve ranks, and **1,212 of 5,089** across 38–41 bits. These are survivors from [one particular pool](495-unrouted.md) after [520](520-seal.md).

| Bits | Entering | First six methods, with matrix | Extra triangle proofs | Total excluded | Remaining, with BLC and ordinary syntax |
|---:|---:|---:|---:|---:|---:|
| 38 | 236 | [53](../results/round521/matrix38.csv) | [4](../results/round521/proofs528.csv) | 57 | [179](../results/round521/after528-38.csv) |
| 39 | 467 | [118](../results/round521/matrix39.csv) | 0 | 118 | [349](../results/round521/after528-39.csv) |
| 40 | 1,232 | [291](../results/round521/matrix40.csv) | 0 | 291 | [941](../results/round521/after528-40.csv) |
| 41 | 3,154 | [746](../results/round521/matrix41.csv) | 0 | 746 | [2,408](../results/round521/after528-41.csv) |
| **Total** | **5,089** | **1,208** | **4** | **1,212** | **3,877** |

[Current counts](../results/round521/frontier.csv) · [Previous round](514-operators.md)

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction without η. Only a literal $C_j$ scores j. We ask whether the maximum score through input N, starting at $-1$, eventually exceeds every total computable function. An exclusion gives a computable upper bound. It suffices to bound the hits from a fixed cutoff onward, take a bounded maximum and allow one constant for the finite prefix. In particular a program can be excluded while its exact normalization domain remains unknown.

Across the original 65,055,964 unrouted programs of sizes 38–46, the cumulative counts become 46,519,801 excluded and 18,536,163 remaining. Sizes 42–46 and the separate [review pool](../results/wild/review.csv) have not been screened with these new methods. Our smallest proved universal record remains [93 bits](499-shorter.md).

## The first surviving argument

Write $K a b=a$. The first program is

~~~text
00010001101001100001100001011101110110
λm.(λa.a a) (m (λa.a (λb.a m a)))
~~~

Let $F x=x(K(x M x))$ and $Q_i=\lambda z.F^{[i]}z$. We want $Q_n Q_n$. When F receives a numeral it creates a constant function. When it receives a constant function it erases the entire new computation. When it receives a power of itself the choice depends on the parity of the exponent.

* For odd n the generated constant discards the recursive call. The exact score is $H_n^{[(3n-1)/2]}(n)$ where $H_n(t)=t^{n^t}$.
* For positive even n the generated numeral **retains** the call, multiplying its exponent. The first step at two replaces a call of index 2 with a demanded call of index 32. The index remains even, so the same proof repeats forever.
* Zero returns the identity, a nonnumerical miss.

[The proof and its generalization to any number of wrappers](522-capture.md) distinguish the exact hand result from the automatically discovered tail classifications. In fact the older methods [516](516-alternate.md) and [517](517-demand.md) could each prove a different half. Combining them by input class already solves the tail. The larger gain came from following the remainder of **each generated count** through exponentiation, multiplication and erasure.

## Seven ways of answering the question

| Method | Independent 38-bit proofs | All four sizes | Exclusive among first six |
|---|---:|---:|---:|
| [Remainders and constant captures](522-capture.md) | 16 | 675 | 645 |
| [Transporting the pending arguments](523-force.md) | 2 | 89 | 41 |
| [Lazy recursive grammars](524-algebra.md) | 14 | 222 | 185 |
| [Protecting every possible survivor](525-survive.md) | 1 | 9 | 7 |
| [Projection clocks](526-square.md) | 15 | 239 | 108 |
| [The position of a copied argument](527-slot.md) | 18 | 168 | 37 |

These six methods were run independently on every row. There are 1,023 cases with one success and 185 with more than one. [The seventh rule](528-triangle.md) was developed on the resulting 3,881 survivors. It recognizes the two possible bracketings of a three-variable application in a family of iterators. Its four additional proofs are counted separately.

**275 programs have both infinitely many positive hits and infinitely many weak-head divergences.** For 110 of them the residue table describes every outcome from input 12 onward using just these two alternatives. Those counts come from the positive numeral and divergence labels in the first method. They are lower bounds within the incoming pool.

The [feature controls](../results/round521/controls.csv) rerun a method with one feature removed on each of its previously successful inputs. The following losses remain even when all other five methods are available.

* Restricting numerical clocks to parity loses **454** exclusions. Combining only the old parity methods in place of the first solver loses 596.
* Removing shared addresses for captured arguments and power bases loses **135**. Forcing all applications in the lazy grammar loses 40.
* Disabling early analysis under an erasing binder loses **40**. Removing the recognition of argument routing from the stack search loses 27.
* Removing the protected transfer rule from the fourth method loses **7**. One of those programs builds a chain of length $2+2^{256}$ at input two but ends it with the wrong argument.

These deletions overlap. They measure losses at the recorded search limits, without looking for gains on previously unsuccessful rows. [Full six-way comparison](../results/round521/summary.csv)

## Three structural surprises

**An exact clock.** At [rank 24667229](526-square.md) an eraser consumes one layer of a recursive operator while the pending work grows. The second phase visits successive projections at times $1,4,9,16,\ldots$. The result at every positive n has $2n+3$ binders and returns the middle one.

**Three isolated failures.** [Rank 24669293](527-slot.md) diverges at weak head exactly at 4, 12 and 28. The erasing stack returns to the one position that reactivates the recursion exactly when $n+4$ divides 32 for positive even n. Every other input normalizes, yet none scores. Adding four bits to the outer iterator produces two more isolated failures. There is a dedicated recognizer for the whole family.

**The cost of one pair of parentheses.** [Ranks 24688147 and 24688160](528-triangle.md) update a by $\lambda b.b(a b)$ and $\lambda b.b a b$ respectively. One returns a tower and one returns the input unchanged. The proof gives a strict ordering of five 38-bit running maxima for every cutoff from four. The program diverging on positive even inputs still wins.

## Reproduction and limits

From the repository root run

~~~sh
python3 -B -m unittest test_capture522 test_force523 test_algebra524 test_survive525 test_square526 test_triangular528
python3 -B round521.py -j 4
python3 -B controls521.py
python3 -B triangular528.py
python3 -B slot527.py
~~~

[The main driver](../round521.py) checks the source against its zero-based rank, reparses the BLC, compares the printed lambda term and requires all six methods to abstain on the universal control. [The controls](../controls521.py) measure the feature deletions. [The follow-up](../triangular528.py) reads the intermediate `open` files and produces the final `after528-` lists. All three compare against tracked data byte for byte by default. Use `--write` only to regenerate the tables. [The last command](../slot527.py) prints exact finite exceptions for the matching two-clock programs.

The general proofs are mathematical and the implementations have executable checks. This round has no Lean certificates. A blank cell records abstention. The next two open ranks, **24695209** and **24695231**, exchange a captured operator with an erasing closure. They are a natural test of whether the triangular calculation can survive that swap.
