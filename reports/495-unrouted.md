# 495. Searching 65,055,964 programs for a universal running record

The [earlier scan](489-wild.md) could not find a numerical iteration type for 65,055,964 programs. They include self-application, erasure, genuine divergence, and programs that answer on only a fraction of their inputs. We tested **every one** of these sources and followed up most intensively at the smallest size.

* **45,729,926** have an exclusion from the same two automatic tests run over the whole set.
* At 38 bits further tests bring the coverage to **227,394 of 228,349** (99.58%). The [955 still open](../results/unrouted/remaining38.csv) include sources whose only observed answers are zero and sources without a single observed numeral.
* Overall we have excluded **45,791,285** in this set. We have **19,264,679** candidates left, available [by rank](../residual495.py) without repeating the enumeration. We have no proof of universality for any of them.
* Separately, we constructed a [94-bit interpreter](496-fold.md) and found a [93-bit version](499-shorter.md) by synthesizing an instruction for an open term. This lowers the previous upper bound of 157 by 64 bits.

These are results for one subset of [the original enumeration](489-wild.md). That project also has other open lists, including [2,543 higher-order candidates](../results/wild/review.csv) that were outside this experiment. Nothing here declares a champion at any size.

## What counts as a negative result?

Count the bits of a closed BLC source P, and supply $C_n=\lambda f x.f^{[n]}x$ at no cost. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. Track
$$
R_P(N)=\max\big(\{-1\}\cup\{k:0\le n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).
$$
We ask whether $R_P$ eventually strictly exceeds every total computable function. It suffices to give **any computable upper bound**. A primitive recursive bound on successful indices from a fixed cutoff onward is enough, even with no decision about what happens on earlier inputs. Their scores add at most a fixed finite constant. Take the bounded maximum of the bound through N and include that constant.

A program that normalizes on every input has a computable record, however enormous. More generally, if one can decide which inputs yield a numeral, one can compute the record by evaluating only the successful inputs. Thus a universal record requires an undecidable numerical domain. Irregularity alone need not suffice. [A period-60 candidate at 38 bits](498-period.md) led to a 54-bit construction whose domain is provably **not eventually periodic**, yet its scores are bounded by $n^n$.

## Uniform comparison

[Exact counts and digests](../results/unrouted/summary.csv) · [Deeper native run](../results/unrouted/deep.csv) · [Follow-up proofs](../results/unrouted/follow38.csv.gz) · [Final 32 changes](../results/unrouted/collapse38.csv)

| Bits | Unrouted | Excluded by uniform tests | Open after uniform tests | Open after follow-up |
|---:|---:|---:|---:|---:|
| 38 | 228,349 | 166,035 | 62,314 | **955** |
| 39 | 417,326 | 301,253 | 116,073 | 116,073 |
| 40 | 758,062 | 542,593 | 215,469 | 215,469 |
| 41 | 1,400,092 | 1,000,196 | 399,896 | 399,896 |
| 42 | 2,577,362 | 1,829,698 | 747,664 | 747,664 |
| 43 | 4,718,685 | 3,334,773 | 1,383,912 | 1,383,912 |
| 44 | 8,744,102 | 6,158,881 | 2,585,221 | 2,585,221 |
| 45 | 16,166,637 | 11,359,960 | 4,806,677 | 4,806,677 |
| 46 | 30,045,349 | 21,036,537 | 9,008,812 | 9,008,812 |
| **Total** | **65,055,964** | **45,729,926** | **19,326,038** | **19,264,679** |

We used the [period-one closure analysis with power rules](497-widen.md), mode 2, followed on failures by the first two [weighted graph policies](../path495.cpp) below. Counts credit the first method to succeed. They are **not independent coverage**. Of the 45,729,926 exclusions, 34,799,484 forbid any tail answer, 9,206,520 forbid positive tail answers, 20,216 give a positive finite cap and 1,703,706 give a primitive recursive bound. Each verdict is a sufficient condition. For example, a positive cap need never be attained.

## A graph that can count

Consider 38-bit rank 30029720.

~~~text
00010110000000010111100011001110100010
P m = m (λa b c.a (λd.c) (b c)) (λa.a)
~~~

Write T for the repeated instruction. On the identity, $T I b c=(\lambda d.c)(b c)=c$. This gives zero. On zero it gives one and on one it gives zero. Thus odd inputs give zero, positive even inputs give one, and zero returns I, which misses. The [old graph](487-spine.md) was designed to reject every possible numerical path. It must leave such a program open. The new graph instead reports **at most one** at every positive input, in 13 transfer tasks.

### Building the graph

1. Abstract all inputs at least $p+q$ by the grammar $M=\lambda f x.f^{[p]}B$, $B\to f^{[q]}x\mid f B$. Allow each use to choose independently. This includes every actual calculation on the tail.
2. Start the source with M on the operand stack. Push the right closure of an application and follow the left. A lambda consumes an operand if available. On a genuinely empty stack the first two lambdas introduce rigid letters f and x, in order. Any further exposed lambda is a miss. This checks the actual binders. It avoids mistaking I for one.
3. At depth two, a rigid f with exactly one operand moves to that operand with an empty stack and **adds one** to the path weight. A rigid x with no arguments at depth two is a successful exit. Every other rigid position is a miss. All other edges have weight zero.
4. Keep at most w stack entries and a bit for a nonempty hidden tail. On overflow forget only the oldest entry. If a pop requires a forgotten entry, abandon the proof. In particular f with no visible operands and a hidden tail could have exactly one argument, so that case also abandons the proof at depth two.
5. Associate each closure with a syntax position and a projected environment. At depth zero use the position alone. At depth one include the syntax of every live binding. At depth two include another level of those bindings. Variables forward their stored addresses. The projection uses a hash. Collisions can only **merge** addresses at the same syntax position. We preserve all distinct tuples of actual live addresses under the merged key, comparing those tuples exactly.
6. Each address has two finite lists, its captured tuples and the stacks with binder depths on which it is demanded. A new demand schedules every known tuple. A new tuple schedules every known demand. Consecutive syntax-only transitions are folded into one task. Stop with no verdict if the budget is exceeded.

The uniform policies $(p,q,d,w,\mathrm{tasks})$ are $(1,0,0,4,50)$ and $(2,1,1,6,120)$. The deeper run adds $(3,0,2,8,300)$, $(0,2,1,5,220)$ and $(1,1,2,12,900)$. We try source and β reduct, retaining only the source if the optional reduct is too deep for the live-variable mask.

### Why it bounds the score

Every concrete numerical observation gives a path to the exit with weight **exactly its index**. Induct on the finite observation. The grammar supplies the required length, the closure store includes the concrete binding tuple at each demand, and the visible stack and overflow bit preserve every arity fact used by a completed proof. At a rigid f the numeral has exactly one child to follow. This is the only counted transition. At x the whole numeral is accounted for. The proof needs no induction over divergent observations.

Discard components from which no successful exit can be reached. A positive edge internal to any remaining strongly connected component could be traversed arbitrarily often in the abstraction. Return unknown in that case. Otherwise all internal edges of those components have weight zero. Contract the components and compute longest paths to the exit in the resulting acyclic graph. The maximum bounds **all successful indices uniformly in n**. A graph with no successful path rules out even zero. The implementation uses Tarjan's algorithm and evaluates components when they close.

## Following through on the smallest size

The deeper pass uses mode 3 of [497](497-widen.md) and the five graph policies above. It leaves 36,762 cases. All of these also survived the uniform pass. The [next pass](../small495.py) checks the source ranks and simplifications and replays the following successful methods.

| Method credited | Additional exclusions |
|---|---:|
| [Regular grammar closed under powers](485b-grammars.md) | 10,564 |
| [Shape, data and arithmetic checks](283-minimum.md) | 10,637 |
| [Variants, word bounds and flow](302-census.md) | 11,574 |
| [Application tables and related tests](../frontier37.py) | 1,716 |
| [Lambweh weak-head flow](154-origin.md) on the closed source itself | 1,052 |
| [Stack graphs](487-spine.md) | 130 |
| [Additional residue and flow proofs](../close37.py) | 101 |
| [Demand flow](286-reject.md) | 1 |
| **Still open at this stage** | **987** |

For the Lambweh test, if the program P cannot expose even its first lambda, no $P C_n$ can be a numeral. The [flow checker](../head_models.py) validates the computed closure of the flow constraints. One proof covers every input. Method counts record the saved witnesses, with overlapping successes counted once.

The last step [eliminates iterations by proving symbolic fixed points](500-eight.md). It settles another 32 including all eight sources that reached the largest completed score in the short test. This gives the [current 955](../results/unrouted/remaining38.csv). Early scores only suggested a question. They were never used as exclusion criteria.

## Reproduction

The open ranks are available without running the search again. For 39–46, each gzip file in [the archive](../results/unrouted/) contains the number of skipped ranks before each open one, starting at rank zero. Each gap uses base-128 digits, least significant first, with bit seven set on every nonfinal byte. For 38 we use the final human-readable CSV. For example, to see the first ten at each of two sizes,

~~~sh
python3 residual495.py 38 39 --limit 10
~~~

For a full replay use Python 3.10 or later on Linux, g++ with C++17 and gzip. From the repository root, with assertions enabled,

~~~sh
python3 unknown495.py --jobs 3
python3 portfolio495.py --scan --deep
python3 residual495.py --check
python3 small495.py
python3 collapse500.py
python3 -m unittest test_path495 test_widen497 test_universal496 test_wild
~~~

Pass `38` to each of the first two commands to reproduce just the smallest size, omitting the third. The [stream generator](../unknown495.py) checks the first-pass counts for every rank interval and all six routing counts against [489](489-wild.md). We compared regenerated streams to the original two-pass extracts at 38–41, and independently regenerated the source and β reduct at every selected 38-bit rank in Python. The [portfolio driver](../portfolio495.py) compares counts and SHA-256 digests of the **decompressed** decision streams. Each row holds the rank, policy, reduct flag, upper limit and task count. Policies −4, −3 and −2 give the three closure verdicts in table order, −1 means open, and nonnegative numbers identify the weighted graph policy. A graph limit of −1 means no numerical exit. A limit of −2 is a placeholder for a non-graph row.

Use `python3 residual495.py --save` to rebuild the gap files after generating the decisions. The default [small-size replay](../small495.py) uses the archived proof choices, without discovery timers. A new search with `--discover` may find different proofs because the scheduling and budgets differ. Earlier proof methods and the [through-34 census](302-census.md) are reused with their original assumptions. These results have executable checks and mathematical arguments, without a Lean verification.
