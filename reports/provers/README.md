# Church Growth's automatic provers

**Eighteen guides to proving that a program works on infinitely many inputs and comparing the functions it computes.** Each chapter covers the representation, search procedure, mathematical argument, limits, implementation and a runnable example. The [research notebook](../README.md) preserves the discoveries in chronological order. This collection follows the proof techniques across different bit lengths.

For a short tour, start with [learning an invariant from observations](07-observations.md), [comparing towers by a change of variable](12-towers.md), [why running maxima still cross](15-records.md), and [how four bits beat any fixed seed tree](17-feedback.md).

## One program can answer four different questions

Let Cₙ = λf x.fⁿ x and let F be a closed binary lambda calculus program. Only F counts toward the program budget. Evaluate F Cₙ by full β-normalization without η. Count every occurrence in the unshared output. The original size function s_F(n) is undefined when no finite normal form exists.

| Question | What a positive answer requires | What can refute it |
|---|---|---|
| Totality | A full normal form for every n ≥ 0 | One input proved to lack a normal form |
| Strict numericality | The normal form is literally Cₖ for some k at every input | A wrong shape or divergence on one input |
| Eventual numericality | A numerical result on every input beyond a fixed threshold | Failures at arbitrarily large inputs |
| Strict record dominance over G | R_F(N) > R_G(N) at every sufficiently large N | Ties or losses at arbitrarily large budgets |

Here R_F(N) is the maximum of s_F(n) over 0 ≤ n ≤ N in the strict numerical atlas. There s_F(n) = 5f(n)+6, where f(n) is the returned index. **The atlas compares the largest output achieved so far.** Its order differs from both pointwise comparison and comparison of asymptotic ratios. A constant factor or even an eventual difference of one in the index can matter.

As a first example compare λn.n and λn f.n (λx.x f). The first returns Cₙ. The second returns λf z.z f … f with n arguments. Both sizes are 5n+6 at every input. Only the first always returns a numeral. No number of size samples distinguishes them. [Note 27](../27-numerals.md) also gives an example failing only at zero.

## I · Prove totality, shape or failure

| Chapter | Main proof idea | What it buys |
|---|---|---|
| [1 · Positive iterates](01-totality.md) | Establish that one image enters an invariant class | Totality even when outputs have arbitrary shape |
| [2 · Two binders and a unary spine](02-numerals.md) | Read the exact result grammar with rigid variables | Distinguish identity from one and recognize numerical tails |
| [3 · Divergent tails](03-tail-flow.md) | Treat every sufficiently large input as one recursive grammar | Exclude every full normal form on an interval |
| [4 · Shared finite evaluation](04-dag.md) | Retain small counts exactly and large residues symbolically | Prove whole congruence classes, sometimes after forgetting the loop prefix |
| [5 · Guarded cyclic applications](05-guard.md) | Guess how many operands force divergence and justify recursive calls by finite budgets | Catch loops that can first return lambdas |
| [6 · Depth and countdown](06-depth.md) | Compare a stack-building loop with a consuming loop | Prove termination by a decreasing measure and a finite boundary table |
| [7 · Inductive observations](07-observations.md) | Eliminate candidate facts until the survivors imply themselves | Prove only the behavior the final consumer needs |
| [8 · Stages and shared offsets](08-stages.md) | Prove evaluation finite, then saturate application tables | Handle repeated arguments and preserve distances between unbounded heights |
| [18 · Exact domains](18-domains.md) | Lift one divergent state through an arbitrary tower | Separate a sharp cutoff from infinitely many isolated failures |

## II · Extract and compare growth laws

| Chapter | Main proof idea | What it buys |
|---|---|---|
| [9 · Counting normal forms](09-size.md) | Differentiate a geometric sum to count binder shifts | Exact bit formulas without expanding the result |
| [10 · Arithmetic extraction](10-indices.md) | Execute one update on an arbitrary fresh positive index | Recover nested recurrences directly from lambda terms |
| [11 · Eventual signs](11-scale.md) | Cancel equal terms and compare logarithmic ratios recursively | Order sparse exponential sums exactly |
| [12 · Variable-height towers](12-towers.md) | Align iteration counts, preserve a power inequality or change variables | Separate huge loops and recognize exact identities |
| [13 · Nested races](13-races.md) | Analyze what the first two outer updates give the next inner loop | Compare clocks that depend on the previous answer |
| [14 · Moving arguments](14-transport.md) | Record where a changing function calls its predecessor | Turn a higher-order iteration into two scalar loops |
| [15 · Running maxima](15-records.md) | Compare shifted branches at matching input budgets | Preserve genuine crossings and recurring ties |
| [16 · Tree clocks](16-tree-clocks.md) | Read a Boolean and an arithmetic expression from the same tree | Decide totality, strict numericality and eventual order for an infinite family |
| [17 · Feedback levels](17-feedback.md) | Bound successive hierarchies by a two-call simulation | Prove that another feedback level beats any fixed seed enlargement |

## Three ways to follow a proof

**From one local failure to a whole domain.** Case 68 in the [original list](../../results/cases41.csv) returns a numeral at inputs zero through three. [Chapter 5](05-guard.md) finds an actual failure at four. [Chapter 18](18-domains.md) proves a fixed diagonal at height three diverges on every large input. The transfer costs two levels. That covers inputs five onward, leaving four as a genuinely necessary separate check.

**From a program to a record law.** Establish numeral shape, including zero and one. [Extract the index recurrence](10-indices.md). Compare its increasing branches using [eventual signs](11-scale.md) or [tower inequalities](12-towers.md). Prove monotonicity on the relevant tail and account for finite prefix peaks. Only then take the [record envelope](15-records.md). Records 112 and 113 have the same peak formula but different dates of arrival. Their comparison repeats `====BBAABBBB` forever.

**From a short proof to a faster function.** Compare [tree clocks](16-tree-clocks.md) and [feedback](17-feedback.md). Moving the tree from the iterator count to the seed changes how a hierarchy is constructed. In the 37-bit winner the output of one whole hierarchy-building calculation chooses the height of the next. A 41-bit relative iterates that winner. The [winner theorem through 38 bits](../84-ceiling38.md) and the [41-bit family comparison](../160-feedback-ladder.md) have different scopes.

## Which methods actually earned their place?

The [independent experiment](../161-reach.md) ran 37 numericality methods separately on 359 difficult simplified expressions. At 100 ms of CPU time per cell, 349 were recovered, 170 by just one method each. Every one of 27 columns had at least one sole win and together those columns covered the union. That gives the unique minimum for this run.

| Entry point | Kind of result on this sample | Wins | Sole wins |
|---|---|---:|---:|
| DAG counterexample search | Negative | 82 | 18 |
| Guarded applications | Negative | 77 | 6 |
| Orbit and induction by parity | Universal | 62 | 7 |
| Intermediate stages | Universal | 34 | 1 |
| Depth rules | Universal | 30 | 29 |
| Countdown | Universal | 16 | 16 |

The [matrix](../../results/reach/church.csv) includes unsuccessful attempts, timeouts and methods outside this selection. The ten initial misses were all recovered in a separate two-second [retry](../../results/reach/retry.csv). A wider panel changed the minimum set. Sole wins depend on the panel, competing searches and budget. The matrix measured numericality. Growth comparisons have their own [tower edges](../../results/order32/orbits.csv), [nested-loop edges](../../results/order34/races.csv) and [37-bit certificates](../../results/records37/certificates.csv).

## How to run and audit the examples

Use a recent Python 3 from the Church Growth repository root with assertions enabled. Each chapter contains one independent Python block. The record example reads the committed CSV. The examples require no census regeneration. In [BLC](../../blc.py), `00` introduces a lambda, `01` introduces an application, and variable i uses i+1 ones followed by zero. Python represents the nearest binder by `0`, a lambda by `(body,)` and an application by `(operator, operand)`. Applications associate left. Throughout the guide g^⟨k⟩(x) means k applications of g to x.

For a quick comparison of the two feedback levels in chapter 17, run

```sh
python3 feedback_ladder.py 01000110011001101000000101011011001101010 0100011001101000000101011011001101010
```

A failed search is unknown. A shape mismatch can establish rejection without settling whether the entire output normalizes. A tail proof needs its missing prefix checked before being called universal. A numericality proof can forget every index and therefore leave the growth comparison completely open.

The [complete 37-bit record ledger](../75-atlas37.md) combines automatic calculations with mathematical placements supplied by hand. Replaying a script can verify a table or reproduce an insertion without independently proving every comparison behind it. The guide identifies those boundaries. For proof difficulty, record the claim, input range, assumptions, certificate size and work to find and replay it separately. For additional regression checks use the following command from the repository root.

    python3 -m unittest test_round6.Examples.test_examples test_round11.Mathematics.test_consumers test_round13.Mathematics.test_guard test_round13.Mathematics.test_domains test_round14.Mathematics.test_stages test_integrate.MergeTests.test_transport

The [chronological notebook](../README.md) and [Lambweh companion](https://github.com/rain-1/lambweh/tree/master/reports/provers) provide further examples.
