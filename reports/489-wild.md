# 489. Looking for fast functions among 11,777,147,297 programs

**We visited every closed binary lambda term at each length from 38 to 46 bits.** We screened for extreme numerical growth without a requirement of totality, a numerical result on the first input, or a proposed ordinal. From that scan we chose one mathematical question for closer inspection. Which programs appear to iterate an operation that itself acts on functions?

The most revealing comparison is [two adjacent 45-bit programs](493-swap.md). Both pass exactly the same high-order test. Exchanging the operands in one application separates a primitive recursive tower from a function beating every fixed polynomial level in ω. [A 46-bit feedback program](494-feedback.md) goes further and uses the result of a computation to decide how many times to transform the computation itself.

There are other kinds of interesting growth. [Two running maxima](490-raised.md) keep overtaking one another by more than N iterations of a quadratic-ordinal function. At [44 bits](491-reset.md) a program keeps resetting the argument to the original input yet still changes the degree of the ordinal with its input. And a separate [157-bit construction](492-universal.md) gives a record which beats every computable function. It would have looked unimpressive for its first two million inputs.

## Counting the search

We charge only the closed source P. Supply $C_n=\lambda f x.f^{[n]}x$ for every $n\ge0$. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. The running maximum at N starts at $-1$ and takes the best such k on inputs through N, ignoring both divergence and nonnumerical normal forms. This differs from closed-term BBλ and from measuring reduction length.

[Complete counts](../results/wild/summary.csv) · [Shortlist with decisions](../results/wild/routing.csv) · [Candidates for review with λ notation](../results/wild/review.csv)

| Bits | Closed programs | Passed first screen | Selected by higher-order test | Adjacent swaps | Awaiting review in selection |
|---:|---:|---:|---:|---:|---:|
| 38 | 38,071,898 | 844,875 | 80 | 2 | 0 |
| 39 | 70,125,402 | 1,618,582 | 238 | 1 | 10 |
| 40 | 130,880,047 | 3,031,386 | 316 | 8 | 9 |
| 41 | 242,222,714 | 5,822,352 | 887 | 9 | 54 |
| 42 | 452,574,468 | 10,979,194 | 1,262 | 40 | 55 |
| 43 | 840,914,719 | 20,958,305 | 2,832 | 46 | 223 |
| 44 | 1,573,331,752 | 39,528,539 | 4,127 | 126 | 296 |
| 45 | 2,933,097,201 | 75,319,410 | 9,024 | 169 | 797 |
| 46 | 5,495,929,096 | 142,557,946 | 14,504 | 479 | 1,099 |
| **Total** | **11,777,147,297** | **300,660,589** | **33,270** | **880** | **2,543** |

**Only the source enumeration and first screen are exhaustive over these sizes.** The 2,543 are open in the selected list. In particular **65,055,964** retained sources without a shorter reduct received no numerical route at all. These may include extremely fast partial functions. A global champion claim would require dealing with them, the other routes and the previous sizes too. The new list is independent of the [earlier 35–37 comparisons](488-jump.md).

## First screen, with a proof obligation instead of a speed threshold

The [native program](../wild44.cpp) reuses the [BLC grammar](../scan44.cpp) and [capture-avoiding contractions](../refine44.h). At size b with d available binders, emit the variable of that size if $2\le b\le d+1$, the abstractions from $(b-2,d+1)$, then all ordered applications with child sizes summing to $b-2$. Each application block is a Cartesian product in left-major order. This gives a zero-based rank without generating earlier terms. We split these ranks into consecutive half-open intervals with at most eight million sources each. All counters and rank arithmetic are 64-bit. The [Python audit](../wild_audit.py) checks the intervals against an independent [count and unrank implementation](../ranges.py).

The first screen has three reasons for setting a source aside. Each implies a primitive recursive upper bound on the running record. It is enough to reason about $n\ge6$ and absorb finitely many early hits into a constant.

| First applicable reason | Count |
|---|---:|
| Binder or constant | 4,183,451,597 |
| Bounded numerical observation | 2,177,485,545 |
| Impossible observation | 5,115,549,566 |
| No proof at this stage | 300,660,589 |

An unused input gives a constant term. An unused first numeral binder allows at most zero. Three leading lambdas left after the input exclude a numeral. The other tests use the following necessary observation with two fresh letters,
$$
P\,C_n=C_k\quad\Longrightarrow\quad P\,C_n\,f\,x\ \longrightarrow_\beta^*\ f^{[k]}x.
$$
This implication follows by normal order and confluence. It only goes one way. The extra arguments can mask a missing binder.

### The abstract evaluator

Run the original term first. On an inconclusive calculation try a β reduct obtained by up to twelve passes, stopping before accepting a result with more than 80 syntax nodes. No η contraction or test for failure at a small input occurs here.

* Values include an unspecified term, I, zero, a numeral with index at least six, a lambda with a captured environment, and a positive composition power with count at least six. A variable retrieves a binding. A lambda consumes an operand by extending its environment. Application to an opaque argument is allowed. Only a computation independent of its contents can contribute a definite result.
* A large numeral operating on I or zero preserves it. On another large numeral the index becomes the base on the right raised to the index on the left. Otherwise retain the operator and a repetition count. The corresponding term reduces to a lambda even if the operator is opaque.
* The two fresh letters are distinct. Track the bare x, a positive unary chain ending in x, a spoilt neutral term, and an f-headed application with one operand of uncertain shape. Applying f to x or a chain succeeds as a chain. Applying it to an unknown or uncertain chain stays uncertain. A known abstraction or a wrong rigid argument in this position spoils the chain. Applying x, a chain, a spoilt neutral or the uncertain f-headed application to another argument always spoils the result. Rigid heads cannot lose extra arguments. An unconsumed lambda in the final observation is a miss.
* For a power, seek a shape preserved by one step, inspecting up to five successive transitions. Equality checks tags and the whole shape of captured environments and instructions, ignoring numerical slots. A depth cap can prevent a match. If no match is available, forget everything before the last two updates and try those on an opaque operand. At least six updates are guaranteed. Unknowns propagate conservatively, and running out of resources never certifies divergence.

Why does an invariant shape give a growth bound? Give the numerical tags their actual counts, including the lengths of rigid chains and the exponents inside powers. A fixed shape carries a fixed finite tuple of integers. Leave opaque slots unconstrained. Induct on the successful abstract derivation. At a shape match the proof of **one** transition works for every realization of the shape, since it used only tags, syntax and the stated lower bound. Equal abstract addresses require no equality of concrete integers. The transition has a primitive recursive bound on all output slots in terms of the prior slots and the fixed captures, by the induction hypothesis. Majorize all of them together by a monotone bound using bounded maxima. Iterating this bound a known number of times is primitive recursion. In the suffix case the final bound is uniform over the unspecified prefix, since a needed observation of an opaque slot would give no proof. Every other rule uses projection, fixed arithmetic or a finite composition of earlier bounds. The abstract derivation is finite even when the number of concrete iterations is not bounded by the search fuel.

Consequently any successful index on the tail has a primitive recursive bound whenever a numerical observation is proved. Taking bounded maxima preserves this property. This argument makes no assertion about the cost of the discarded subcomputations or whether a particular opaque operand has a normal form.

## Where we looked next

Of the 300,660,589 survivors, 234,454,715 already had a strictly shorter β reduct. These can be studied at the lower budget. They can still be very fast. We looked for numerical iterations among the remaining 66,205,874.

The [second pass](../wild_mine.cpp) tries four successively more permissive choices of loop state. Starting with numeral indices N, form numerical functions $P=N\to N$, then transformers $T=P\to P$, then $T\to T$. A Church numeral can act as an iterator at each level. The search tries to isolate a step preserving the chosen state after peeling zero, one or two initial updates. Each attempt has 480 units of fuel. If the ordinary search fails, it tries even and odd cases separately, allowing an invariant for **pairs** of steps when the remaining count is even.

| Result of this search | Sources |
|---|---:|
| No route found | 65,055,964 |
| Routed at N or P | 1,116,640 |
| Routed at T or higher on at least one branch | 33,270 |

This is a **heuristic for choosing examples**. The search can select programs for which the other branch is completely unknown. It can miss numerical routines using more complicated states, or indeed different iteration counts of incompatible parities within one branch. We use **none** of these routing decisions as proofs of an upper bound or of numericality.

In [the archive](../results/wild/), `orders46.csv.gz` and its siblings give the 33,270 ranks with original and reduced BLC. The first screen code is 0 for each. The columns `plain,even,odd` give the levels 1 through 4, with 0 for missing or untried. We selected the rows where the maximum exceeds 2. The audit regenerates every one of these sources from its rank and independently checks the reduction. Of 880 pairs at consecutive ranks differing by an exchange of the children of one application, [one pair](493-swap.md) gave a particularly striking separation. `swap_with_previous_rank` marks the **second** member.

## What we can already explain

We went back to the original terms for a distinct [classification pass](../wild_audit.py). Here are all the method labels in [routing.csv](../results/wild/routing.csv), counted once per source. A single high-order route can often be replaced with a much cheaper mathematical description.

| Route | Count | Interpretation |
|---|---:|---|
| word | 17,152 | [Bound a word of operations](285-word-budget.md) |
| first-order | 8,620 | [Store numbers and numerical functions](491-reset.md) |
| precompose, constant, stable-seed, erase | 3,049 + 1,885 + 2 + 4 | [Eliminate a transformer from the loop](491-reset.md) |
| one-H-below, one-H-above | 6 + 3 | [Placement of one H](173-quadratic.md) relative to $J(n)=F_{\omega^\omega}(n)$ |
| R, reset | 1 + 1 | [Increasing degree even when resetting](491-reset.md) |
| pointwise, transformer | 1 + 1 | [Frozen and Live](493-swap.md) |
| readout, feedback | 1 + 1 | [Two uses of the same intermediate result](494-feedback.md) |
| review | 2,543 | [Open within this selection](../results/wild/review.csv) |

The `special` column in the summary counts eight examples singled out for comparison. Five of them give the following strict chain for $n\ge6$, with $L=F_{\omega^{n-1}}$ at this particular n.

$$
L(n)<\mathrm{Reset}(n)<R(n)<\mathrm{Live}(n)<\mathrm{Readout}(n)
<\mathrm{Feedback}(n)<L^{[6]}(n)<J(n).
$$

The other three are all the [known one-H winners](173-quadratic.md) above J, at 45-bit ranks 2573209081, 2578455278 and 2578589256. Only the middle one is strict at zero. All eight outrun every fixed polynomial level in ω. This is a selection of witnesses. Even the label `one-H-below` only compares with J and does not exclude beating every fixed polynomial.

The 2,543 open cases are convenient to inspect. The most serious blind spot is **the 65 million with no route**. A program that selects a different piece of code on each input could have a sparse, very powerful record. [The constructed universal example](492-universal.md) gives a concrete test of that possibility. To find smaller examples I would look for a repeated operation that builds and subsequently executes an instruction stream. Requiring a large hit at small n would lose precisely the kind of program we want to detect.

## Reproduction and checks

Use Python 3.10 or later, g++ with C++17 and gzip, from the repository root. Leave Python assertions enabled.

~~~sh
python3 -m unittest test_wild test_reset491
python3 wild_audit.py
python3 wild_swap.py
python3 universal492.py
python3 reset491.py
python3 raised490.py
~~~

The [tests](../test_wild.py) compare 20 windows of 16 ranks per size, including both ends, with the independent Python enumerator. They also check known large examples and test the impossible observations on small sources through 20 bits at input six where the bounded evaluator finishes. These checks complement the mathematical arguments. We have no Lean verification of this scan.

The first run used [two separate passes](../wild_scan.py) through size 44, then [one pass](../wild_fused.py) for 45 and 46. We replayed sizes 38 and 41 in the combined implementation against the original archives. To repeat the entire enumeration and compare counts, intervals and decompressed selected rows use the first command below. The last two commands illustrate how to keep **every** first-stage survivor, including those outside the selection, for a single size under `work/wild`.

~~~sh
python3 wild_fused.py --check --jobs 5
python3 wild_scan.py --jobs 4 38
python3 wild_mine.py --jobs 2 38
~~~

Without `--check` the combined scan writes the archives. Run `python3 wild_audit.py --write` to regenerate the three combined tables. The large intermediate streams can be reconstructed from their rank intervals and are omitted from Git.
