# The eventual order of Church-input programs

[Interactive atlas](../results/growth/index.html) · [All laws](../results/growth/laws.csv) · [All placed programs](../results/growth/members.csv) · [Unplaced programs](../results/growth/unplaced.csv)

Download the HTML file and open it locally. It includes the formulas, membership lists, decoder and comparator. No server or internet connection is needed for comparisons.

For a program F that normalizes on every sufficiently large input, let f(n) count the unshared BLC bits of the full β-normal form of F Cₙ, without η. Only F counts towards the 29-bit program budget. The order is

    f ≻ g   iff   there exists N such that for every n ≥ N, f(n) > g(n).

We merge eventual equality of **sizes**. Different normal forms can have identical sizes. The 818 programs with finite or empty domain are listed in the [failure ledger](../results/failures.csv) and have no infinite tail to compare. [Note 27](27-numerals.md) explains why finite exceptions are allowed and how to filter the atlas by output shape.

## What is settled

Of 352,805 total programs, 348,111 have exact formulas and pairwise comparisons here (98.67%). This includes **every program with an infinite domain through 22 bits**. The first unplaced term has 23 bits. Another 4,694 total programs still need growth proofs. Results about maxima, layers and blocks below are relative to the placed subset. Additional programs may merge blocks or insert new layers.

| Law type | Distinct exact tail laws |
|---|---:|
| Constant | 37 |
| Nonconstant polynomial | 973 |
| Exponential polynomial | 254 |
| Other variable powers and sums | 861 |
| Periodic branches | 92 |
| Fast iteration templates | 30 |
| **Total** | **2,247** |

These are descriptive formula categories. Two polynomials with the same leading term can occupy different layers. Exponential polynomials are sums of polynomials times fixed bases raised to constant multiples of n. The variable-power category is a syntactic remainder. [Note 25](25-size-algebra.md) explains the classification engine and [note 26](26-ackermann.md) puts the fastest formulas alongside Ackermann rows.

For every law the formulas hold from n = 8 onward. That is a uniform bound for the identities. A strict comparison may become permanent much later. We prove the existence of a threshold without claiming to compute its minimum.

## Why there are two kinds of strata

Consider law 154, the 29-bit term `00010110010110000110001101010`.

    T x = x (K x)
    F n = n (n T n) n

For positive n, T alternates Cₙ and K Cₙ. On even inputs F therefore produces Cₙ Cₙ Cₙ and scores 5 n^(n^n)+6. On odd inputs it produces Cₙ and scores 5n+6. Compare with these two programs.

| Law | BLC | Eventual score |
|---|---|---|
| 155 | 00000001011110110110 | 5n+7 |
| 156 | 0000110 | 5n+8 |

Law 154 crosses both infinitely often. Yet 156 strictly beats 155. Incomparability is not transitive. Any single stratification forcing crossing partners together must sometimes put comparable functions together too.

**Blocks** implement the request to keep inseparable pairs together. Form an undirected edge whenever neither law strictly beats the other, including a tie on infinitely many inputs. Take connected components. Every member of a higher block beats every member of a lower one. Indeed, a law outside a component must compare the same way to both endpoints of every edge, or transitivity would contradict the edge. Propagating along paths proves the claim. This is the finest partition with complete strict separation between blocks.

The surprise is how much collapses. There are **286 blocks**. Block 1 contains 1,962 laws and 342,884 programs. Its range stretches from 4 to 5 n^(n^n)+10. Each remaining block has a single law. Block 2 starts at 5 n^(n^n)+12. Block 286 contains one program, with score 5 g₂(n)+6. Crossing chains can link functions whose sizes are extraordinarily far apart.

**Layers** retain finer distinctions. Assign a law the length of a longest strictly increasing chain ending there, starting at 1. There are **2,155 layers**. Every member of a layer is incomparable to every other member. Different layers may still cross. For this dataset every individual branch occurs as a standalone law, so the layer is also the rank of the slowest branch. The standalone laws up to that branch supply a chain of that length. On a residue attaining the minimum, no longer strictly increasing chain is possible.

Law IDs are lookup keys. They are not comparisons. In the CSV, join the law column of members.csv to laws.csv. Filter block or layer to get every member. Each row gives a shortest program and the number of programs realizing the law. Formula and branch rank lists start at residue zero.

## A six-way split from two tiny cycles

Law 145 is `0001011000011000011000111010`. Put S x = x (λy.y (K x)) and iterate it n times on Cₙ. The first step yields a list P = λz.z (K Cₙ) … (K Cₙ) with n arguments. Its size is 5n²+10n+4.

Applying S to P starts by applying K Cₙ to K P, discarding that operand. What remains is Cₙ followed by n−1 copies of K Cₙ. These toggle the value between Cₙ and K Cₙ. Thus odd n gives a two-cycle Cₙ,P and even n gives a three-cycle Cₙ,P,K Cₙ. Taking exactly n steps combines parity and position.

| n mod 6 | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Result | Cₙ | P | K Cₙ | P | P | P |

Two programs realize this law. It has no single polynomial degree describing both upper and lower growth. The same distinction is more extreme for law 154, whose branches are linear and a height-three power tower. This suggests studying how widely the slowest and fastest branches of one program can separate.

## Pair counts and the algorithm

The 92 branching laws have minimal periods 2 (50 laws), 3 (30), 4 (11) and 6 (one). Expand all laws to 12 residues. Each branch receives an ordinary strict rank by [symbolic comparison](25-size-algebra.md). Law A dominates B precisely when all twelve ranks are larger. Each single-residue threshold exists, so their maximum is a global threshold. A failing residue supplies arbitrarily late counterexamples.

| Unordered pairs of distinct laws | Count |
|---|---:|
| One eventually strictly larger | 2,502,164 |
| Each strictly larger infinitely often | 20,676 |
| One wins sometimes, with infinitely many ties | 541 |

Sort the vectors lexicographically. A boundary between consecutive blocks occurs exactly where every coordinate's prefix maximum is strictly below its suffix minimum. The component ordering proved above makes each block contiguous. For layers use the longest-chain recurrence over earlier, strictly smaller vectors. The engine uses no score samples to decide a comparison.

## Reproduction

Run on goblin in the repository root.

    python3 strata.py
    python3 verify_growth.py
    python3 -m unittest test_strata

The first command regenerates all files under results/growth. The second checks n=8 for each placement and extra residues for representative programs, using the normal-form counter with a 1,500-state budget. There were 316,808 exact matches, 25,183 budget skips and 8,423 symbolic-only skips. Counts here are checks, not unique programs. No measured disagreement occurred in the final run. The tests also reconstruct the order from shortest representatives, check the partition and count every pair. These checks support the mathematical proofs and Python implementation. There is no Lean verification.
