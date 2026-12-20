# Two interacting classes force a self-application

Cases 158, 173 and 186 in [the 41-bit list](../results/cases41.csv) start from X₀ = K M, where M = Cₙ and K a b = a. Put Xᵢ₊₁ b = E(Xᵢ,b) and ask for the full β-normal form of Xₙ M without η. Write B for divergence under weak head reduction, which stops at the first exposed lambda. L means divergence upon receiving any one argument.

| Case | E(x,b) | Certified observation |
|---|---|---|
| 158 | b x x (b b) | B at n = 3 |
| 173 | b x ((b b) x) | B at n = 3 |
| 186 | b (b (x x) b) | L at n = 2 |

B precludes any normal form. L already excludes Church numerals, since Cₖ I always normalizes. We do not infer B from L. The witnesses need not be the earliest failures.

## The new feature

[Note 106](106-tables.md) used a class and its powers. Here [strict41.py](../strict41.py) searches for **two classes H and J** that interact through application. Both are strict, so a divergent argument forces divergence. J applied to J must diverge. H can mediate the passage from one level to the next.

Use U for no information, N for a class containing every numeral of index at least two, C for functions sending any argument into N, and ID for a class containing I. These are specifications, so membership in N alone does not assert numericality. In particular a divergent term satisfies every specification.

The common table has the following rows. Omitted entries give U.

* B and L give B on every argument. U gives U.
* N takes B or L to L, and fixes N, C, H, J and ID.
* C gives N on every argument. ID returns the argument's class.
* Both H and J take B to B and N to N. H H gives N and J J gives B.

Complete the two rows using the following choices.

| Case | H C | J H |
|---|---|---|
| 158 and 186 | N | N |
| 173 | C | H |

All these rows are idempotent under composition as maps on the eight labels. Consequently iterating any of them at least twice gives the same row. This is the reason N can fix the function classes. For L or B the iterated function sends everything to B, which proves L.

## Checking the levels

For 158 the first function is b ↦ b C C (b b) in class notation. Substituting B, N, C and H gives B, N, N and N, the four obligations of H. Thus X₁ satisfies H. Next b ↦ b H H (b b) sends B, N, H and J respectively to B, N, N and B. This proves J for X₂. The original expression at level three now has class

    N J J (N N) = J J N = B.

For 173 the first function b ↦ b C ((b b) C) takes B, N, C and H to B, N, C and N. The second b ↦ b H ((b b) H) takes B, N, H and J to B, N, H and B. Again the first two levels satisfy H and J. This time the last step is

    N J ((N N) J) = J J = B.

In 186 we have C C in N. The first map b ↦ b (b N b) sends B, N, H and J to B, N, N and B, so X₁ already satisfies J using the first table. Then

    N (N (J J) N) = N (L N) = N B = L.

This last line explains why it is important to keep the delayed result.

## Why these are proofs

Interpret the rows by the finite observation budgets of [note 106](106-tables.md). At budget zero every term satisfies every label. At budget k a functional row makes its promises on arguments of each smaller budget j. Application must spend a positive number r ≤ j+1 of head contractions to reach the result at budget j+1−r. B separately means absence of a WHNF in fewer than k contractions. Thus introducing a lambda buys exactly the step required to check its body at lower budget. Self-referential row conditions are justified by induction on budget. At every budget, a row that was checked this way can be used as an application rule. Idempotence supplies the numeral-introduction step as above.

The search tests 104 tables and tries witness inputs 2 through 6. At each successor it checks H or J on every constrained column using the preceding level's specification. For the last step it directly tests the actual final arguments. An unrecognized abstraction is given U. The table need only prove a rejection. It cannot certify termination. Twenty-two expressions received direct divergence proofs and one received a probe proof in [round 11](../results/round11.csv). Parameters give the number of final arguments and the zero-based table index.

Run `python3 -m unittest test_round11.Mathematics.test_negative` and `python3 round11.py`.
