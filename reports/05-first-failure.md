# The first jump in the first-failure function

For a closed program F let d(F) be the least natural n such that F Cₙ lacks a full beta-normal form. Exclude total programs. Let D(b) be the maximum d(F) among the remaining programs of **at most** b BLC bits. The maximum of an empty set is undefined.

| Budget b | D(b) | Reason |
|---|---:|---|
| Below 18 | undefined | All total |
| 18 through 23 | 0 | Every non-total program fails everywhere |
| 24 | 2 | Unique maximizer, defined exactly on {0,1} |

Thus the maximum jumps over one even though three programs first fail at one. These are computer-assisted results about full normalization. The answer would change if we only tested weak head.

## Exhaustive proof

The [atlas](../results/atlas.csv) contains 19,048 distinct closed programs through 24 bits. The [replay](../first_failure.py) parses and re-encodes every program, checks uniqueness and the size bound, then compares the cardinality with the disjoint grammar count in [note 1](01-totality.md). This establishes coverage without relying on row order.

For 19,011 programs the checker repeats the recorded positive-input proof using [note 4](04-invariants.md) and checks the actual size at zero. [All 37 exceptions](../results/failures.csv) have exact initial-segment domains. There are 33 empty domains, three singletons and one pair. In particular, within this budget the first failure always predicts all later failures. The [one-hole example](03-domains.md) precludes extrapolating this observation to arbitrary sizes.

## Why the negative proofs work

[The head search](../domains.py) can first contract identity applications anywhere, by confluence. If F alone has an infinite weak-head computation then F applied to any argument does too. Otherwise put an arbitrary opaque argument on its stack. Never inspect that argument. Open unapplied lambdas with fresh rigid variables. Identify these variables for comparison since the machine stops at any variable and never tests variable equality.

An exact return of the operator and operand list permits indefinite repetition, even if more lambdas were opened. A return with additional trailing operands works when no lambda was opened during the segment, since then the old computation never inspected beyond its original stack. Opening alone strictly removes syntax, so an infinite run must do infinitely many head contractions. By the head normalization theorem this excludes a full normal form. This search proves all 33 empty domains.

The four mixed programs can be checked by the following rules.

* For λn.n U where U diverges at weak head, zero returns identity. At positive n the result under the remaining binder has U at the head. The instance here is λn.n Ω, encoded as 000110010001101000011010. It reaches weak head even on positive inputs.
* Write Tₖ = λx.x … x with k ≥ 2 copies, left associated. For Tₐ (Cₙ Tᵦ) at positive n, write U = Cₙ Tᵦ. Contract to a spine beginning U U. This prefix gives b-ary copying iterated n times on U, containing U U again after reducing the innermost copy. For Cₙ Tₐ Tᵦ the innermost application Tₐ Tᵦ produces Tᵦ Tᵦ as a prefix, which repeats. These positive instances are nonerasing, so the infinite reductions exclude normal forms by the lambda-I theorem used in [note 3](03-domains.md). At zero the respective results normalize to identity and Tᵦ.
* The unique champion is **000101100001100001101010**, or λn.n (λx.x δ) n with δ = T₂. The iteration appends n copies of δ to Cₙ. At zero and one we obtain C₀ and δ, of sizes six and eight. At n ≥ 2 the prefix Cₙ δ δ diverges at weak head as the nested duplications keep exposing δ δ. Extra arguments cannot rescue it. The same conclusion holds replacing δ with any Tₖ, by the same head expansion.

## Turning growth into late failure

There is a cheaper construction when we only care about the first failure and allow every later input to diverge. Given any closed B reducing to Cₘ, put

    K = λa b.a       δ = λx.x x
    L(B) = λn.n (λx.x δ) (B K).

Cₘ K reduces to λx y₁ … yₘ.x, even for m = 0. The first appended δ fills x and the next m applications each remove one unused binder. The next creates Ω. Thus

    s(0) = 3m+4
    s(n) = 8+2(m+1−n)     for 1 ≤ n ≤ m+1
    d(L(B)) = m+2.

The added bits are 2 for the outer lambda, 4 for two applications, 2 for n, 14 for λx.x δ, 2 for the seed application and 7 for K. This gives D(|B|+31) ≥ m+2.

Taking B = G₁ C₃ from [note 2](02-growth.md) gives the 72-bit example below.

    000101100001100001101001010001011000011010100000011100111001110100000110

Consequently D(72) ≥ (27^27)^(27^27) + 2. No optimality is claimed at 72. Its defined positive outputs shrink by two bits per input until it fails.

## Reproduction

On goblin run python3 atlas.py, python3 first_failure.py and python3 -m unittest -v. The last checks the delay formulas on small m and tests the two copier families. The replay relies on the Python implementations. No timeout serves as a negative certificate.
