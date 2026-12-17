# One missing input

Study the domain of F on Cₙ = λf x.fⁿ x, n ≥ 0, under full beta-normalization. Once an input halts, score its unshared BLC bits. Here δ = λx.x x, Ω = δ δ and I = λx.x.

## Three mixed programs in the census

The [atlas](../results/pilot/atlas.csv) found these three witnesses at 24 bits. Each formula below settles its entire domain.

| BLC | Function | Defined inputs and scores |
|---|---|---|
| 000100011010011000011010 | λn.δ (n δ) | 0 gives 4 |
| 000101100001101000011010 | λn.n δ δ | 0 gives 8 |
| 000101100001100001101010 | λn.n (λx.x δ) n | 0 gives 6 and 1 gives 8 |

For the first let U = Cₙ δ. At positive n, δ U gives U U, then n nested applications of δ to U. This contains δ U again. All these terms are nonerasing for positive n, so an infinite reduction inside them rules out normalization by the [lambda-I theorem](https://github.com/rain-1/lambweh/blob/c14ede9/reports/34-nonerasing.md). At zero U is identity.

For the second the result is n nested applications of δ to δ. At positive n the innermost is Ω and head reduction repeatedly duplicates the next inner expression until it reaches Ω. At zero we obtain δ itself.

For the third append n copies of δ to Cₙ as successive operands. At zero we have C₀. At one we have λx.δ x, reducing to δ. For n ≥ 2 the first two appended operands produce the second program's divergent head calculation.

More generally replace the final seed n of the third program by λx₁ … xₖ.x₁ for k ≥ 1. At zero the result is the seed. For 1 ≤ n ≤ k the result is δ under k−n unused binders. At k+1 we reach Ω and every longer spine also diverges. The first failures can thus occur arbitrarily late.

## Exactly one exception

Let B be any closed term normalizing to Cₖ. Use a Boolean as a function selecting one of its two arguments. Define

    True  = λa b.a                    False = λa b.b
    Z     = λn.n (λx.False) True
    P     = λn f x.n (λg h.h (g f)) (λu.x) I
    S     = λm n.n P m
    F_B   = (λb n.Z (S n b) (Z (S b n) Ω I) I) B.

The predecessor starts with λu.x. After j ≥ 1 iterations it holds λh.h (f^(j−1) x), by substitution. Applying I therefore gives the predecessor truncated at zero. So S computes truncated subtraction and Z tests zero. Both differences vanish precisely at equality. The selectors can discard the unused branch without evaluating it. Consequently F_B Cₙ reduces to I for n ≠ k and Ω at equality. Confluence excludes any normal form in the latter case.

Use B = G₁ C₃ from [note 2](02-growth.md). Its length is 41 bits, and the enclosing construction shares it by one lambda binding. The [261-bit program](../results/examples.csv) has output size **4 on every input except (27^27)^(27^27)**, where it diverges. This is a constructed example beyond the census. Its proof uses arithmetic and beta conversion, without evaluating that numeral.

Run python3 -m unittest test_atlas.Tests.test_domains on goblin for small cases. The negative samples use a head-loop checker. The all-input claims above rely on the proofs. There may be shorter mixed terms in the unresolved rows.
