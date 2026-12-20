# Case 101 needs a normalization proof to reach a loop

[Case 101](../results/cases41.csv) is `00010101011000011000000101101110110101010`.

    M = Cₙ                      Tₓ a b = b x a
    X₀ = M                      Xᵢ₊₁ = Xᵢ T_{Xᵢ}
    answer = Xₙ M M

**Theorem.** At n = 4, X₃ itself diverges under deterministic weak head reduction. This rejects the program even if arbitrary further updates or arguments follow. We make no claim here that four is the first failure.

Fix n = 4, q = 4⁴ = 256 and w = 4q = 1024. Powers are iteration. N denotes a Church numeral of even index at least four. All calculations use β contractions. We use three towers grown by the same operator A.

    A = T_M          U = A⁴ = X₁             B = T_U
    Eᵢ = A^i M       Zᵢ = A^i U               Fᵢ = A^i B

At positive height these are appenders. For any towers P and Q from this list,

    Pᵢ y = y M Pᵢ₋₁              (i > 0)
    Pᵢ Qⱼ = Qⱼ₋₁^q Pᵢ₋₁          (i,j > 0).

Every surrounding appender applied to a term forces that term to weak head. So do trailing arguments. We can contract inside such a context, then follow the forced subproblem. By the [head length lemma](115-spine.md), a return to the same subproblem after an actual head contraction is impossible for a term with finite weak head length.

## The loop is easy to enter from the right pair

For odd j ≥ 3 consider Z₂ Zⱼ. The pair rule gives Zⱼ₋₁^q Z₁. Its first application gives

    Zⱼ₋₁ Z₁ = U^q Zⱼ₋₂ = Z_(w+j−2).

Its next application forces the pair (j−1,w+j−2). Whenever both indices exceed two, two pair expansions force the pair with both indices decreased by two. They first exchange the indices and subtract one, then do it again. The first index is even, so the result is (2,w+1), **independent of j**. Taking j = w+1 gives the forced return. This proves weak head divergence, in particular of Z₂ Z₃.

## Why normalization enters a divergence proof

To reach that pair we need to know what Z₃^q M produces. The hard step is proving that Z₂² takes every N to a numeral.

First, Z₁ N = N M U = A^v for v a multiple of four at least w. Then

    Z₁ (A^v) = Eᵥ U = E₄ Eᵥ₋₁ = Eᵥ₋₂^q E₃ = Eᵥ₋₃^p

for some even p ≥ q. To see the last step, use the even-iteration lemma of [note 140](140-coupled.md). An even-index Eᵢ applied to odd-index Eⱼ yields an even power of an odd-index E. At i = 0 the exponent is four. At positive i it is at least q. For i > 0 the pair rule reduces the first application to the smaller pair (j−1,i−1). If j = 1, M^q Eᵢ₋₁ gives Eᵢ₋₁^(4^q). Otherwise use induction on the sum of indices. Each further application of a positive even-index Eₖ to an even power of an odd-index E gives N Eₖ₋₁ by the even-iteration lemma. This also establishes the precise final index v−3 in the display.

Put j = v−3. Acting on Eⱼ^p with Z₁ gives (Eⱼ^p M) U = N U, another power A^v′ with the same divisibility and lower bound. Thus Z₁ raised to any positive even power on M yields some Eⱼ^p of this form. In particular j ≥ 1021 is odd.

Now Z₂ N = N M Z₁ = Z₁^r for an even r ≥ q. Hence

    Z₂² N = Z₁^r M Z₁ = Eⱼ^p Z₁
    Eⱼ Z₁ = Z₁ M Eⱼ₋₁ = A^w Eⱼ₋₁ = E_(w+j−1).

The next application is Eⱼ E_(w+j−1). Writing j = 2t+1, the [coupled induction](140-coupled.md) gives a numeral because the levels are t and t+512 with t ≥ 510. The remaining p−2 applications preserve numericality by even iteration. This proves Z₂² N numerical.

## Climbing back to the program

Z₃ M = Z₂^q. Each subsequent Z₃ applied to an even power of Z₂ gives N Z₂, another even power, by the result just proved. Consequently

    Z₄² M = Z₃^q M Z₃ = Z₂^r Z₃

for some even r ≥ q. This forces the divergent pair Z₂ Z₃. All Zᵢ² M for i ≥ 4 diverge by induction, since Zᵢ² M forces Zᵢ₋₁^q M.

It remains to show that the program actually asks this question. We have X₂ = F₄. The following lines follow the required subcalls, dropping only forcing contexts.

    X₃ = F₄ T_{X₂} = F₃ X₂ M = X₂ M F₂ M = F₃^q F₂ M
    F₃ F₂ = F₁^q F₂
    F₁ F₂ = F₁^q B
    F₁ B = B M B = B U M = M U U = Z₁₆
    F₁ Z₁₆ = Z₁₅^q B
    Z₁₅ B = B M Z₁₄ = Z₁₄ U M = E₄ Z₁₃ M = Z₁₂^q E₃ M
    Z₁₂ E₃ = E₂^q Z₁₁
    E₂ Z₁₁ = Z₁₀^q E₁
    Z₁₀ E₁ = M^q Z₉ = Z₉^(4^q).

The second Z₁₀ now forces Z₉^(4^q) M, which forces Z₉² M. That completes the weak head proof.

Run `python3 -m unittest test_round15.Mathematics` and `python3 round15.py`. [The rule](../packets41.py) requires the successful coupled certificate and enough updates at four. The connection to the forced loop is the mathematical proof here. The program does not attempt to materialize these powers.
