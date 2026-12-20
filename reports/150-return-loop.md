# Case 304 forces a loop inside the second pair

[Case 304](../results/cases41.csv) is `00010110010101100000000101101101110101010`. Write M = Cₙ.

    X₀ = M
    Xᵢ₊₁ a b = b a Xᵢ
    answer = M (Xₙ M) M.

**Theorem.** At input three the answer diverges under deterministic weak head reduction. It never exposes its first lambda. For the proof set M = C₃, U = X₁ and V = X₂. The operation repeated three times is now b ↦ b M V. Just its first two pairs suffice.

All equations use β reduction. Powers denote iteration. Write N for any odd numeral of index q ≥ 3. Use

    Pⱼ = V^j M
    Fⱼ = V Pⱼ = Pⱼ₊₁
    Fⱼ b = b Pⱼ U
    Hⱼ = U^j F₀.

For j ≥ 1 we have Hⱼ b = b Hⱼ₋₁ M. Both Fⱼ and positive Hⱼ applied to an argument force that argument to weak head.

## The small loop

F₀ N = N M U = U^r for odd r ≥ 3. F₀ applied to any positive power U^s gives a numeral. Indeed

    F₀ (U^s) = U^s M U = (U^(s−1) M)³ M.

This uses U a U = U a M = M a M. Every U^j M sends numerals to numerals by induction on j, since (U A) N = A^q M. Therefore F₀ swaps the numerical and odd-power classes.

Now H₁ M = F₀³ M = U^r for some odd r ≥ 3. The next H₁ gives

    H₁ (U^r) = U^r F₀ M = (U^(r−1) F₀)³ M = Hᵣ M.

But H₂ M = H₁³ M. Its first two iterations have therefore returned us to Hᵣ M. Every Hⱼ M with j > 2 forces Hⱼ₋₁ M through Hⱼ₋₁³ M. We have a forced return to H₂ M.

To see why this is genuine divergence, suppose H₂ M had finite left-spine head length. The return begins with a head contraction. Other β contractions cannot increase that length by [the contraction lemma](115-spine.md). Discarding outer applications and the forcing appenders cannot increase it either. Returning would strictly decrease a finite natural number. Thus Hⱼ M diverges for every j ≥ 2.

## The entry point

F₁ N = F₀^q U is numerical, since the first step gives a numeral and the remaining number of swaps is even. But F₁ U = F₀³ M = U^r. Then

    F₁ (U^r) = U^r F₀ U = (U^(r−1) F₀)³ M = Hᵣ M.

So F₂ N = F₁^q U diverges. For j ≥ 1 we have Fⱼ U = Pⱼ³ M = Fⱼ₋₁³ M. Thus F₃ N = F₂^q U first produces a numeral at F₂ U and forces the divergent F₂ on the next step. For j ≥ 4, Fⱼ N forces Fⱼ₋₁ U, which forces Fⱼ₋₂ M. Induction proves divergence for every j ≥ 2.

Finally start at any odd numerical seed N. Write N M = Cₛ, so s ≥ 27. The first two pairs give

    N M V M V = V^s M V = Pₛ V
              = V Pₛ₋₁ U = U Pₛ₋₁ U = Pₛ₋₁³ M.

This forces Fₛ₋₂ M. Any additional arguments preserve divergence.

[The executable test](../returns41.py) compares the operation on a fresh variable by open β reduction. Any homogeneous numerical seed and outer clock work at three, and arbitrary trailing operands are allowed. Run `python3 -m unittest test_round16.Mathematics.test_words` and `python3 round16.py`. The argument is for this witness only.
