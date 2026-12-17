# Four phases hiding behind a numeral

Two [37-bit programs](../results/37/resolutions.csv) generate lists or powers whose depth depends on the input. Neither needs an unbounded stack of symbolic cases to establish totality. We use full β-normalization without η, M=Cₙ, n≥2, and N for an arbitrary Church numeral of index at least two. Both programs return C₀ and C₁ on their respective first two inputs by direct reduction. In what follows K x y=x and superscripts on maps are composition.

## C172. Four phases from one constant

    0001010101100000011100110001110101010
    X₀=M
    Xᵢ₊₁ b = Xᵢ (b (K Xᵢ))
    output = Xₙ M M

A positive numeral sends every constant function to itself. So for i≥1 the value Aᵢ=Xᵢ N is **independent of N**. We have

    Xᵢ₊₁ (K y) = Xᵢ y
    A₁ = K M
    Aᵢ = Xᵢ₋₂ Xᵢ₋₁                        (i≥2)
    A₂ = X₁ⁿ
    A₃ = M (X₂ (K M)) = M (X₁ M) = K M.

For i≥4, expand the formula for Aᵢ. The inner Xᵢ₋₁ on K Xᵢ₋₃ becomes Xᵢ₋₂ Xᵢ₋₃. Expanding this once more gives Xᵢ₋₃ (Xᵢ₋₄ Xᵢ₋₃). Hence

    Aᵢ = Xᵢ₋₃² Aᵢ₋₂.

All odd Aᵢ are K M. Indeed, for odd i≥5 both applications of Xᵢ₋₃ to K M give K M by Aᵢ₋₄. Thus odd inputs return M.

Fix **even** n. We claim A₄ⱼ₊₂=X₁ⁿ and A₄ⱼ₊₄ is numerical for j≥0. To see the difficult transition put d=4j. Then X_d (K M)=K M by the odd case, including d=0 by the numeral rule. Now

    X₁ (K X_d) = M X_d
    X₁² (K X_d) = M ((M X_d) (K M)) = K M.

Further X₁ actions alternate between a numeral and K M, since X₁ (K M)=M M. Thus X₁ⁿ (K X_d)=K M. Consequently X_{d+1} (X₁ⁿ)=K M and the second application gives X_d M. For d=0 this is numerical, and for d>0 it is numerical by the preceding four-phase induction. This proves the claim for A_{d+4}. To advance to A_{d+6}, apply X_{d+3} twice to that numeral. The first result is K M by oddness and the second is A_{d+2}, as required.

Finally X₁ⁿ M is numerical for even n by the same alternation. This proves total numerical output. One can sharpen the result. Each A_{4j} with j≥1 equals M M by the recurrence above. Thus the index on multiples of four is n^(n^n), while inputs congruent to two give n^n and odd inputs give n. This is a concrete reason to compare running maxima.

## C156. Paying for two copies together

    0001010101100001110000110110100011010
    W₀=M
    Wᵢ₊₁ b = b Wᵢ ... Wᵢ       (n arguments)
    output = Wₙ (K M) M

For any i and any numerical start whose index has the parity of n, appending **two** Wᵢ operands yields another such numeral. For i=0 this is exponentiation twice. At positive i the first application produces Wᵢ raised to a composition power r of that same parity. Its application to Wᵢ is a flat left-associated string of (r+1)n copies of Wᵢ₋₁. This length is even. To start a string without a numerical seed, observe that Wⱼ Wⱼ gives 2n copies of Wⱼ₋₁ at positive j, and M M is numerical at zero. Thus simultaneously every nonempty even string gives such a numeral. This is an induction on i, using the two assertions at the previous level.

The output before the last M is M followed by n−1 copies of Wₙ₋₁. For odd n they pair off. For even n the unpaired copy yields a positive power of Wₙ₋₁. Acting on the last M appends a multiple of n lower blocks to M, so again they pair off. This proof permits arbitrarily many levels, including a different positive depth from the input.

## Checks and limits

Run `python3 -m unittest test_tier37` on goblin. The ledger ties the programs to their simplified terms and checks the small inputs. The two inductions are hand proofs. They establish that the programs normalize to numerals even though a direct expansion of the intermediate powers is impractical. They do not sort all the list functions by growth.
