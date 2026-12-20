# Case 305 exposes the wrong first binder

[Case 305](../results/cases41.csv) is `00010110010101100000000101101110110101010`. It exchanges the last two arguments of [case 304](150-return-loop.md).

    X₀ = M = Cₙ
    Xᵢ₊₁ a b = b Xᵢ a
    answer = M (Xₙ M) M.

**Theorem.** At three it has a full β-normal form with a single leading lambda and a variable head. It fails the Church numeral test. We use no η conversion.

Fix M = C₃, U = X₁ and V = X₂. The operation repeated three times is b ↦ b V M. Set Wⱼ = U^j M, Pⱼ = V^j M. For positive j,

    Wⱼ b = b M Wⱼ₋₁
    Pⱼ b = b U Pⱼ₋₁.

## A long stack and four arguments

The first pair gives M V M = P₃. The second gives

    P₃ V M = P₂ U U M = P₁ M U U M = W₃ U U M.
    W₃ U = W₂ M M = W₁²⁷ M.

W₁ sends any odd numeral N of index at least three to N M M, another such numeral of index at least 27. Thus W₃ U = C_q with q odd and at least 27. The remaining U M gives W_q. Finally

    W_q V M = W_(q−1) U M M = W_(q−2) M M M M.

We need to know how much damage those last four M arguments can do.

## Odd powers descend by one

We claim that for i ≥ 2 and odd s ≥ 1, Wᵢ^s N reduces to Wᵢ₋₁^r for some odd r ≥ 27. Unlike a single-argument reversal stack, the even iterates need not give a numeral. Let J denote W₁^r for such an r. Put Dᵢ(s) = Wᵢ^s Wᵢ₋₁. Prove simultaneously

* Wᵢ² N is numerical for odd i and in J for even i.
* Dᵢ(s) for odd s is numerical for odd i and in J for even i.
* Wᵢ^s N for odd s has the claimed form when i ≥ 2.

For i = 1 use W₁ N = N M M. For i = 2, W₂ N = N M W₁ belongs to J and W₂ J = J M W₁ belongs to J as well. W₂ W₁ = M²⁷ W₁ is also in J.

Now i ≥ 3. Use Wᵢ Wⱼ = Wⱼ₋₁²⁷ Wᵢ₋₁ for positive indices. For odd r the induction hypothesis gives

    Wᵢ (Wᵢ₋₁^r) = (Wᵢ₋₁^r M) Wᵢ₋₁
                   = Wᵢ₋₂^p Wᵢ₋₁
                   = Dᵢ₋₂(p+26)

with odd p. The last line uses Wᵢ₋₂ Wᵢ₋₁ = Wᵢ₋₂²⁷ Wᵢ₋₃. This gives the desired parity class. Conversely Wᵢ on a numeral or on J always gives a long odd power of Wᵢ₋₁, since in either case the operand applied to M gives a numeral. This proves both iteration assertions. For the remaining starting point, Wᵢ Wᵢ₋₁ = Wᵢ₋₂²⁷ Wᵢ₋₁ = Dᵢ₋₂(53). Each further pair of steps preserves the parity class just proved. This closes the induction.

Thus the final four arguments leave a long power of W_(q−6), of positive height. Every Wᵢ at positive height is an appender, so such a power normalizes to one lambda with the bound variable at the head and arguments following it. It cannot be a numeral.

[The rule](../returns41.py) verifies the operation on a fresh variable and the exact outer clock and seed. It refuses to pass this rejection through an arbitrary suffix, since another argument might change the answer. Run `python3 -m unittest test_round16.Mathematics.test_words` and `python3 round16.py`. No complete domain is claimed.
