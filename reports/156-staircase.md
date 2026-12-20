# Two tiny programs and a closed algebra of operators

The 41-bit programs at ranks **208367658** and **208367641** both return literal Church numerals on every Church input. Their encodings are

    00010100010110110100110000001011011011010
    00010100010110110100110000001110011011010

Both simplify to the following expression, each with its own T.

    M = Cₙ                     U = M T
    answer = U M U M
    T a b = b a a              first program
    T a b = a (b a)            second program

We want full β-normal forms with no η rule. Equalities below are β-conversions. The proof for n ≥ 2 works for a much larger family. [The checker](../blocks41.py) separately verifies the small inputs via [ledger replay](../round17.py).

## Adjoin powers before trying induction

Write N for any C_q with q ≥ 2. Numerals in N are closed under application since C_p C_q = C_(q^p). Fix either choice of T for the entire argument. Put

    H₀ = M                  Hᵢ₊₁ = T Hᵢ
    L₀ = N                  Lᵢ = Lᵢ₋₁ ∪ {Hᵢ^r : r ≥ 1}.

Here H^r means the function λx.H(…(H x)…), with r copies. All Hᵢ expose a lambda so Hᵢ^1 = Hᵢ by β alone. A power of M is a numeral, since iterating M r times on a fresh letter produces a chain of length n^r on the final argument.

**Closure lemma.** Each Lᵢ is closed under application.

Assume closure at level i−1. For X in Lᵢ₋₁, both possible updates stay there.

    Hᵢ X = X Hᵢ₋₁ Hᵢ₋₁           or           Hᵢ X = Hᵢ₋₁ (X Hᵢ₋₁).

Consequently every positive power of Hᵢ also preserves the lower level. Now place Q = Hᵢ^r on the **right**. A numeral C_p sends Q to Hᵢ^(rp). For 1 ≤ j ≤ i, Hⱼ Q belongs to Lᵢ₋₁, because its formula needs only Q Hⱼ₋₁ and Hⱼ₋₁. Subsequent copies of Hⱼ stay in Lᵢ₋₁, by closure there when j < i and by the preceding preservation when j = i. This covers every left operand and finishes the induction.

The lemma alone would allow a nonnumerical operator at the end. We need a second invariant.

## Why the final argument works

**Diagonal lemma.** Hᵢ Hᵢ is numerical and Hᵢ sends N into N.

Both claims hold at i = 0. Put A = Hᵢ and B = T A, and suppose both claims hold at A.

* For B x = x A A we get B C_q = A^q A, starting with the numerical A A. Also B B = B A A = A A A A. To see the last expression is numerical, write A A = C_p and use C_p A A = A^p A.
* For B x = A (x A), first B A = A (A A) is numerical, hence B B = A (B A) is numerical. We need B C_q = A (A^q). If A = M both operands are numerical. Otherwise write A = T D. Now A (A^q) = D (A^q D). The first application A D = D (D D) is numerical by the already proved claims at D. The remaining copies of A and the final D preserve numericality.

Thus **every** element of every Lᵢ sends N into N.

## Compiling a program into the algebra

For h,j ≥ 1 write Uⱼ = T^j. The two formulas for Hₕ Uⱼ give, respectively,

    Hₕ₊ⱼ₋₁ Hₕ₋₁             or             Hₕ₋₁ Hₕ₊ⱼ₋₁.

Both lie in the algebra. An arbitrary application tree of these expressions, H levels and numerals therefore returns a numeral when given one last numeral. The two programs use h = j = n and end with M. The checker allows heights computed by arbitrary application trees of M. It excludes a bare Uⱼ from the generators. Nothing in the closure lemma licenses that extension.

Replay with `python3 -m unittest test_round17.Source.test_staircase` and `python3 round17.py`. The test exercises fresh trees and negative controls. The ledger checks the actual terms including zero and one. The argument gives no bound on the output index or the cost of normalization. It is a hand proof with an executable hypothesis checker.
