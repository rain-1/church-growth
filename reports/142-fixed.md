# Two failed numeral tests with a visible lambda

[Cases 252 and 253](../results/cases41.csv) are `00010101101000011000000101101101111000110` and `00010101101000011000000101110101111000110`. Write M = Cₙ, K a b = a and I b = b. Both start at K M and iterate X ↦ X A for nⁿ steps at n ≥ 2. They return the state with no further arguments. The first update simply gives M.

    252    A a b = b a M
    253    A a b = a b M

**Claim.** At n = 3 both have a weak head normal form but neither can have a Church numeral as full β-normal form. We use no η rule. In both cases the number of updates after reaching M is 26. [The three-step reset](138-three.md) handles 253. Its last state is W, an abstraction whose body has its bound variable at the head. This shape persists under all internal reductions. We now derive the different period for 252.

## A four-step reset on odd inputs

Fix n ≥ 2. Write N for any numeral C_q of index at least n and the same parity as n. Define Hⱼ = A^j M and Gⱼ = A^j A, with powers denoting iteration. Start a block at V = Cₚ in the numerical class. Its next three states are

    A^p,     Gₚ,     Gₚ A = A Gₚ₋₁ M = M Gₚ₋₁ M = Gₚ M.

Every Hⱼ N is numerical by induction using Hⱼ₊₁ N = Hⱼ^q M. For positive j,k we have

    G₁ N = H_q
    Gⱼ Hₖ = Gⱼ₋₁ Hₖ₋₁ M M
    Gⱼ₊₁ N = Gⱼ^q M.

Induct on j. Every Gⱼ Hₖ for k ≥ 1 is numerical. At j = 1 the right side is Hₖ M M. For j > 1 use the preceding row if k > 1. For k = 1 the right side is Gⱼ₋₁ M M, numerical whether Gⱼ₋₁ M was a numeral or a positive H. Meanwhile Gⱼ N at j ≥ 2 is numerical for even n and a positive H for odd n. Indeed the preceding row either preserves numerals or alternates them with positive H states. Its q iterations have the stated parity.

Thus on even inputs the third update resets to a numeral. On odd inputs it returns Hₖ with k > 0, and Hₖ A = A Hₖ₋₁ M = Hₖ M resets on the fourth update. At three, 26 is two modulo four, so case 252 returns Gₚ. This is λb.b Gₚ₋₁ M, a persistent obstruction to a second leading lambda.

## Supplying two arguments changes the verdict

For the order in 252, appending M M or I M gives numerals at **all heights** for n ≥ 2. At V this is direct. At A^p use the H lemma or its variant starting at I, since (A L) N = L^q M. At Gₚ or Hₖ the numerical first argument is covered above. With I the results reduce to Gₚ₋₁ M M or Hₖ₋₁ M M. Even G₀ M M = H₁ M is numerical. Further numerical arguments preserve this conclusion.

## A third fixed order

One 42-bit relative uses A a b = b M a. At n = 2 its height from M is two and it supplies M M. Put q = 2² = 4, Eᵢ = A^i M and Z = A A. Its answer is (A² A) M M = Z^q M. By [the even-iteration lemma](140-coupled.md), for even p ≥ 4,

    Z M = A^q
    Z (A^p) = Eₚ A = E₁ Eₚ₋₁ = Eₚ₋₂^q M = Eₚ₋₃^r

for even r ≥ q. Acting on that last power with Z gives N A, another even power of A of exponent at least four. Thus Z^q M ends at a positive power of an odd-index E. Such a power is a single abstraction with variable head in the body, since each factor appends arguments. Again it cannot give a numeral.

Run `python3 -m unittest test_round15` and `python3 round15.py`. [The rules](../packets41.py) distinguish the fixed external numeral from a captured state by the binder index. The negative proofs here do not require full normalization of any argument under the exposed lambda.
