# Case 102 resets every three steps

[Case 102](../results/cases41.csv) is `00010101011000011000000101110101110101010`.

    M = Cₙ                      Tₓ a b = a b x
    X₀ = M                      Xᵢ₊₁ = Xᵢ T_{Xᵢ}
    answer = Xₙ M M

**Theorem.** This always has a full β-normal form literally equal to a Church numeral. No η reduction. For n ≥ 2 the theorem works at every height, even if we replace the subscript of T by the fixed M.

## Count the arguments that survive

Write [S]ⱼ for j consecutive arguments S and use powers for function iteration. Work with numerals of index at least n. They are closed under application since Cₐ Cᵦ reduces to C_(b^a) for positive indices. A reset is a state equal by β reduction to such a numeral. It need not be the same numeral as before.

Start a block at V = Cₚ. Let S, Y, Z be the successive subscripts of T, either the successive states or all M. The first state U and second state W satisfy

    U = T_S^p                  U a b = a b [S]ₚ
    W = U T_Y                  W b = b S Y [S]_(p−1)
    W T_Z = S Y Z [S]_(p−1).

The first identity follows by adding one S per iteration. The fixed version has reset already at the third update. For the changing version, S = V, Y = U, Z = W, so

    W T_W = V U W [V]_(p−1)
          = U^p W [V]_(p−1)
          = W V [V]_(p²+p−2)
          = V V U [V]_(p²+2p−3).

Every iteration of U adds p arguments behind the first one. Now V V is numerical. For any numerical N of index q,

    N U a b = U^q a b = a b [V]_(pq).

Thus **two** arguments after U suffice. There are at least five. This proves the reset and makes induction on arbitrarily many blocks possible.

## Where can we stop?

At V, U or W supply a = M, I or K M, then a numeral R. Here I x = x and K x y = x. At V the three possibilities are M^p R, R and M, all numerical. At U they are a R [S]ₚ, all numerical. At W the prefix a S is numerical, and Y gets p arguments including R. If Y = U use the two-argument lemma. Extra numerical arguments are harmless in every case.

One related family has only one final M after n²−1 updates. At n ≥ 3 this height is 0 or 2 modulo three. In the second case W M supplies p−1 ≥ 2 arguments after Y, so the result is numerical again. The prover checks the smaller inputs separately.

Conversely, W **without arguments** has a single leading binder with bound variable head in its body. No β reduction can turn it into a Church numeral. [Case 253](142-fixed.md) starts at K M, which spends its first update returning M. At input three it then has 3³−1 = 26 updates, ending at W. This explains the opposite verdict for an almost identical program.

Run `python3 -m unittest test_round15.Mathematics.test_orders` and `python3 round15.py`. [The recognizer](../packets41.py) checks the syntax and the clock. [The replay](../round15.py) requires independent proofs for all inputs before each positive theorem starts. The reset argument gives no practical bound on the numerical indices.
