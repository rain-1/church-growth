# A diagonal doubles the argument block

At 41-bit source rank **164520175** we find `00010001011010110011000000101110100011110`. After β-contraction, with M = Cₙ, it reads

    T a b = a b (K M)             U = M T
    answer = U U M.

Here I x = x and K x y = x. The output is **exactly M** for n ≥ 2. In fact the proof works when the exponent of T is replaced by any positive integer h. This is a full β-normal form claim. We use no η rule.

Write [S]ᵢ for i consecutive arguments. Take T a b = a b S and U = T^h, so U a b = a b [S]ₕ by induction. Now

    U U X = U X [S]ₕ = X [S]₂ₕ.

One S serves as the second argument of U, yielding a new block of h and leaving h−1 from the first block. The diagonal has removed U entirely. For S = K M the two steps M S = S and S S = M settle every pair. The first equality holds because a positive iterate of a constant function is the same constant function.

[The checker](../blocks41.py) verifies the following families with n ≥ 2 and a height h computed by any application tree of M. Those heights are at least two by C_p C_q = C_(q^p) for positive p,q. The [ledger](../round17.py) checks n = 0,1 independently, except where an all-input argument is given. Equations denote β-conversions. N denotes an arbitrary numeral of index at least two.

## Spending or discarding a block

* **block.** With S = M, either X = N or X = C₀ works. In the latter case C₀ M M = M. For X = U another expansion gives U [S]₂ₕ = S [S]_(3h−1). This works for S = M, including with another M appended. With S = I the result is I and the appended M is required.
* **erase.** With S = I put V = U M. Then V I = M I [I]ₕ = I, so V V = M V [I]ₕ = I. Thus V V M = M and λz.V V = C₀. Also U (K (U U)) = λb.U U [I]ₕ = λb.I = C₀ by the diagonal.
* **double.** For T a b = a b b we have U a b = a b [b]ₕ, so U U I M = M. For T a b = a (b I) b put bⱼ = M [I]ⱼ. Then U U M = U bₕ bₕ₋₁ … b₀. Every bⱼ except b₀ reduces to I. Since U I I = I and h ≥ 2, only M remains.
* **boxes.** For T a b = a (K b) M, U a b = a (K^h b) [M]ₕ. Hence U U M = (K^h M) (K^h M) [M]_(2h−1). Exactly h arguments disappear, leaving M [M]ₕ.
* **drop.** For T a b = b (b (K a)), Hⱼ = T^j (K M) satisfies Hⱼ (K x) = x for j ≥ 1. Thus Hⱼ Hⱼ = Hⱼ Hⱼ₋₁ = Hⱼ₋₁ Hⱼ₋₁ for j ≥ 2. At j = 1 the middle term is H₁ (K M) = M.

## Moving a height

Let T a b = b a S. With S = M, Hⱼ = T^j M preserves N. Indeed Hⱼ₊₁ C_q = Hⱼ^q M. Then Hₕ T M = T Hₕ₋₁ M M = Hₕ₋₁^n M M is numerical. This **return** proves ranks 170849785 and 208647644.

For **transfer**, take Jⱼ = T^j (K M). Then Jₕ U = U Jₕ₋₁ S = J₂ₕ₋₁ S. With S = M the preceding preservation proof still works from K M. With S = I we have Jⱼ₊₁ I = Jⱼ I and J₀ I = M.

The **letter** variant at rank 164321579 takes T a b = a M (λt.b t), Hⱼ = T^j M, and returns λz.Hₕ (λt.z t). Now Hⱼ₊₁ M = Hⱼ M M, numerical by induction. For B = λt.z t the inner term is Hₕ₋₁ M B = C_q B = λx.z^q x. The binder around z makes this a literal numeral. We used β on B and on M, never an η rule on z.

For **reverse**, R a b = b a and the update is X ↦ (X R X) (X R X). If X = C_q then X R X = R^q X. Paired reversals cancel since R a (R b) = a b. The update therefore sends X to X X. A whole orbit from M stays numerical.

## Two fixed arguments

Let T a b = b a S b. When S = I put Jⱼ = T^j U. Since (T a) I = a I I we have U I I = I, then Jⱼ I = I for j ≥ 1. Thus U U M = Jₕ M = Jₕ₋₁^n I M = M.

When S = W with W x = x I x put Hⱼ = T^j W. The simultaneous identities Hⱼ I = I and Hⱼ W = W start with W I = I and W W = W. For A = Hⱼ the next values are A W I and W A W W = A I A W W, as required. Thus Hₕ M = Hₕ₋₁^n W M = W M = M.

Finally, rank **222012377** uses S = I and F x = x T x. The source reduces to F F = T T T F = T F, since T T T = T T I T = T I I T = T. Put Bⱼ = T^j I. Then Bⱼ I = I, and Bⱼ T = T for j ≥ 1 since Bⱼ T = T Bⱼ₋₁ I T = Bⱼ₋₁ I I T. Also I T = T. Therefore F Bⱼ = T Bⱼ and T F M = F^n I M = Bₙ M = M, including n = 0. For n > 0 the last step uses Bₙ M = Bₙ₋₁^n I M.

Run `python3 round17.py` and `python3 -m unittest test_round17`. These schemas prove numericality for the indicated argument orders. Moving a block past an arbitrary operator is not licensed. No asymptotic ordering follows from numericality alone.
