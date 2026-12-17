# Two programs, one exponential law

Let Cₙ = λf x.fⁿ x, starting at zero. We count unshared BLC bits of the full β-normal form, without η. Consider these two 26-bit programs.

    W = λx y.x y x
    00010110000001011101011010    λn.n W n
    01000110100000010111010110    (λx.x x) W

## The proof

The second program applied to n reduces through W W n and W n W to n W n. Thus both return C₀ on input zero, with score 6.

More generally start from any positive numeral Cₘ. One step W Cₘ gives λy.yᵐ Cₘ. Its score is 2 + 4m + (5m+6). The crucial fact is that the body has a **variable at its head**. If X has normal form λy.y A₁ … Aₖ, then W X normalizes to

    λy.y A₁ … Aₖ X

where X on the right stands for a fresh copy of its closed normal form. Substitution of the fresh y simply renames a binder. The next size is twice the previous size plus two application bits. By induction, after r ≥ 1 steps the score is

    (10 + 9m) · 2^(r−1) − 2.

The two programs take r=m=n. The checker also permits the count and seed to be different certified positive numeral expressions.

## Other inductive classes

Here K = λa b.a, I = λx.x, q is a fresh variable and m,r are positive. Each rule concerns positive inputs. The census separately normalizes at zero.

* **Stabilize.** For S x y z = x z x, S² q reduces to λy z.q (S q) q. This ignores both arguments, so applying S again gives the same normal form.
* **Reset.** For B x y = y (x (K Cₘ)), B x (K Cₘ) reduces to Cₘ. Starting at q, the first iterate is normal and every subsequent iterate normalizes to λy.y Cₘ.
* **Neutral power.** Put L x y = Cₘ (x (K y)). Then L^r q y reduces to r nested applications of Cₘ around the neutral term U = q (K^r y). The result is λz.U iterated m^r times on z. This follows by composing m copies at each step. All heads inside the iteration are variables.
* **Square.** λx y.x x y sends a positive numeral to the numeral for its self-application. The remaining abstraction contracts to that same numeral by β because the latter is already a lambda.
* **Fixed lists.** Iterating x ↦ x (λy.y Cₘ) on a positive numeral stays inside the numeral and list class of [note 6](06-families.md). A numeral produces a nonempty list and a list applied to this fixed operator feeds its first numeral Cₘ as argument, then consumes the remaining numerals. With I replacing Cₘ, the first result is λz.z I … I. Its next value is I, which alternates with λy.y I.
* **Feed K.** Repeatedly applying K as an argument to K Cₘ visits Cₘ, Cₘ K, then K^m K. Further applications peel layers until K, after which K and K K alternate.
* **Flip.** Applying K Cₙ as argument alternates Cₙ and K Cₙ for n positive. Either value applied to a positive numeral normalizes. A positive numeral applied to either also normalizes by [note 6](06-families.md).
* **Zero orbit.** Feeding C₀ repeatedly to Cₘ first gives λz.I since C₀ ignores its operand. Next comes I, then C₀ and I alternate. Each state accepts a final positive numeral.

The recognizers in [orbits.py](../orbits.py) match sufficient syntactic patterns. They also retry earlier proofs after contracting a closed root redex or identity applications. Confluence justifies those reductions. No general equivalence procedure is implied.

## Check

On goblin run `python3 -m unittest test_orbits` for direct size comparisons and `python3 first_failure.py` for replay of every total row. Fourteen total rows at 26 bits use the orbits policy. The formula follows by induction independently of the sampled sizes.
