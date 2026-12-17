# A small algebra of constant functions

Use full β-normalization without η on inputs Cₙ = λf x.fⁿ x. In the positive-input proofs below m, a and r are positive, and q is fresh. The [checker](../closure.py) admits positive numerals built from the input, positive literals and application. The census checks zero directly.

## Thirteen proofs from one class

Write I = λx.x, K x y = x and T x = x (K x). Start with I and the positive numerals, then allow any number of unused binders. The resulting values K^j V are closed under application by the cases of [note 12](12-closure.md). They are also closed under arbitrary finite iterations of K, T and x ↦ x I. In particular T uses its argument twice, but K x is itself a value, so x (K x) is a value too.

Two entry rules enlarge the syntax the checker accepts. Iterating x ↦ x (λy.x y) on I fixes I. Iterating x ↦ x Cₙ on C₀ at least once enters the class immediately, since C₀ Cₙ reduces to I. A structural check of these rules resolves thirteen programs in the [ledger](../results/proofs27.csv).

## Holding a parameter fixed

Each line gives a separate induction used in the ledger.

* **test-fixed.** Iterate x ↦ x T on Cₘ. The first result Cₘ T normalizes because T preserves neutral normal forms. The second gives Tᵐ T, reducing to T since T T → T (K T) → (K T) (K (K T)) → T. Subsequent steps stay there.
* **peel-pair.** Iterate x ↦ x K x on Cₘ. The first result is K^(m−1) Cₘ. From depth j ≥ 2 the next step strips two binders. From depth one it gives Cₘ (K Cₘ), reducing to K Cₘ. Depth zero restarts the process.
* **append-thread.** For S x y = x y V with fixed positive numeral or I as V, S Cₘ normalizes to λy.yᵐ V. Each subsequent step appends V to the variable head under this binder.
* **reverse-identity and reverse-seed.** Put R x y = y x. Applying Rʳ X to I gives R^(r−1) X for any normalizable X. Applying Rʳ I to Cₘ gives Cₘ (R^(r−1) I). For r=1 this gives I. Otherwise the operand is λz.z U for normalizable U and iteration appends U repeatedly to a fresh variable.
* **double-K.** Self-application exchanges K and K K. Either accepts a final numeral.
* **feed-K-final.** Repeatedly supplying K to Cₘ gives Cₘ K, then Kᵐ K, then shallower layers down to K. K and K K alternate thereafter. A trailing Cₐ is safe in each state, including Cₘ K which gives Kᵐ Cₐ.
* **append-power.** For S x = Cᵣ (λy.y x) Cₘ the result is Cₘ followed by r copies of x as arguments. Starting at q the algebra of [note 12](12-closure.md) is closed under this operation.

## An iterator that becomes constant

Take S x y z = Cₘ (x z). The first iterate on q is K H with H z = Cₘ (q z). For every normalizable z, q z has a neutral normal form, so H z normalizes. The second iterate is K (Cₘ H), which normalizes by iterating H on a fresh variable. Write this second iterate as K V. The next is K (Cₘ V), since the previous iterate applied to z gives V. Here V = Cₘ H maps normalizable arguments to normalizable results. Repeatedly replacing V by Cₘ V preserves that property by finite composition. This proves the **constant-tower** rule at any depth.

For **substitute**, take S x y z = x z B(z) with B(z) either a fixed positive numeral or K z. Write Sⁱ q = K Hᵢ for i positive. Then H₁ z = q z B(z) and Hᵢ₊₁ z = Hᵢ (B(z)). Each maps normalizable inputs to normalizable outputs. Taking z fresh proves normalization under the binder too.

## Reproduction

Run `python3 replay27.py` and `python3 -m unittest test_closure` on goblin. The rules recognize specific syntactic families. They decide totality together with the zero check. They do not generally calculate the output size.
