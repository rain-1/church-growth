# A fixed point that loops when iterated twice

Here Cₙ = λf x.fⁿ x, K x y = x, δ x = x x and T x = x (K x). The domain requires a full β-normal form without η. We prove the stronger failure of weak head evaluation for the principal example.

    000100011010011000011000110    λn.δ (n T)

The exact domain is {0,1}. The output sizes are 4 and 11. The small surprise is that T T normalizes to T, yet self-applying the iterator Cₘ T diverges for every m ≥ 2.

## A head invariant with a growing stack

At zero C₀ T reduces to I. At one C₁ T reduces to T by β, and T T → T (K T) → (K T) (K (K T)) → T.

Fix m ≥ 2 and put U = Cₘ T. Begin with U U. It reduces to Tᵐ U. For any Z write A₀ = Z and Aᵢ₊₁ = T Aᵢ. Head reduction gives

    Aₘ →* Z (K A₀) (K A₁) … (K Aₘ₋₁).

This follows by repeatedly contracting T Aᵢ → Aᵢ (K Aᵢ). In particular, starting at Z = U exposes U (K U) with further arguments pending.

The invariant is a head U (K V) followed by arbitrary pending arguments, where V reduces by head steps to U, possibly in zero steps. Expanding U (K V) gives Tᵐ (K V). Use the display with Z = K V. Since m ≥ 2 there are at least two pending arguments. K V discards the first and returns V, leaving K A₁ at the front of the stack. Reduce V to U. We have reached

    U (K A₁) …

and A₁ = T (K V) → (K V) (K (K V)) → V →* U. This reestablishes the invariant with a new witness. Each round takes head steps and never runs out of arguments. The erasing K makes a mere infinite reduction in an arbitrary subterm insufficient. This proof follows the actual head.

The checker also accepts δ (M T) when M is a numeral expression provably at least two for n ≥ 2. It checks the first two inputs independently. The lower bound propagates through Cₐ Cᵦ because b^a ≥ 2 when b ≥ 2 and a ≥ 1.

## The other seven negative cases

The [ledger](../results/proofs27.csv) gives each BLC program and rule. Here q is a fresh bound variable.

* **rigid-knot.** For B y = q (y y), δ B reduces to B B and then q (B B). There is always exactly one more redex inside a variable head. No full normal form exists.
* **rigid-omega.** B δ reduces to q (δ δ), which likewise cannot normalize.
* **constant-eta-loop and constant-return.** An unused input binder exposes the two closed head loops of [note 7](07-collisions.md). Confluence justifies the preliminary erasures.
* **wrapped-bottom.** Under an unused output binder, Cₙ Ω gives I at zero and for positive n exposes Ω at the head under the seed binder. The checker permits any certified closed head-diverging step.
* **wrapped-product.** Under an unused output binder, δ (Cₙ δ) and Cₙ δ δ both fail for positive inputs by [the product theorem](07-collisions.md). At zero the bodies reduce to I and δ respectively. The implementation removes an unused binder with index adjustment and checks zero separately.

The rigid and wrapped examples have outer lambdas. Their failure concerns full normalization.

## Census result and reproduction

On goblin run

    python3 atlas.py
    python3 study.py
    python3 first_failure.py
    python3 replay27.py
    python3 frontier.py 27
    python3 -m unittest

The [historical 52](../results/frontier27.csv) split into 44 total, four nowhere defined and four mixed. The frontier command now prints only a header. At 27 bits there are 47,096 total, 44 nowhere defined and six mixed. Through this size the 107,993 programs have only five domains, namely all inputs, the empty set, {0}, {0,1} and {0,1,2}. The [delayed input](11-delayed-input.md) uniquely attains the maximum first failure of three. An internal gap requires at least 28 bits and [33 bits suffice](08-gaps.md). Minimality within that interval remains unresolved.

These are enumeration results supported by Python proof replay and the mathematical arguments above. A named rule is a sufficient certificate and its presence does not establish a shortest proof.
