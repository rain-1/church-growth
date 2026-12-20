# The proof was smaller before simplification

Consider rank **226047830** at 41 bits, `01000101011010101000011000000111100110110`. A bounded simplifier copies the same function enough times to hide a short repeating pattern. In the source syntax a weak-head stack repeats with **nine extra arguments**, from step 647 to step 716. The program diverges on every Church input.

The reverse phenomenon occurs at rank **167411210**, `00010001010110101010000001110011100111010`. Here the source is λm.(λx.x x x x) C₃. Keeping C₃ intact reveals a constant numeral. Expanding it first obscures the proof.

## Transfer across a change of representation

A program F is accepted if F Cₙ has a full β-normal form literally equal to a Church numeral for every n ≥ 0. No η steps. If two programs have a common β-reduct, applying either to any input gives β-convertible terms. Confluence makes the full normal form, including its existence, identical. The [ledger](../round17.py) stores a source witness in the parameters as the integer with binary expansion `1` followed by the BLC program. Replay parses it as closed and verifies that the standard simplifier produces the exact expression being certified. This makes one proof usable for every source in that group.

**Demand lemma.** Suppose some β-reduct of F has the form

    λx₁ … xᵣ. D A₁ … Aₛ

where D is closed and diverges under call-by-name weak-head evaluation. Then F Cₙ has no full normal form for any n.

If r = 0, supplying Cₙ adds a trailing argument. If r ≥ 1, supplying Cₙ removes one binder and can change the Aᵢ but leaves D alone. In either case head evaluation under the remaining binders must expose D before any trailing argument can be consumed. It cannot. By normal order standardization there is no β-normal form. For r ≥ 2 the program can already return a lambda at weak head. The conclusion there concerns **full normalization**.

[The extractor](../origin41.py) removes initial binders, then tests closed application prefixes. These operations cannot be arbitrarily interleaved. In particular (λx.I) Ω reduces to I despite its divergent operand. An open prefix can also change when the input is substituted.

## Checking divergence again

The [stack](../head_stack.py) and [model](../head_models.py) checkers adapt [Lambweh at 4fad227](https://github.com/rain-1/lambweh/tree/4fad22761a02e8460f802b023dca954193e01d35). The [hints](../results/head17.json) select methods, search parameters and finite tables for candidate cores. No earlier verdict is accepted on trust. Replay needs neither the parent checkout nor a solver.

* **Weight** runs directly, even on previously unseen terms. Require every variable path from its binding body to cross strictly more applications than lambdas. Give variables weight zero, a binder one plus its body's weight and an application the larger child weight minus one, floored at zero. In (λx.B) A every inserted copy contributes at most w(A)−1 at the root of B. The other paths and floors were already counted. Thus head contraction cannot increase weight, and a closed operand preserves all surviving binding paths. A closed term satisfying this guard at weight zero can never reach a lambda. See [the full argument](https://github.com/rain-1/lambweh/blob/4fad22761a02e8460f802b023dca954193e01d35/reports/01-five-divergers.md).
* **Flow** recomputes sets of possible returning closures. A separate pass checks every inclusion for variable lookup, lambda return, argument binding and body return. Induction on any finite evaluation would put its result in the empty root set.
* **Algebra** checks all environments of each lambda in a finite ordered table. Lambda values are positive, application is monotone in its function, and each instantiated body lies below the corresponding application. Induction on a finite return derivation bounds its positive result by the root value zero, forbidden by the checked order.
* **Pump** stores the head lambda and the next argument. If these repeat without dropping below the starting stack height, the intervening segment can repeat forever. The lower stack was never inspected. This gives the opening example. **Internal** also permits β-contractions after a paid head step, followed by a return to a demanded copy of the starting term. The justification uses the nonincrease of finite weak-head cost under internal contractions in [Lambweh note 4](https://github.com/rain-1/lambweh/blob/4fad22761a02e8460f802b023dca954193e01d35/reports/04-replacing-a-stack.md).
* **Layers**, **reserve** and **triangular** rederive the open reduction identities of [note 4](https://github.com/rain-1/lambweh/blob/4fad22761a02e8460f802b023dca954193e01d35/reports/04-replacing-a-stack.md) and [note 9](https://github.com/rain-1/lambweh/blob/4fad22761a02e8460f802b023dca954193e01d35/reports/09-seven.md). The checks concern the required stack depth as well as net growth.

## Recognizing enormous numerals

Suppose F itself normalizes to C_p. A second check that F C₀ is numerical excludes p = 0 since C₀ C₀ = I. For every p > 0 and n ≥ 0 we have C_p Cₙ = C_(n^p), including n = 0. The **positive** rule checks the two premises using the [shared evaluator](../dag38.py), first on (K F) C₀ and then on F C₀. It never needs the exact p.

The **large** and **protect** rules also recognize arbitrary application trees P of literal numerals of index at least two. Such a tree is itself a numeral of index at least two. Leaving these trees intact while reducing other redexes can expose P, λm.P or λm.P m. All three are universally numerical. For **squares**, P (λx.x x) Q is a finite iterate of squaring by self-application, starting at another such numeral Q.

For **suffix**, P (λx.x Q) applied to M appends at least two copies of Q to M. Even C₀ Q Q = Q. For **sandwich**, P (λx.x Q x) iterates a map preserving numerals, with C₀ Q C₀ = C₀. Here again both P and Q have index at least two.

Finally put B_k f x = f^k (f I x) for k ≥ 1. Each B_k fixes I and sends C_p to C_(p^k), including zero. If G fixes I, then B_k G = λx.G^k x. Thus the class of nonempty compositions of the B_k is closed under application. Indeed, applying a composition to G applies its factors one by one, and each replaces the current composition by a positive power. This proves **powers** for arbitrary application trees, including rank 224117897. The same induction works even when different leaves use different k.

Run `python3 round17.py` and `python3 -m unittest test_round17`. Failures to recognize a shape, exceeded search bounds and absent hints are inconclusive. The finite prefix tests and untrusted hints do not replace the universal arguments.
