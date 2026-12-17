# Six inputs suffice through 32 bits

For a closed BLC program F, call n successful when F Cₙ has full β-normal form Cₖ for some k ≥ 0. Here Cₖ = λf x.fᵏ x. Divergence or any other normal form fails. There is no η reduction.

**Finite census theorem.** For every program of at most 32 bits, success on 0, 1, 2, 3, 4 and 5 implies success on every natural number. The bound five on the last input is sharp, even among total programs.

The universal implication comes from [exhaustive certificates](32-census.md). Every accepted program has a proof for all inputs. Each rejected program has an explicit failing input at most five. This is a statement about mathematical evaluations. A timeout on one of the six tests supplies no negative answer. There is no extrapolation to longer programs.

## A total program that waits until five

The unique total member of the three rows using a rejection witness of five is

    00010101011010000110000000101010
    λn.(n n) (λx.x (K C₀)) n n.

Write Z=C₀, M=Cₙ, I=λx.x, K x y=x, V=K Z and S x=x V. At zero, Z Z gives I, leaving S Z Z = Z V Z = Z. For n positive, M M is the Church numeral p=n^n. We iterate S exactly p times on M, then apply the result to M.

The first step gives V because M repeats a constant function a positive number of times. After that, the orbit is

    V → Z → I → V.

The final operand M turns these three phases into Z, I and M, respectively. Thus the failing condition is p ≡ 2 mod 3. For multiples of three p is zero modulo three. For n ≡ 1 it is one. For n ≡ −1 it is (−1)^n. We have proved

    F Cₙ fails to be a numeral  iff  n ≡ 5 mod 6.

The first six results are C₀, C₀, C₀, C₃, C₀ and I. I is an abstraction with one binder. Counting it as C₁ by η would destroy the example. The program always has a full normal form.

A second rejection in [arithmetic.py](../arithmetic.py) uses P x=x (λz.z x). For `00010101101000011000011011000110` the result is P applied n^n times to K M at positive n. Step one gives M. The [list lemma](06-families.md) alternates a numeral and a one-binder list for n ≥ 2. Thus even inputs from two onward fail. The initial values are checked directly.

## Using one finite graph for infinitely many inputs

[tail_flow.py](../tail_flow.py) extends the [Lambweh normal-form analysis](https://github.com/rain-1/lambweh/blob/c14ede9/nf_flow.py). At a candidate threshold h, replace the input by a grammar

    λf x.fʰ B       B ::= x | f B.

Its finite expansions are exactly the Church numerals of index at least h. The recursion is a back edge between syntax sites. We ask whether the program can have a full normal form for **any** of these inputs.

The analysis overestimates possible answers. It represents lambda closures by a code site and a finite environment of abstract addresses. Addresses retain bounded call history. The same address can represent many thunks. A variable reads every value stored at its address. At a call to an abstraction, link the argument's possible values to the parameter address and the body's possible values to the caller. At either alternative of B, link the alternative's values to the choice site. Multiple visits are free to choose different lengths, which can only enlarge the set of answers.

One additional value stands for a neutral head with normalizable arguments. A rigid variable has this value. A neutral application needs a normalizable operand to receive it. Full normalization of a lambda requires normalization of its body with a fresh rigid parameter. We track demands for those proofs separately from demands for the operator of a call. This allows erased arguments to remain divergent.

**Why an absent answer is a certificate.** Fix any finite expansion and any finite successful normal-order derivation. Project its call sites and environments to the abstract ones. By induction over the derivation, every needed head closure is represented and every demanded normalizable body or operand receives a normalization fact. In the variable case use the argument link at its binding call. For a rigid head, a full derivation includes normalization of every operand. One may therefore use a neutral fact only where those subderivations are available. At a grammar choice use the corresponding arm's inclusion. Merging addresses and independent choices never discards any of these facts. The checker verifies the closure conditions on the final sets, including both arms of each active choice. If the root was demanded and its normalization fact is absent, the supposed derivation cannot exist. Exhausting the work budget gives no certificate.

This rule supplied **559** entire divergent tails in the ledger. Each defined prefix was checked separately. For example, `000000010001101000011110011010` ignores n and returns λb c.D (λd.b (d d)), where D x=x x. The inner computation reproduces itself as an argument of rigid b forever. It has a weak head and no full normal form. The grammar proof works with h=0. We also use the same graph with an ordinary finite input to certify individual failures when a complete tail proof is unavailable.

## Replay

Run `python3 -m unittest test_census32` on goblin. The test checks the witness bound against the full ledger. The full proof search is replayed by [the census commands](32-census.md). The two other witnesses at five have finite domains and first diverge there. The result concerns the first failure of **numeral shape or normalization**. It does not bound the first divergence of a program whose earlier results already failed the shape test.
