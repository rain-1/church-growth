# Nine 21-bit functions that terminate on every input

We ask whether F Cₙ has a full beta-normal form for every Church numeral Cₙ, including zero. All nine open 21-bit cases from the [pilot](../results/pilot/atlas.csv) are total. The [new rules](../positive.py) also prove 69 other previously open programs total. The other ten are covered by [note 5](05-first-failure.md).

## What does a single iteration preserve?

The first program in enumeration order is

    000110000001100110110
    λn.n (λx y.y (y x)).

Start with a variable z. One step makes λy.y (y z). The next wraps the previous answer with a new λy.y (y …). In the final term λz.… each layer adds a binder, two applications and two index-zero occurrences. That costs ten bits. It also moves z one binder farther away. Thus the answer costs **11n+4** bits.

The nearby program 000110000001110011010 has step λx y.x (y y). After n positive steps its answer is λz y.z Tₙ, where T₀ = y and Tᵢ₊₁ = Tᵢ Tᵢ. Indeed each new step replaces the preceding argument by y y. There are 2ⁿ leaves and one fewer applications, so the full answer costs **7+4·2ⁿ**. At zero it costs four.

Why can one induction handle both? Write R for terms with variable-headed normal forms. The first step function turns a normalizing x into an operator that maps R to R. The second turns an operator mapping R to R into another such operator, since y y belongs to R whenever y does. The initial z has that property. In the general search it helps to allow extra unused lambdas too.

## A class that absorbs arbitrary numbers of unused binders

All classes below are closed under beta conversion. Use open terms and capture-free substitution. Let S mean normalizable. Define W by allowing any finite number of unused leading binders before a member of R. Then

    R ⊆ W ⊆ S          W S ⊆ W.

With a binder present, one application discards that binder and the argument. At depth zero the variable head retains the argument, which normalizes by assumption. This proves the rule at all depths. The checker admits rigid values and chains of constant closures ending in a rigid or W value.

Define A → B to consist of members of S that take every member of A into B. To check membership, prove normalization separately and apply the abstract operator to an arbitrary member of A, checking that its result belongs to B. The normalization check matters when the domain is restricted. For example a function could normalize on a particular numeral that erases a divergent argument, yet fail to normalize in isolation.

For J = W → W and x in J, the first example on y in W gives y (y x) in W. The second gives x (y y) in W. In both cases the produced lambda normalizes by taking y fresh, so these are proofs of closure in J. Every rigid starting value belongs to J. This explains the identical 17-judgment proofs despite the different size laws.

## When a single state is too precise

The eighth program is 000101100001100011010. Put K a b = a and h x = x (K x). We must evaluate hⁿ Cₙ. For positive n,

    h Cₙ       = Cₙ (K Cₙ)  →* K Cₙ
    h (K Cₙ)   →* Cₙ.

Positive iteration of a constant function gives the same constant function. The sizes therefore alternate between 5n+6 for even n and 5n+8 for odd n. The even formula also holds at zero by direct reduction.

The orbit procedure starts with the first image of the seed, checks normalization of every visited class and computes a successor containing every possible next value. When a class repeats, induction covers every positive iterate, including any finite transient. It can then return S. A repeated class alone does not establish normalization. Every step and membership proof must already be finished.

## Automatic search and limits

The [original evaluator](01-totality.md) already tried a single invariant. The extension tries orbits, W, normalizing functions between candidate classes, and more selective abstraction of affine terms. If A → A is established then any positive composition power belongs to A → A by induction. A normalizing operator may also be applied to a member of R since substitution of a neutral normal form in a normal body creates no beta redex. Candidate failure is inconclusive.

Across the original 88 open rows, the first successful new policies were wrapped (58), orbit (14), numeric (3), arrows (2) and linear (1). These count search choices, not distinct theorems. Zero is checked separately by actual normalization. The new classification is computer-assisted, with the evaluator and the arguments above in the trusted base.

On goblin run python3 atlas.py and python3 -m unittest test_atlas.Tests.test_size_laws test_atlas.Tests.test_archive. The size-law tests compare the three formulas through input nine. The all-input arguments are above.
