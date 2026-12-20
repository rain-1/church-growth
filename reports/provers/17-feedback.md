# 17 · Four more bits can beat every fixed seed tree

[Guide](README.md) · [Family generator and comparator](../../feedback_ladder.py) · [Seed recognition](../../growth37.py) · [Full argument](../160-feedback-ladder.md) · [Champion exposition](../159-fast-growers.md)

**Claim.** For a family of strictly numerical programs with two parameters, the eventual comparison of running maxima is lexicographic. Compare the number of feedback levels first. Compare the seed trees only at equal levels. A single extra level beats **every fixed finite enlargement** of the seed at the preceding level.

## The family and its parser

Take the application tree Q from [chapter 16](16-tree-clocks.md), with all leaves a. Move it from the operator position into the seed position.

    V_Q t a  = a t Q(a) a
    H₀,Q     = (λb.b b) V_Q
    H₁,Q     = (λb.b (b b)) V_Q
    H₂,Q     = (λb.b (b (b b))) V_Q

Thus H at level k+1 is β-equivalent to V_Q applied to H at level k. With m leaves the source has 25+4m+4k bits. The outer binder shares the constructor in the source only. The output score still charges every copy.

The parser requires an application whose left child is a lambda. Follow its body's right spine, requiring variable 0 on each left branch and at the final leaf. Subtract one from the application count to obtain k. Match the fixed V skeleton and reuse the tree recognizer for Q. Return unsupported if the pattern fails or the Boolean test at zero is false.

Indeed at zero, V_Q t Z reduces to Q(Z) Z since Z t = I. This equals Z exactly for Q(Z) = I. At one Q gives C₁. Level zero reduces to C₁, and each higher level preserves that answer. These small cases use ordinary β alone.

## Derive the index function

Let q(x) be the tree index. An accepted tree has at least two leaves, so q(x) ≥ xˣ for x ≥ 2. At level zero fix the current input x. Define

    h₀(y)      = y raised to q(x)
    hⱼ₊₁(y)    = y raised to hⱼ^⟨y⟩(q(y))
    H₀,Q(x)    = hₓ(x).

Here H denotes the output index as well as the program. With a numerical map in the t slot, Cᵧ t Q(Cᵧ) iterates that map y times starting at q(y). Applying the answer to Cᵧ gives the power of y. With t = V_Q itself, Cₓ instead iterates the **row constructor** x times on the seed numeral C indexed by q(x). That numeral acts as the initial map h₀. For all subsequent feedback levels we get the simpler recurrence

    Hₖ₊₁,Q(n) = n raised to Hₖ,Q^⟨n⟩(q(n)).

Nested induction on finite row indices, iteration counts and feedback levels proves total numericality. All maps increase and exceed their inputs on the tail. Their running maxima eventually agree with the current scores.

For Q(a) = a a the 37-bit winner has level one. At input two it starts at four, calls H₀ on four, then calls H₀ on **that answer** before taking a final power of two. The second call builds as many rows as the first result specifies.

## Bound a level-zero call uniformly

Define A₀(y) = y² and Aⱼ₊₁(y) = Aⱼ^⟨y⟩(y). For each fixed accepted Q and all sufficiently large x,

    Aₓ(x) ≤ H₀,Q(x) ≤ A_(2x+2)(x).

The lower bound follows because the initial row dominates squaring and each successor performs y calls from at least y. For the upper bound A₁(z) = z raised to 2ᶻ dominates zᶻ. Each application in the tree fits under one A₁ call on an upper bound for both children. For y ≥ x ≥ max(2,m), m−1 calls cover q(y), with one more covering y raised to q(x). Thus A₂(y) bounds both.

Suppose hⱼ ≤ Aᵣ on that range, with r ≥ 2. One Aᵣ call covers the seed, y calls cover the loop and one more covers the last power. These y+2 calls fit within two Aᵣ₊₁ calls since the second starts at a larger argument. Two such calls fit inside Aᵣ₊₂. Starting at level two and adding two per row proves the claimed upper bound.

## Two calls suffice to overtake another tree

Fix accepted Q,R. We claim Hₖ,R(n) < Hₖ,Q(Hₖ,Q(n)) eventually. At level zero take z = H₀,Q(n). Eventually z > 2n+2, and the next call reaches at least A_z(z) > A_(2n+2)(n). This proves the base.

Assume the two-call inequality at k. Compare Hₖ₊₁,Q(n²) with Hₖ₊₁,R(n). The Q computation has n² calls. Spend one to exceed the other seed r(n), which is bounded by A₂(n) for large n. Every level of H dominates the level-zero diagonal bound on this tail. Spend two more Q calls for each R call using the induction hypothesis. All arguments remain large enough. Since 1+2n ≤ n² for n ≥ 3, the larger computation wins, also having the larger final base. One Hₖ₊₁,Q call at n already exceeds n². A second therefore beats Hₖ₊₁,R(n), completing induction.

Now one Hₖ₊₁,Q call at n exceeds two Hₖ,Q calls at n. This proves the unequal-level comparison. At equal levels, the eventual sign of q−r transfers through the initial seed exponents, every row and then every feedback recurrence by monotonicity. Exact equality transfers too.

```python
import blc, feedback_ladder as ladder

champion = ladder.program(1)
deeper = ladder.program(2)
larger_seed = ladder.program(1, (0, (0, 0)))
assert blc.encode(champion) == "0100011001101000000101011011001101010"
assert len(blc.encode(larger_seed)) == len(blc.encode(deeper)) == 41
assert ladder.compare(deeper, larger_seed) == 1
assert ladder.compare(larger_seed, champion) == 1
assert ladder.compare(ladder.program(1, ((0, 0), 0)), champion) is None
```

The Python procedure implements a theorem about fixed trees. It does not construct the enormous values or check the inequalities in a proof assistant. The [exhaustive upper bound](../84-ceiling38.md) reaches 38 bits. This comparison identifies a faster 41-bit program within a family and leaves open the winner among all 41-bit sources.
