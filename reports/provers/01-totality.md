# 1 · One proof for every positive input

[Guide](README.md) · [Abstract evaluator](../../positive.py) · [Exact readback](../../normal_size.py) · [First census](../01-totality.md) · [Further invariants](../04-invariants.md)

**Claim on success.** For a closed program F, every F Cₙ with n ≥ 1 has a full β-normal form. Prove the zero case separately. This establishes totality of the size function even when the outputs have no numerical interpretation.

Consider F = λn.n K with K = λa b.a. For n positive we get λx.Kⁿ x. Each further K wraps another unused binder around x. No finite bound on the number of lambdas describes the answer. All these terms have an affine representative. This one observation covers the whole family.

## Evaluate with classes in place of operands

Use β-conversion throughout. A class denotes a set, and an application judgment A B ⊆ C must work for **every** independent choice from A and B. An environment lists classes with the innermost binder first. Intern class descriptions so structurally equal descriptions have the same ID.

* Read a variable at its environment index. At an application read both children, then apply their classes. An ordinary closure saves its body and the environment prefix needed by free indices. Apply it by prepending the operand and reading the body. An unused binder can store its result class directly.
* N denotes positive Church numerals. N N ⊆ N since Cₐ Cᵦ reduces to C indexed by bᵃ. In general N A ⊆ P(A), where P(A) contains λz.aᵏ z for a fixed a ∈ A, k positive and z fresh. N P(A) ⊆ P(A) by multiplying lengths. Identity and a constant lambda absorb any positive composition power of themselves.
* R denotes a rigid variable head with normalizable arguments. R takes any normalizable argument back to R. NORMAL denotes arbitrary normalizable terms. Combining two NORMAL values is unsafe. The enhanced rules allow NORMAL applied to R, since substituting a rigid normal form for a variable creates no redex at the boundary.
* AFFINE admits a representative using each bound variable at most once. Contraction preserves affinity and strictly decreases tree size. Two affine terms can be applied after renaming their binders apart. Repeating an affine operator in λx.aᵏ x also stays affine since only x is bound across copies, and it occurs once.
* SAFE maps every normalizable argument to a normalizable result. Positive powers preserve this property. WRAPPED permits any finite string of unused binders around R. One application either removes a binder or extends a rigid spine. A normalizable operand suffices.
* An arrow A → B requires a normalizable operator and a proof that its application to A lands in B. For J = R → R, the search also tries J → J, N → J and WRAPPED → WRAPPED. Iterating any endomorphism a positive number of times preserves its action on the domain.

A normality request for a constant checks its body. For an ordinary closure or a power, apply it to R and prove the resulting class normalizes. In particular one may choose a new variable. Opening an exposed lambda with that variable just renames the parameter. Confluence transfers normalization to the starting expression. This argument also shows that SAFE operators normalize.

## The inductive step the machine has to find

For P(A) applied to X, compute the first image Y. Prove A Y ⊆ Y. Then aᵏ x belongs to Y by induction on k starting at one. Some attempts widen Y to a class W. Both obligations are essential.

    first image ⊆ W          A W ⊆ W
    ─────────────────────────────────
              P(A) X ⊆ W

In particular a lambda L is β-equivalent to λz.L z, so a first image made of lambdas can be widened to its positive powers. Verify stability of the **widened** class before accepting. A rigid variable would require η here. An alternative policy follows up to 64 distinct image classes, checks normality of each and forgets the phase once a class repeats. This works even when no individual phase is invariant.

Memoize only proved application and normality judgments. Reentering an unfinished one fails the attempt. Induction on completion order and the inner induction on k justify every accepted rule. The default engine allows 3,000 judgments including pending requests, 160 pending and three times the judgment limit in value slots. It tries delayed bodies, early constant evaluation, extraction of binder-independent subterms, affine and safe classes, then wider invariants and specialist routines. Early extraction is valid when every free index lies outside all crossed binders. The rewritten index addresses a new captured slot beyond them.

## Do not forget zero

The closure reader forces only the head. It saves suspended operands in environments. At a returned lambda it opens the body at a fresh level d, adds two bits and continues at depth d+1. A rigid head introduced at level ℓ contributes d−ℓ+1 bits, since its index is d−1−ℓ. Add two bits and the recursively computed size for each argument. Memoization reuses a calculation while charging every occurrence. A completed readback is a constructive normalization proof.

```python
import atlas, normal_size, positive

F = ((0, atlas.K),)                       # λn.n K
proof = positive.search(F)
assert proof and positive.validate(F, proof)
assert normal_size.closures((F, atlas.numeral(0))).bits == 4
assert normal_size.closures((F, atlas.numeral(3))).bits == 13
```

At n = 0 the result is I. The next chapter explains why this single input already prevents F from qualifying for the strict numerical atlas. Through 20 bits the [pilot](../01-totality.md) found 1,970 total programs among 1,972. The [later domain census](../23-census.md) needed many additional techniques. Neither an unproved class inclusion nor failure of an eager operand calculation establishes divergence.
