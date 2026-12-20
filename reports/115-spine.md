# Case 19 first diverges at four

[Case 19](../results/cases41.csv) is `00010101011000000001010111011101010101010`. Compare [case 18](114-arrows.md). In both, X₀ = M = Cₙ and the answer is Xₙ M M.

    18    Xᵢ₊₁ a b = b Xᵢ a b
    19    Xᵢ₊₁ a b = a Xᵢ b b

**Theorem.** Case 19 returns a Church numeral in full β-normal form at inputs 0, 1, 2 and 3. On every input n ≥ 4 it diverges under weak head reduction, before exposing its first lambda. We use β reduction alone.

## A loop that grows a new numeral

Write E for any numeral of index q ≥ 2. Its value may change at each occurrence. Write [u]ₘ for m consecutive copies of u on the argument list. In particular E [u]₃ means ((E u) u) u. Superscripts instead mean function iteration.

Here is the key loop.

    E X₂ X₂ X₂  →*  E′ X₂ X₂ X₂

The numeral E′ can be much larger than E. Detecting equality of whole terms would miss the loop.

To see it, first note that Xᵢ applied q times to a and then given b reduces, for i ≥ 1, to

    (Xᵢ^q a) b  →*  a [Xᵢ₋₁]_(2q−1) b b.

The first copy supplies one Xᵢ₋₁. Each further copy supplies two more. In particular E X₁ X₁ b reduces to X₁ [M]_(2q−1) b b, hence to E′ b b by combining adjacent numerals. With b = X₁ this shortens a run of at least three X₁ arguments by one.

Now E X₂ X₂ b gives X₂ [X₁]_(2q−1) b b, then [X₁]_(2q+1) b b with the first X₁ in operator position. The leading X₁ X₁ X₁ reduces to M M X₁ X₁ X₁. Combine M M and shorten the run of X₁ arguments to two. The last pair consumes one b and returns two, leaving

    E X₂ X₂ b  →*  E′ b b b.

This proves the loop by setting b = X₂. No argument beyond the displayed three is needed.

## Why this proves weak head divergence

We used reductions inside a running term, including full normalization of numerical prefixes. An arbitrary infinite β reduction would be insufficient.

For a term with a weak head normal form, let h count the deterministic left-spine contractions needed to reach it, stopping at an exposed lambda or variable head. A single β contraction anywhere cannot increase h. Prove this by induction on h. At zero the head form persists. A head contraction lowers h by one. Any other contraction is in the head redex's body, its operand or a trailing argument. Doing the head step first leaves zero or more copies of that contraction, depending on substitution. Contracting those copies reaches the same term as doing the other contraction first and then the head step. Each copy is covered by the induction hypothesis since the head step already lowered h. Thus the original non-head contraction cannot increase h either.

Each trip around the loop starts with an actual head contraction of a numeral. A finite h would strictly decrease on every trip. This is impossible. The argument works with any trailing arguments, and the same lemma transfers divergence back through the finite reduction to the loop.

## Why it starts at four

For i ≥ 2, Xᵢ M M reduces to M [Xᵢ₋₂]_(2n−1) M M. At height two only numerals remain. At three, the run of X₁ shortens to two, then disappears against the first M. Zero and one pass by direct reduction.

For any j ≥ 2 a prefix E Xⱼ Xⱼ b reduces to E′ followed by at least three copies of Xⱼ₋₁ and then b b. Indeed the calculation above first gives a run of 2q+1 copies of Xⱼ₋₁ in operator position. For k ≥ 1,

    Xₖ Xₖ u  →*  Xₖ₋₁ Xₖ₋₁ u u u.

Repeat with u equal to the next copy in the run until M M is in front. Thus every height at least four reaches the loop by descending to a run of X₂.

## The family checked by the prover

[spine41.py](../spine41.py) admits a numerical seed, two numerical arguments, any positive product of numerical clocks, and an arbitrary suffix. The first argument can also be I, which removes one level. The constructor may supply r ≥ 2 copies of b.

For this family put s = 1+r(q−1) in place of 2q−1. For i ≥ 2 the reduction of E Xᵢ Xᵢ b gives E′ followed by

    s + r − 2 + 2(i−1)(r−1)

copies of Xᵢ₋₁ and r copies of b. The first expansion gives s+r copies in operator position. Descending each leading pair adds 2(r−1) copies of the third operand. At the end two numerical operands combine. For i = 1 the result is just E′ followed by r copies of b. When r ≥ 3 even a run of three X₁ arguments never shrinks, since each step replaces three by r. Thus a height of three already suffices. For r = 2 use height four as above.

The automated test only claims divergence at its witness. The exact domain theorem above concerns case 19. A second expression, with I as its first argument, is rejected at five. Run `python3 -m unittest test_round12.Mathematics.test_pair test_round12.Mathematics.test_spine` for the syntax, small input and argument-count checks, and `python3 round12.py` to replay.
