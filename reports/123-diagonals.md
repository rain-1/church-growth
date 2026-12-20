# Case 68 and the fixed diagonal

The term is `00010101011000000110000101101110110101010`. Use full β-normalization without η to recognize numerals, and call by name stopping at the first exposed lambda to test the head.

    M = Cₙ                      L(a,b) = λc.c a b
    X₀ = M                      Xᵢ₊₁ b = b L(Xᵢ,b)
    answer = Xₙ M M.

**Theorem.** Inputs 0 through 3 give Church numerals. Every input from 4 onward diverges at weak head. In particular there is no further return to numericality.

## The diagonal does not need to grow with the input

Fix n ≥ 4. Every Xⱼ with j > 0 is strict in its argument. If its argument diverges before exposing a lambda, the application diverges too.

Write Dⱼ = Xⱼ Xⱼ. For j > 0,

    Dⱼ →* Xⱼ L(Xⱼ₋₁,Xⱼ)
       →* Dⱼ₋₁ L(Xⱼ₋₁,Xⱼ) Xⱼ.

Indeed L(a,b) L(a,c) reduces to a a c b. Divergence of any one diagonal propagates to all higher diagonals.

To connect this to the answer, let h ≥ 2, put j = h−1 and consider Xₕ U V for any two numerals of index at least two. This iterates L(Xⱼ,U) on V. Its first step gives V Xⱼ U, which iterates Xⱼ on U. Write Y = Xⱼ U = U L(Xⱼ₋₁,U). The second step of that inner iteration gives

    Xⱼ Y = Y L(Xⱼ₋₁,Y).

The first action of L(Xⱼ₋₁,U) on L(Xⱼ₋₁,Y) exposes Dⱼ₋₁ in operator position. All remaining copies of either L or Xⱼ are strict. Thus divergence of Dₕ₋₂ suffices. This argument also allows extra operands after the first two arguments of c in L, since the same divergent head is exposed.

## Twelve finite proofs for all n ≥ 4

The [guarded checker](122-guard.md) proves D₃ diverges for all n ≥ 4. Use cutoff four and modulus twelve. The representatives are 4 through 15. Each proof closes with one immediate divergence hypothesis and no probe. The checker treats the index as a whole class, including when a power has a different actual repetition count on its next visit.

For example, at input four a recurring subproblem is X₁ applied to an even composition power of X₁. In the following calculation E denotes an even numeral of index at least four and Y = X₁^p with p even and at least four. First X₁ E is L(M,E) iterated an even number of times, viewed as a function. Applying X₁ once more gives an even numeral. To see the return, set A = L(M,E)^q where q is the index of E. Then X₁ A = A L(M,A). The first copy of L(M,E) gives M M A E. Here A on a numeral is again numerical of even index, since each copy appends two numerals. Thus M M A E and all subsequent steps are numerical of even index.

Consequently Y M is an even numeral. Expand

    X₁ Y = Y L(M,Y)
    X₁ L(M,Y) = M M L(M,Y) Y.

Each copy of L(M,Y) on an even power W of X₁ gives W M Y, another even power of X₁ of length at least four. Thus the second line gives such a power Y′. There are p−1 further X₁ applications in the first line. The first is the original problem X₁ Y′ again, and the others are strict. This explains a loop whose numerical parameters change. The finite-budget proof in note 122 justifies the recurrence. The other residue classes are checked by the code.

Now the fixed D₃ result covers every height h ≥ 5. The program at n = 4 is checked separately using its exact iteration count. Direct normalization checks 0 through 3.

## Executable certificate

[diagonal41.py](../diagonal41.py) constructs the fixed diagonal by substitution. It searches heights up to five and moduli 2, 6 and 12. It never uses the sampled behavior of the original program to infer a period. The small prefix is checked independently up to the point where the fixed diagonal applies. The argument works for any tower clock of at least n on n ≥ 4 recognized by the checker.

Run `python3 -m unittest test_round13.Mathematics.test_domains`. The entry for case 68 in the [domain file](../results/domains13.csv) has prefix `++++-`, two negative tail signs, height 3, offset 2 and twelve zero delays. The proof gives the exact domain without a size comparison for the four finite outputs.
