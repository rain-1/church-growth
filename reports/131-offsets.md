# Case 83 and the difference between two heights

[Case 83](../results/cases41.csv) is `00010101011000000111001100001101110101010`. Put M = Cₙ and R a b = b a. We have

    X₀ = M
    Xᵢ₊₁ b = Xᵢ (b (R Xᵢ))
    answer = Xₙ M M.

**Theorem.** Every answer has full β-normal form Cₘ for some m, without η. Moreover m ≡ nⁿ modulo 12 whenever n ≥ 8. This congruence is a consequence of the proof and does not give the exact index.

## The missing information

Split the step into two definitions. First form Aᵢ = λb.b Xᵢ. Then form Xᵢ₊₁ = λb.Xᵢ (b Aᵢ). Each new function uses its own argument once and captures only earlier definitions, so the [stage lemma](130-stages.md) proves finite evaluation of the applications, including their powers.

A short identity shows the difficulty with classifying heights independently.

    Xᵢ₊₁ Xᵢ = Xᵢ (Xᵢ Aᵢ)
    Aᵢ Aⱼ   = Xᵢ Xⱼ.

The same level can reappear on both sides of an application. If a level is represented only by its parity after height eight, two references to it can independently choose different predecessors at the boundary. In the 11 modulo 12 branch, the plain table with cutoff eight and period two returns both a numerical possibility and a power of A₀. That second possibility prevents certification.

## One moving height

In [stages41.Offset](../stages41.py) exact heights and expressions of the form **i + 2t** are different objects. Every symbolic height in a single request uses the *same* t ≥ 0. For example, a pair (10 + 2t, 9 + 2t) is always adjacent. For a table key we can subtract a common even number from all moving heights so the least lies at eight or nine. This only broadens the family. The old request occurs at a later parameter of the new one.

When expanding a symbolic application there are two branches.

1. For t = 0, replace all moving heights by their exact starting heights at once.
2. For t ≥ 1, add two to every moving offset and start t again at zero. Now expand the operator body. If the previous level is needed we can subtract one with room to spare.

Every new request is normalized again. Only results at **fixed** levels can be exported from a symbolic table entry. Otherwise the checker declines the proof. This restriction means that callers do not have to reconstruct the parameter transformation to interpret their answers. Powers and the intermediate A operators are evaluated inside the request, so they can still use moving levels in intermediate calculations.

The two branches cover all parameters. Normalizing a request can add cases but never removes one. To justify the closed table, induct on the finite concrete application derivation from the stage lemma. In the exact branch use the expansion of the exact key for that same application. Each body call then uses a proper subderivation. In the moving branch the body is expanded immediately, again giving proper subderivations. The rule for groups of twelve repeated applications is the one in note 130. Thus the proof does not assume that revisiting a table key proves termination.

## The complete certificate

For n ≥ 8, use modulus twelve for numerical indices and powers, and period two for the height. The rows below cover every input, since n and n+12 have the same residue and tower parity. The residue zero describes positive indices divisible by twelve.

| Representative n | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sole output index mod 12 | 4 | 9 | 4 | 11 | 0 | 1 | 4 | 3 | 4 | 5 | 0 | 7 |
| Table entries | 114 | 116 | 100 | 154 | 114 | 92 | 114 | 118 | 78 | 103 | 131 | 93 |

These residues are precisely nⁿ modulo 12, by considering parity modulo four and divisibility by three. We checked zero through seven independently. Run `python3 -m unittest test_round14.Mathematics.test_stages` and `python3 round14.py`. The numbers of entries measure this particular proof construction. We have no minimality result.
