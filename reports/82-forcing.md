# When an extra copy prevents escape

[38-bit resolutions](../results/38/resolutions.csv) C366, C170, C337 and C338 fail even at weak head. Four other programs below reach an output of the wrong shape. We apply a closed program to Cₙ, then ask for a full β-normal form exactly a Church numeral, without η. Write I x=x, K x y=x, D x=x x. Exponents on maps denote composition.

## An infinite family of growing head computations

C366 is `01000110100001100001110011100111000110`, D A with r=3 in

    A x = x (T x)
    T x = λa.x^[r] (K a).

For **every r≥2**, A A diverges at weak head, even with arbitrary trailing arguments. At r=2 this recovers [the peeler](36-loops.md). Extra copies can leave work pending instead of peeling exactly.

We will use a small head-length lemma. If leftmost weak-head evaluation of a term finishes in h contractions, an arbitrary β contraction cannot increase h. Induct on h. The case h=0 preserves the outer lambda or variable head. A contraction away from the head redex commutes past it by contracting zero or more residuals in the body, substituted argument or pending operands. The induction hypothesis applies to each residual after the head step. Consequently infinitely many head steps interleaved with arbitrary reductions suffice to prove divergence. A sequence of internal steps alone would not suffice.

Put X₀=A and Xᵢ₊₁=T Xᵢ, writing the outer lambda explicitly. For arbitrary y,

    Xᵢ y →* A^[kᵢ] y,   k₀=1,    kᵢ₊₁=r kᵢ − 1.

Expand r copies by induction. The innermost A (K y) reduces to y, consuming exactly one copy. All kᵢ remain positive. In the head position A Xᵢ takes a step to Xᵢ Xᵢ₊₁ and we can now reduce to A^[kᵢ] Xᵢ₊₁. Each outer A peels off by a head step that leaves an extra trailing argument. We reach A Xᵢ₊₁ with more pending work. The lemma proves the claim. The rule in [families38.py](../families38.py) counts r directly from syntax.

## A loop through unbounded numerical exponents

Take M=C₃, N any numeral of index at least two. In C337 set

    X₀=M,    Xᵢ₊₁ y=y Xᵢ y Xᵢ,    a=X₁, b=X₂, c=X₃.

The output is c M M. The map a preserves N and a a is numerical. We have b M=M a M a, a positive power of a. On such a power w, b w=w a w a is numerical. More generally b N is a power of a. Thus c M=M b M b reduces to a positive power of a applied to b. But

    a b = b M b M →* a^[p] b M     (p≥1).

Each outer a forces its argument at the head. We are back at a b with extra operands. In C170 the output is c^[3] M, which forces the same computation since c also puts its argument at the head.

C338 changes the update to Xᵢ₊₁ y=Xᵢ y y Xᵢ. Now a y=M y y M=y^[3] y M. Again a preserves N and b M=a M M a is w, a power of a. Hence c M=b M M b reduces to a power of b of length at least two. Applying that to M forces b w=a w w a. For w=a^[p],

    a w →* a^[3p] w M.

This is the same head obstruction. To see strictness directly, a with an operand unfolds to a term headed by that operand, and b with an operand first calls a on that operand. When powers are abbreviated by lambda terms, unfold the first application before using the head-length lemma. These proofs allow arbitrary extra operands.

## Finite failures that look just as expensive

* C43 is B B B on input two, where M=C₂, Jₓ y=y M x and B x=M Jₓ. The first J_B on B gives B M B=J_M² B, numerical since J_M B=B M M=J_M² M is numerical. The next J_B gives a positive power of B. For a fresh z, B z is λa.a M z M z. Compositions retain just one initial binder.
* C125 iterates appending M from M four times at input two, obtaining a numeral N of index q≥2. Then N K I has q unused binders over I. In C224 the step on x is x (λb.b x). At two the first value W appends two M arguments, the second is W (λb.b W)=M W M, numerical. Its final K and M produce q unused binders over M.
* C316 uses the odd lists of [note 37](37-stacks.md) with depth 3⁹ at three. Each level appends three copies of its child. On an odd numeral the first pair produces an odd numeral, so the last child gives a positive power of a list. At depth at least two this has one initial binder.

The other 24 distinct divergence certificates replay with `python3 replay38.py ../lambweh` at the revision in [note 83](83-census38.md). The original programs in each case reduce to the same term. Some certificates concern full normalization only. Run `python3 -m unittest test_tier38` on goblin to replay the structural assignments. The arguments on this page are mathematical proofs, separate from the imported certificates.
