# The same clock, a faster diagonal

[39-bit case 331](../results/39/round2.csv) passed inputs 0, 1 and 2. At 3 our earlier evaluator gave up. The new [power observations](87-powers.md) prove that it returns a Church numeral on every input. **It eventually beats the 33-bit champion even though both build exactly nⁿ levels.** It loses to the 37-bit tree clock and hence to the [feedback champion](66-feedback.md).

    000101010110100001110000111001101101010
    λn.n n (λx.n (λb.x (b x))) n n

Use full β-normalization without η and the running maximum of unshared output size. The size of Cᵧ is 5y+6. Superscripts in brackets mean composition, so f^[k](x) is k iterations of f starting at x.

## Two things one must remember

Fix M=Cₙ for n≥2 and let Q be any nonempty application tree whose leaves are M. Write Q=Cₚ. The given program uses Q=M M, hence p=nⁿ. Define

    X₀ = M
    Tᵢ b = Xᵢ (b Xᵢ)
    Xᵢ₊₁ = Tᵢ^[n].

The answer is Xₚ M. Knowing how Xᵢ acts on numerals alone is insufficient. A numeral fed to Tᵢ makes Xᵢ act on a power of itself. Keep both indices

    Xᵢ Cᵧ       = C indexed by fᵢ(y)      for y≥2
    Xᵢ (Xᵢ^[k]) = C indexed by gᵢ(k)      for k≥1.

Then the exact recurrences are

    f₀(y) = y^n
    g₀(k) = n^(nk)
    fᵢ₊₁(y) = gᵢ^[n](y)
    gᵢ₊₁(k) = gᵢ^[n−1]( fᵢ( gᵢ^[nk−1]( fᵢ(gᵢ(1)) ) ) ).

Indeed a composition power of M is C indexed by n^k. On numerals Tᵢ acts by gᵢ. For the last line the first Tᵢ acts on Tᵢ^[nk], giving Xᵢ (Tᵢ^[nk] Xᵢ). Inside this expression Tᵢ Xᵢ is Xᵢ (Xᵢ Xᵢ) with index fᵢ(gᵢ(1)). The remaining nk−1 steps act on numerals. Apply Xᵢ and finish the other n−1 steps. This proves normalization by induction. All the X and T terms have abstraction form, so the one-copy composition rule needs only β.

At zero every tree evaluates to Z=C₀ or I. The new program gives Z for Q=I and I for Q=Z, the same test as [the old family](42-tree-clocks.md). At one every tree gives C₁. Unfolding one update gives C₁ again. Thus the same trees qualify for both families.

## Comparing two arbitrary trees

For the old family with tree R of index r(y), the rows are

    h₀(y) = y^n
    hᵢ₊₁(y) = y^(hᵢ^[r(y)](y)).

Its answer is h at level r(n) on n. The [comparator](../coupled40.py) first compares the level counts by hereditary powers. **When the levels agree, the coupled family wins.** Within either family equal clocks give equal tails. The following proof allows any fixed finite trees. All estimates are uniform in the level, on y≥n for sufficiently large n.

### Different heights

Use A₀(y)=y² and Aᵢ₊₁(y)=Aᵢ^[y](y). Both fᵢ and gᵢ increase in their arguments and gᵢ(1)≥n. We have

    gᵢ₊₁(y) ≥ gᵢ^[y](y).

Indeed g₀(z)≥z² for z≥2. Inductively each gᵢ increases every integer z≥2 by at least one (the same recurrence proves this for all z≥2). Starting at fᵢ(gᵢ(1))≥n, the first y−1 of the ny−1 applications reach at least y. There are at least y applications left, and fᵢ never decreases an argument ≥2. Hence gᵢ≥Aᵢ and fₚ(n)≥Aₚ(n) for p≥1.

Both fᵢ and gᵢ are bounded above by A at level 2i+1. The base follows from n y≤y²≤2^y. If the current level is s, each next row fits within y²+y+2 applications of Aₛ from y, counting gᵢ(1) as at most one. Two applications of Aₛ₊₁ suffice, since the first already exceeds y²+y+2. Thus two additional levels suffice.

Similarly Aᵢ≤hᵢ≤A at level c+2i for a constant c depending on R. Computing the fixed tree r(y) fits under a fixed row by [note 66](66-feedback.md). Start with s at least that high. One Aₛ₊₁ step reaches at least r(y), a second pays for the repetitions, and another pays for the last power since A₁(z)≥z^z. This closes the induction.

Different tree counts eventually differ by a factor at least n by [note 42](42-tree-clocks.md). The larger lower bound therefore beats the smaller upper bound. This also puts the coupled programs below the feedback champion, since all the level counts here are primitive recursive.

### The tie

The crucial comparison is offset by one row.

    hᵢ₊₁(y) ≤ gᵢ^[2](y)     for i≥1.

For the base, h₁(y)=y^(y^(n^r(y))) is a fixed expression in powers. It is at most g₀^[b](y) for a fixed positive integer b. Each power of two previously bounded operands costs at most two g₀ steps on their maximum z, since g₀^[2](z)≥z^z. Thus h₂(y) costs at most b r(y)+2 steps of g₀. Now g₁(y)≥g₀^[y](y) eventually exceeds b r(y)+2 by the same fixed-expression bound. A second g₁ pays for all the steps.

Inductively hᵢ₊₂(y) costs at most 2r(y)+2 steps of gᵢ. The first gᵢ₊₁(y) already exceeds this count since gᵢ₊₁(y)≥g₁(y), and the second pays for all the steps. This proves the offset comparison.

At equal height p≥2 the old answer is therefore at most gₚ₋₁^[2](n). The new answer is **gₚ₋₁^[n](n)**. Strict increase finishes the proof. All tails increase with n by the recurrences and the increasing tree counts (the coupled rows increase with level in the g coordinate). Finite prefixes are eventually overtaken, so the comparisons hold for running maxima.

Run `python3 -m unittest test_continue40.Continue40.test_order` to check recognition, small inputs and comparison dispatch. The inequalities are mathematical proofs. This orders two infinite families without claiming a maximum through 40 bits.

To reproduce the direct comparison with the 33-bit champion, run

    python3 coupled40.py 000101010110100001110000111001101101010 010001101000000101010110101101010

The answer is `left wins`. The two operands are closed BLC programs. Replacing the second operand by `0100011001101000000101011011001101010` gives `right wins`. The comparator also recognizes the strict feedback family via [note 66](66-feedback.md). Its two-round lower bound exceeds every level count used here, including when a larger accepted seed tree replaces the original seed. The procedure declines unrecognized syntax and clocks failing the zero-input test.
