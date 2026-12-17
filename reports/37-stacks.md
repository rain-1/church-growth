# Why the fifth input breaks the trailing-argument family

All programs here use Church inputs M=Cₙ, full β-normalization without η, and the strict test of [note 35](35-carriers.md). We use P for a generic Church numeral of index at least two, sometimes writing p for its index. Different occurrences may have different indices. Write H for a map sending every P to a P. Superscripts on functions denote iteration. All the structural tests below are in [higher.py](../higher.py). The syntax of a power of a map means its β-composition under a fresh binder.

## Putting an old function at the end

Consider the 34-bit program

    0001010101100000010111010110101010
    λn.n (λa b.a b a) n n n.

Set T₀=M and Tᵢ₊₁ b=Tᵢ b Tᵢ. Its output is Tₙ M M. It succeeds at zero through four and fails at five. The failure is a normal form with only one initial binder. No expansion of the enormous index is needed.

Here is the calculation. Allow T₀ to be any P. For any h in H,

    T₁ h = T₀ h T₀ = h iterated on T₀, a P
    T₂ h = (T₁ h) T₁ = a positive power of T₁.

In particular T₁ belongs to H since P is contained in H. Also T₂ applied any positive number of times to a P gives a positive power of T₁ by the second line. Hence T₁ T₂ = T₂ iterated on T₀ is such a power, and T₁ applied at least twice to T₂ gives P. It follows that

    T₃ h = (T₂ h) T₂ is P
    T₄ h = (T₃ h) T₃ is a positive power of T₃.

The exponent in T₂ h is at least two. T₃ belongs to H. Every positive iterate of T₄ from a P gives a positive power of T₃.

Now T₃ T₄ = ((T₄ iterated on T₀) T₁) T₂. The parenthesized result is P because T₃ sends H into P. Thus T₃ T₄ is a power of T₂. Likewise T₃ applied to any positive power of T₂ gives another power of T₂, since iterating T₂ from T₀ yields a power of T₁ which takes T₁ to P. Consequently

    T₅ M = (T₄ M) T₄ is a power of T₂
    T₅ M M is a power of T₁.

Both T₁ and T₃ have a single initial binder and a bound-variable head when supplied a fresh variable. In detail T₁ x = x iterated on T₀, and T₃ x appends T₁ and T₂. These fixed terms normalize by the same open expansion. Composing them any positive number of times preserves a neutral body under the first binder. Therefore the last line cannot be a numeral. In contrast T₂ M M, T₃ M M and T₄ M M are all in P. Inputs zero and one are checked independently.

The same calculation rejects three relatives at input two. Iterating T₂ twice on M gives a power of T₁. Starting from T₀=M M gives T₂ M of that shape too. With count n^n the result at two is T₄ M, a power of T₃.

## Putting the old function inside the argument

Change the update to Sᵢ₊₁ b=Sᵢ (b Sᵢ), again with S₀ any P. Then **every Sᵢ belongs to H**. The induction also gives Sᵢ Sⱼ in P for all i,j ≥ 1.

Suppose the H claim is known through i. For positive indices at most i, reduce Sᵤ Sᵥ to Sᵤ₋₁ (Sᵥ Sᵤ₋₁). The inner pair has smaller index sum. At index zero on the right we have a P argument. The outer operator preserves P. This proves the pair claim on the current range. To extend H, Sᵢ₊₁ P = Sᵢ (P Sᵢ). For i=0 this is ordinary numeral arithmetic. Otherwise expand once to Sᵢ₋₁ ((P Sᵢ) Sᵢ₋₁). The first of p applications gives P by the pair claim or the zero-index case. All remaining steps preserve it. This proves the induction, covering positive iteration counts, further numeral arguments and numerical seeds M or M M.

## Lists of lists

Write Wₖ(X)=λz.z X … X with k copies. Suppose X X and (P X) X are in P for every P. This holds for numeral X and for K M. For any positive k,l of the same parity,

    Wₖ(X) Wₗ(X) = X applied to k+l−1 copies of X.

The first operand gives P, then each pair gives P. For **even** k the value Y=Wₖ(X) therefore satisfies the same two hypotheses, since P Y=W indexed by pk on X. Moreover Y P is in P by consuming copies in pairs. Thus repeatedly replacing X by W₂(X) gives a map preserving P after every positive number of replacements. This proves the even-list acceptances.

For the update X ↦ M (λz.z X), choose input three. It builds W₃(X). Every numeral arising from the odd seed has odd index by exponentiation. The preceding pairing argument applies throughout with odd indices, odd lengths and odd P. For Y=W₃(X), Y P reduces to P′ X for some odd numeral P′ after consuming the first pair. Thus at nesting depth d≥2 applying to an odd P drops the depth by one and leaves an odd length at the new top. Two levels of lists over the same child and of odd lengths consume each other to give P.

Specifically let X₀ be the seed and Xᵢ₊₁=W₃(Xᵢ). The four witnesses at three are X₃ P with seed M M, X₂₇ P, X₃ P P, and three iterations of X₃ from M. The first three leave nonempty lists by depth. For the last, the first result is an odd list over X₁. Applying X₃ gives that list applied to X₂ three times. Its first operand yields P by the common-child rule and the remaining pair yields P. The third application of X₃ gives a list again. All these lists have one initial binder.

## Odd powers without expanding them

At input three set X₀=M and Xᵢ₊₁ y = y applied d times to Xᵢ, meaning yᵈ(Xᵢ), for d=1 or 2. Put J=X₁, L=X₂ and U=X₃. All numeral indices and all composition counts below are positive and odd.

* J maps P to P and J J is P. For d=2 the latter is J (J M). Hence every positive J power on J gives P.
* L P is an odd power of J. L applied to an odd power of J gives P. Odd powers of L exchange these two classes.
* L L is P for d=1 and a J power for d=2, by expanding Lᵈ(J). Thus U applied to an odd power of L gives P in either case. For d=2 use the previous exchange twice, first starting at L and then at the resulting J power.
* U P is an odd power of L. Odd iterations of U from P therefore end at an L power. Applying U P to another P or iterating U P an odd number of times on P gives a J power.

Powers of J and L normalize with one binder by their rigid-variable heads. These statements cover the five odd-power rejections, including nine iterations of U at three. The bit strings and witnesses are in [resolutions.csv](../results/34/resolutions.csv).

## Limits and replay

Run `python3 -m unittest test_extend` on goblin after [the new census](35-carriers.md). It checks the program shapes and verdict assignments and compares with finite evaluations when available. An argument about an infinite family or a gigantic finite power still needs mathematical review. No totality claim for all other inputs is needed for the rejections.
