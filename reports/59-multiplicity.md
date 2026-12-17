# A second hierarchy hiding in the repetition count

The fastest new always-numerical program at exactly 36 bits is C47.

    000101011000011000010110110100011010
    λm. m (λa.a (λb.b a b)) (λz.m) m

Give it M=Cₙ and take the full β-normal form without η. A Church numeral of index y costs 5y+6 unshared bits. [Note 51](51-depth.md) proves numericality. Here we prove that its **running maximum ranks fifth through 36 bits**. The lower bound in [note 53](53-ceiling.md) counted the ranks it constructed. We can almost double that bound.

Write V(a)b = b a b. For large n the first step drops the constant binder. Put A₀=M and

    Xᵢ = V(Aᵢ₋₁),    Aᵢ = Aᵢ₋₁ Xᵢ = Xᵢ to composition power qᵢ.

This follows from preservation of the right constructor, including its captures, proved in note 53. In particular q₁=n. Use g₀(x)=x^n, gᵢ₊₁(x)=gᵢ iterated x times from x. The action fᵢ of one Xᵢ on numeral indices already dominates gᵢ for x≥n. Indeed it iterates the action of Aᵢ₋₁ exactly x times from x. All the maps and their iterates are increasing and expansive there.

## Make the units explicit

For positive j,k let r(j,k,s) be the number of copies of Xₖ returned by **one** Xⱼ acting on s copies of Xₖ. The first row is

    r(1,k,s) = s fₖ^s(n).

Here fₖ^s denotes iteration. Expand V(M) on the block B=Xₖ^s. The intermediate B M is a numeral. Applying it to B multiplies the count by its index.

For j>1 the answer is

    c = r(k,j−1,·) iterated s times from qⱼ₋₁
    r(j,k,s) = r(j−1,k,·) iterated c times from s.

Indeed Xⱼ B = (B Aⱼ₋₁) B. The first line counts copies of Xⱼ₋₁. The second counts copies of Xₖ. The two calls both **reduce the sum of the ranks by one**, even when the arguments exchange roles. Thus these are well-founded arithmetic equations. They prove by induction that every call strictly increases its last argument for all s≥1. In particular c≥s.

Now induct on j. For s≥n,

    r(j,k,s) ≥ gₖ₊ⱼ₋₁(s).

At j=1, s−1 expansive steps from n suffice to reach s, then apply one more. At higher j, the second line alone already pays for s steps at the preceding level. We may discard the entire first line except for c≥s.

Since qᵢ₊₁ is qᵢ calls of r(i,i+1,·) from 1, qᵢ≥n implies qᵢ₊₁≥g₂ᵢ(n). Start the last call at a count at least n. Thus on input n we have qₙ₋₁≥g₂ₙ₋₄(n). Applying that many copies to n preserves the bound. For every argument u≥n monotonicity gives the same bound g₂ₙ₋₄(n).

## The two neighbors

The next lower program gives Rₙ₊₁(n), below gₙ iterated n+4 times from n by the [window lemma](39-diagonals.md). Two gₙ₊₁ steps already beat this. The next higher program gives Lₚ(n), P=n^n, with the [reset](45-reset.md). It wins by the uniform polynomial-level upper bound in note 53. More explicitly, operations at a fixed sum of ranks take two successive loops over smaller sums. A loop at entry bound z whose body costs at most gᵣ on the running bound costs at most gᵣ₊₁(z). Two successive loops cost at most gᵣ₊₂. The numerical actions use at most two more levels per rank, by the same argument. Products and powers cost at most g₁. Thus even a linear number of levels suffices here. All inequalities transfer to records because the two neighbors increase and both candidate bounds tend to infinity.

[cert36.py](../cert36.py) recognizes the update with or without an initial constant binder and positive numeral application trees as clocks and consumers. The returned lower row at n is 2k−4 with the binder, 2k−2 without. This family theorem is eventual. The other constructors of note 51 need their own count equations. Run `python3 -m unittest test_final36` on goblin for syntax checks and the [ledger](../results/final36/resolutions.csv). The induction and comparison are mathematical proofs.
