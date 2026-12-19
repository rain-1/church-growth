# Why an odd list needs two steps

Two structural checkers settle 11 more programs at 39 bits and 16 at 40 bits. Each proof works for arbitrary iteration counts subject to the stated restrictions. We seek a full β-normal form Cₖ=λf x.fᵏ x, without η, for every input M=Cₙ. The rules below cover n≥2. The checker separately reduces inputs zero and one.

## The list that squares itself

Take K a b=a, D a=a a, and seed X₀ a numeral of index at least two or K M. Define

    Xᵢ₊₁ b = b Xᵢ Xᵢ … Xᵢ     (k operands).

For example, [case 263 at 39 bits](../results/39/round3.csv) is `000101010110000001011011011010000011010`. [lists44.py](../lists44.py) handles fixed even k≥2 and k given by a product of indices of application trees on M. Such trees are numerals of index at least two with the parity of n, since Cₐ Cᵦ = C_(bᵃ) for positive indices. The height may be any positive integer.

**Claim.** Xₕ Xₕ, Xₕ K N and Xₕ D N are numerical for any numeral N of index at least two, with odd indices required throughout when k is odd. After the first self-application any further self-applications stay numerical.

Write X^[p] for a positive composition power. Powers of a positive numeral Cₐ are numerals C_(aᵖ), and powers of K M equal K M.

**Even k.** Maintain two facts for X at the current level. Both X N and X (X^[p]) are numerical for every p≥1. They hold for either seed. In particular X^[p] X is numerical, since X X is numerical and further copies preserve this.

Appending X to a numeral gives a power of X. Appending X to such a power gives a numeral. The two forms alternate. With Y the next level, Y N is numerical after k operands. To compute Y (Y^[p]), start at X and append pk copies of X to compute Y^[p] X, then another k−1. The total is odd, so this also ends at a numeral. This closes the induction. Y K starts from X with k−2 operands remaining, and Y D starts from X X with k−1 remaining. Both end at powers of X, which become numerical on N.

**Odd k≥3.** Here the same one-step invariant can fail. Maintain instead

    X^[2] N is an odd numeral,
    X (X^[p]) is an odd numeral for every odd p≥1.

The seeds satisfy both. X^[p] X is an odd numeral for odd p by using X X first, then pairs of copies. Appending X now alternates between odd numerals and odd powers of X. Consequently Y N ends at an odd power of X, and Y applied to that power ends at an odd numeral. For Y (Y^[p]) the same pk+k−1 count is odd. This proves both properties. Y K and Y D already end at odd numerals before the final N. All numerical indices in these arguments stay at least two.

## Restarting with a new list length

[40-bit case 447](../results/40/round3.csv) is `0001011000010101100001110000110110101010`. Its changing length admits a simpler invariant. Define

    U x = x (λb.b x)
    A x = x U x x.

The program is M A M. For every numeral x of index a≥2, U x is the list L b=b x … x of length a. In turn U L=(λb.b L) x … x = x L x … x with a−1 trailing copies of x. The first of those trailing copies starts L^[a] on x. Applying L to **any** numeral of index at least two appends only numerals, so every intermediate result from there is numerical. Thus U² x is a numeral of index at least two. Iterate in pairs. A leftover list still gives a numeral on the final x. So A can be restarted any number of times, even though its next list length is the output of the preceding computation.

## Two related towers

In the left tower Y b=X (b X), start from any positive numeral, including one. Maintain that X N and X (X^[p]) are numerical for all positive numerals N and p≥1. Indeed Y N=X (X^[index(N)]), Y X=X (X X) and Y (Y^[p])=X (Y^[p] X). For the last equation, Y X is numerical and each new Y preserves numerals. Also Xᵢ Xⱼ is numerical for i>0 by induction on i+j. When j>0 expand to Xᵢ₋₁ (Xⱼ Xᵢ₋₁), and when j=0 use the numeral invariant directly. For h≥2, Xₕ K reduces to Xₕ₋₂ Xₕ₋₁. If h=2 this is a power acting on the final numeral. The checker uses h≥2 here.

In the trailing tower Y b=X b X with X₀=Cₕ, expand Xₕ K into X₀ K X₀ X₁ … Xₕ₋₁. This makes h constant wrappers around X₀ and removes h−1, leaving K X₀. A final operand returns X₀.

## The rightmost leaf remembers its rank

[rank44.py](../rank44.py) extends [the rank proof](51-depth.md) to whole application trees and three possible final tests. Allow I and numerals of index at least two at rank zero. At higher rank i allow positive powers of λb.E built from b, I and captured values of lower rank. E must end in b along the rightmost path. At every application forbid both children ending in b.

Application preserves the right operand's rank and, at rank zero, its kind I or numeral. With I or a numeral on the left this follows by identity or taking a positive power. For a constructor of rank i acting on rank j induct lexicographically on (maximum, sum) of i and j. At every internal call one operand ends in a captured value of rank below i, while the other ends in such a value or in b of rank j. The induction parameter falls. Thus every subtree has the rank of its rightmost leaf, and repeating a constructor preserves the conclusion.

The program can now build any application tree of these objects, including new constructors capturing the current state at each iteration. A K M seed is allowed when the first update has form x argument, which simply yields M. The final test on a numeral gives a numeral. A test on I underneath an unused abstraction gives λf.I=C₀.

For a final test on Z=C₀ require in addition that each constructor preserves Z. Check its body with b=Z, using B for a member of the ordinary rank class, including captured objects. The rules are Z applied to anything gives I, I is identity, B I=I, B Z=Z and B B stays in B. These are sound by the preceding argument and the extra condition on lower constructors. Positive powers preserve Z as well. This enforces the invariant throughout the iteration without bounding ranks.

Run `python3 -m unittest test_census44.Mathematics` to replay the [39-bit](../results/39/round4.csv) and [40-bit](../results/40/round4.csv) rank decisions and both list ledgers. The tests include rejected examples as controls. These are sufficient conditions for numericality. They give no general order comparison between the resulting functions.
