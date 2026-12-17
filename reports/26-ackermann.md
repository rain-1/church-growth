# Between Ackermann rows

The fastest **placed** program is the 28-bit `0001011000010110000110101010`. Its full β-normal form on Cₙ has 5 g₂(n)+6 unshared BLC bits at positive n. This note locates its score strictly between Ackermann rows 5 and 6 for all sufficiently large n. It also orders thirteen fast symbols used by the [atlas](24-strata.md). There are still 4,694 unplaced total programs. We have no global maximum theorem at 29 bits.

## Dictionary in increasing order

Let T₁(x)=x and Tₕ₊₁(x)=x^Tₕ(x). Put F(x)=x^x, R(x)=x^(x²), L(x)=x^(x^x) and H(x)=T indexed by x²+x−1 at base x. Write iter(f,k,x) for k applications of f to x. All indices below are positive for n ≥ 8. The table gives the value of the symbol before any outer score arithmetic.

| Symbol | Value | Example BLC |
|---|---|---|
| towerN | Tₙ(n) | 000101100001101100010 |
| prevG | iter(F,n−1,n) | 000101100001101000110 |
| towerNext | Tₙ₊₁(n) | 0001011000011011010 |
| g1 | iter(F,n,n) | 000101100001101010 |
| g1^n | g₁(n) raised to n | 0001100101100001101010 |
| right3 | iter(R,n,n) | 0001011000011001101010 |
| n^g1 | n raised to g₁(n) | 0001010110000110101010 |
| nextG | iter(F,n+1,n) | 0001011000011010011010 |
| left3 | iter(L,n,n) | 0001011000010110101010 |
| squareSteps | iter(F,n²,n) | 0001011001100001101010 |
| powerSteps | iter(F,n^n,n) | 0001010110100001101010 |
| listBits | output size from [note 6](06-families.md) | 0001011000011000011011010 |
| g2 | iter(g₁,n,n) | 0001011000010110000110101010 |

Except for listBits, each example returns the Church numeral for the given value and scores five times the value plus six. Adding unused outer lambdas around closed answers costs two bits per wrapper. These are fixed finite levels of primitive recursion. None of the formulas here needs variable recursion rank.

The translations follow from Cₐ Cᵦ =β C indexed by b^a. Appending Cₙ to a numeral iterates x ↦ n^x. Starting at I or K Cₙ spends the first step entering Cₙ. Self-application iterates F, with the same one-step delay at K Cₙ. The two associations x (x x) and (x x) x implement R and L. Composing n copies of the n-step iterator gives n² steps. Cₙ Cₙ as count gives n^n steps. See also [the diagonal hierarchy](02-growth.md).

## Separating the symbols

All comparisons below hold for sufficiently large n. In each adjacent pair the ratio grows faster than any fixed-height exponential expression in n. This stronger claim allows multiplication by ordinary monomials. To see it, fixed-depth sums and powers in the [size algebra](25-size-algebra.md) are bounded by some fixed-height tower of base n by structural induction. One can absorb products, sums and exponentiation by adding heights. The gaps below contain factors at least as large as a tower whose height tends to infinity.

1. For Xₖ = iter(F,k,n), we have Tₖ₊₁(n) ≤ Xₖ < sqrt(Tₖ₊₂(n)). The lower bound iterates x^x ≥ n^x. From k=2 the lower ratio is enormous since X₂ is T₃(n) raised to n. For the upper induction, if x < sqrt(t) then x log x < t log(n)/2 for t large, with ample slack. Use t=Tₖ₊₂(n) and start at n. This interleaves the first four symbols.
2. Raising g₁ to n increases it by an unbounded power. For Yₖ = iter(R,k,n), put x=Xₙ₋₁. Since Yₙ₋₁ ≥ x, Yₙ ≥ x^(x²), whereas g₁(n)^n = x^(nx). For the other side, Yₖ ≤ Xₖ₊₁^(1/4) by induction. Initially n ≤ (n^n)^(1/4). If y ≤ z^(1/4) then y² log y ≤ sqrt(z) log(z)/4. Thus log Yₙ ≤ sqrt(g₁) log(g₁)/4, much smaller than g₁ log n. This proves the two strict separations around right3.
3. Clearly n^g₁ is smaller than F(g₁). To compare left3, put u=L(n). Then F(F(n))=u^n and F applied once more gives u^(n u^n). But L(u)=u^(u^u). Thus two L steps already beat three F steps. Iterating L ≥ F preserves the separation. Also L(x)<F(F(x)), so n steps of L are bounded by 2n steps of F, leaving a growing gap to n² and then n^n steps.
4. Write m=iter(H,floor(n/2),n). The list score is 5m+6 or 4+m(5m+8) by parity. Two H steps suffice to exceed powerSteps with ample slack. H(n) exceeds n^n+2, so the height of the second tower exceeds the upper bound T indexed by n^n+2 for powerSteps. Conversely g₁(g₁(x)) ≥ T indexed by g₁(x)+1 at base g₁(x). This exceeds H(x)^4 for large x because g₁(x) exceeds x² by far. Pair the n applications of g₁ and use monotonicity. Even after the quadratic cost of the list, g₂ wins.

## External reference levels

Use the [Ackermann recurrence given by MathWorld](https://mathworld.wolfram.com/AckermannFunction.html). Write A₀(x)=x+1 and Aₖ₊₁(x)=iter(Aₖ,x+1,1). These conventions matter for exact comparisons. Elementary induction gives A₃(x)=2^(x+3)−3 and A₄(x)=T indexed by x+3 at base 2, minus three.

**A₄ lies above each fixed-height formula and below towerN.** For large x, Tₕ(x)² < T indexed by h+x at base 2. The base case is immediate and the induction uses 2u log₂ x < u² for u ≥ x large. Thus A₄ eventually exceeds a tower of any fixed height at base n, by starting the binary comparison at a height below n, for instance floor(n/2) instead of n. In the other direction Tₙ(n) beats the binary tower of height n+3 as soon as n exceeds the binary tower of height four.

**A₅ lies strictly between listBits and g₂.** Since g₁ eventually beats A₄, starting at n above A₄(1) and the comparison threshold makes n steps of g₁ exceed n+1 steps of A₄ from 1. For the other direction the binary comparison above yields A₄(y) > H(x)^4 for large x and y ≥ x³. Start with floor(n/2) or more A₄ steps from 1, enough to exceed n³ by the explicit formula. Pair each remaining H step with one A₄ step. The fourth power absorbs the list size.

**A₆ eventually beats 5g₂+6.** The same binary bound gives g₁(x) < A₄(3x) < A₄(A₄(x)) for large x. Consequently g₂(n) is bounded by 2n applications of A₄ starting at n, hence by 3n applications starting at 1. This is below A₅(3n). Finally A₆(n)=A₅(A₆(n−1)) and A₆(n−1)>3n+1 eventually. One extra A₅ input step more than absorbs the linear score conversion.

The diagonal Aₙ(n) eventually exceeds these levels. We have located individual laws relative to named benchmarks. Finite comparisons with the diagonal cannot identify its presence among the unresolved programs.

## Replay

The [laws CSV](../results/growth/laws.csv) ends with the iterated examples. Run `python3 strata.py` and `python3 -m unittest test_strata` on goblin. The Python order uses the proved dictionary as a table of inequalities. It does not numerically evaluate these huge functions or mechanically derive the inequalities.
