# Four steps back to a numeral

C11 and C40 have the same index. On Church input M=Cₙ they form X₀=M, Xᵢ₊₁ b=b Xᵢ and supply Xₙ with n copies of M. See [the terms and reduction](51-depth.md). Use full β-normalization without η. For all sufficiently large n their index is strictly between

    n^dₙ₋₁   and   n^Sₙ(n),

using the self-pairs d and maps S of [note 39](39-diagonals.md). Hence their record is also strictly between those records. The lower neighbor is C60. We will not need the exact period of record breaking. The bit score is 5 times the index plus 6.

## What survives a depth change

Represent a numeral by depth zero and its index, and a composition power of Xⱼ by depth j and its count. Work with n large. All counts reached from powers of n are powers of n, including 1. An application by a numeral raises a numerical index to a power or multiplies a positive-depth count. An application by one Xᵢ sends a block B to B Xᵢ₋₁. Positive left depth lowers the maximum depth strictly by note 51.

Two bare objects Xⱼ Xₖ cancel a reversal on each side while both indices are positive. They end at M Xᵣ or Xᵣ M, giving count n or P=n^n. In particular Xⱼ Xⱼ=P in index notation. One Xᵢ on a numerical y≥n gives count y when i>1 and n^y when i=1. On positive depth j with count l≥n it gives count at least

    n · 2^floor((l−1)/2).

Indeed after the bare pair there are l−1 calls of Xⱼ. Each call preserves or increases count and every two at least double it, since a call on a positive depth at least doubles, and a call from zero either grows by exponentiation or leaves positive depth. This simultaneous induction uses the ordered pair (maximum depth, sum of depths) as in note 51. After the bare pair, subsequent arguments have depth below max(i,j), and if j is maximal their depth is below j and, when needed, the original sum comparison can be avoided as follows. First prove the estimate for i maximal and j strictly smaller using lower maxima. Then for j maximal the remaining calls have left depth j and strictly smaller right depth, just covered.

For j<i≤n, a call on positive depth j with l≥n returns depth **below j**. During the l copies of Xⱼ from Xᵢ₋₁ the depth drops until below j and stays there. This gives an elementary upper bound on return time. The remarkable part is the much smaller typical bound.

## A short excursion

Start at a numeral y=n^k with k≥2. Repeatedly apply a fixed Xᵢ, 2≤i≤n. For odd n the return time to a numeral is two by note 51. For even n the first depth is i−1. Here is the rest of the cycle, ending at the first zero.

| Condition | Depths after the first |
|---|---|
| i=2 | 0 |
| 3 divides n and i≥3 | 1, 0 |
| 3 does not divide n, i=0 mod 3 | 1, 0 |
| 3 does not divide n, i=1 mod 3 | 0 |
| 3 does not divide n, i=2 mod 3 and i≥5 | i−2, 1, 0 |

The second state is obtained by y−1 calls of Xᵢ₋₁ from P. Induct on i, with i=2 immediate and i=3 leaving depth one by odd parity of y−1. All further starting counts are powers of n at least n². When 3 divides n, y−1 is 2 modulo 3. Otherwise y is 1 modulo 3 and 0 modulo 4. Thus for preceding periods 4, 3, 2 the remainders are 3, 0, 1 respectively. Depth one always returns to zero in one further call, since it supplies at least n operands M to Xᵢ₋₁.

For the exceptional depth i−2 with count l, apply Xᵢ. The first two of the l calls of Xᵢ₋₂ from Xᵢ₋₁ give M X₁ and then a numeral, by the depth-one rule. The remaining l−2 calls have period three here **when i−2 is 0 modulo 3**. Their remainder is two. This proves the fourth step.

The first excursion for i=n−1 starts at n itself. For odd n it takes two calls. For even n divisible by three the same three-call proof works. For n=4 modulo 6, i=0 modulo 3, the second depth is 1 or i−2 according as n−1 is 3 or 1 modulo 4. In the second case the l−2 calls just described have period two and return to zero. For n=2 modulo 6, i=1 modulo 3, the second depth is i−2, and the l−2 calls now have period four with remainder two. The third depth is i−4. Strict descent on positive depths therefore gives a return by call i−1. In every case **at least two of n calls remain**.

## The lower bound

Write g for the hierarchy of note 39. From any numerical y=n^k≥n, the first two calls of Xᵢ yield count at least

    gᵢ₋₁ iterated floor(y/8) times from n.

At i=2 the answer is y base-n powers from n, while one g₁ costs at most three. For i≥3 the y−1 calls from P contain at least floor((y−1)/4) complete excursions. Start with count z=P above w² for w=n. Each complete excursion at i−1 costs at least floor(z/8) steps of gᵢ₋₂ from n by induction. This beats gᵢ₋₁(w) squared, since w steps reach w, another w steps implement gᵢ₋₁(w), and one more suffices for squaring. This proves the bound including incomplete returns, as counts never decrease.

Now Xₙ M gives n copies of Xₙ₋₁. The next M starts the n calls just studied. Put i=n−1. At first return we have y≥gᵢ₋₁^floor(n/8)(n). By note 39, dᵢ₋₁<gᵢ₋₁^8(n), so floor(y/8)>2dᵢ₋₁+10. The next two calls beat n raised to dᵢ=Tᵢ(dᵢ₋₁), by the upper window for Tᵢ. Later applications to M also preserve count. At positive depth j and count l they make l calls from M, which need a separate check when j>1. The first two give at least n and every further pair at least doubles the count, more than enough for l≥n.

## The upper bound

A single Xᵢ on a smaller depth with count at most x, x≥n, costs at most gᵢ(x) in count. Induct on i. For numerical input use the explicit rule. On positive depth j<i, make the bare pair first, costing at most gᵢ₋₁(x). The remaining at most x−1 calls of Xⱼ see depth t≤i−2. For t<j use induction. For t≥j they apply at most the current bound w copies of Xₜ to Xⱼ₋₁, costing at most gₜ₊₁(w)≤gᵢ₋₁(w). This proves the estimate.

For i large, x≥n² and j≤i−3 the cost is at most **gᵢ₋₁(x)**. The bare pair has depth i−1−j. Only j=1 can leave depth i−2, in which case its count is n. Spend at most n applications of gᵢ₋₂ for that call. Thereafter all calls cost at most gᵢ₋₂ each. To see the saving in the count, while t≥j the depth drops, and each such call with t≤i−3 costs gₜ₊₁. At most n calls precede t<j. All the remaining at most x calls then fit in one gᵢ₋₂ since j≤i−3. Including the bare pair uses at most 2n+2 such steps. Numerical input is immediate.

For i=n−1 there cannot be three consecutive expensive calls. At depths i−1 and i−2 each call strictly decreases depth. Allow a starting bound n² and charge the n calls at most ceil(2n/3) steps of gᵢ and n steps of gᵢ₋₁. The cheap steps in each gap fit in one gᵢ, but charging one per gap would lose the saving. Instead carry a **square lead** on the upper side. From z≥w² a single gᵢ(z) exceeds gᵢ₋₁^n(gᵢ(w)) squared since gᵢ₋₁^w(z)≥gᵢ(w) and z−w>n+1. One initial gᵢ(n) covers n cheap steps from n and supplies a square lead if one allows one further gᵢ. Each remaining M applied to depth j costs at most gⱼ₊₁ and drops depth until zero. Only the first can cost gᵢ. All later ones fit together in one gᵢ, including numerical exponentiations. Thus the total fits in ceil(2n/3)+O(1) calls of gₙ₋₁ from n. The lower window for Sₙ has n−4 calls. This proves the upper cut.

These are mathematical bounds. The [replay](../final36.py) uses one common record symbol for the two syntaxes. The residue argument uses the common seed n and depth at most n. It does not classify arbitrary lists of reversals. Run `python3 -m unittest test_final36 test_tier36` on goblin for finite checks.
