# Yesterday's tower against today's

The [record atlas](54-records.md) compares the maximum size of a full β-normal form on Church inputs 0 through n, without η. Work with the index before applying the increasing score 5x+6. All rank numbers here refer to [individual branches through 35 bits](../results/order35/branches.csv). In particular, branch numbers differ from both the old law IDs and the record IDs.

The challenge is that b(n−1) can be smaller than a(n) even though b(n)>a(n) by an enormous margin. We prove the required shifted comparisons below. They apply eventually. No uniform starting budget of eight is claimed for the comparisons.

## A finite comparison procedure

The old formulas are periodic choices from a finite set of branches. Each chosen branch is eventually nondecreasing on its residue, and each nonconstant branch tends to infinity. This uses the actual formulas, not just their order. The finite powers have increasing bases and exponents on the tail. The ordinary iterators have nondecreasing seeds, increasing updates in the state and nondecreasing parameters and clocks. Subtractions in the clocks are fixed offsets. Increasing a count is safe here because the trajectories grow from the seed, including updates starting from 1 or 2. For reset loops the next block is increasing in its starting state, and already its first block increases the initial seed. The list heights and their starting values increase. The product and fold of [note 49](49-complete35.md) append positive factors or an extra innermost power. For the map hierarchies use induction in the recurrences of [notes 39](39-diagonals.md) and [45](45-reset.md), whose maps and stored seeds increase with input and level on the indicated domains.

For an unbounded law of period d it therefore suffices to inspect the last d inputs. Each residue supplies its latest value, and any exceptional initial value is eventually exceeded. For constant tails see [the prefix check](54-records.md). In the ledger each d divides six. The only periods above two use the ordinary branches 1, 9, 38 and 68. The reduction is exact and would work for other finite periods with appropriate shifted comparisons.

Let m=n−1. Insert a delayed expression into a gap of the current branch order. Within a gap compare identical delays by the original order at that input, or identical branches by recency. The table lists **all** delayed expressions that survive as records. Each number in the right column is the rank immediately below the delayed value, with the next ordinary rank above it.

| Branch evaluated earlier | Rank below at n |
|---|---:|
| 9 at n−1 or n−2 | 8 |
| 38 at n−1 or n−2 | 37 |
| 52 at m | 51 |
| 68 at n−1 or n−2 | 65 |
| 102 at m | 99 |
| 137 at m | 136 |
| 138 at m | 136 for even n, 137 for odd n |
| 143 at m | 138 |
| 219 at m | 218 |
| 220 at m | 219 |
| 491 at m | 453 |
| 2055 at m | 2045 |

[records.py](../records.py) scans backward within a period, keeping only new candidate ranks and comparing by these cuts. For 19 pairs of branches the entire sequence already increases by the proofs below, so the current value suffices. The resulting six comparisons per pair give the [winner masks](../results/records/incomparable.csv).

## Finite powers

Write P=n^n, p=⌊n/2⌋, r=⌊P/2⌋. In every delayed expression all parameters use the earlier input. The first three cuts follow from

    constant < n−2 < n
    n 2^n < (n−2)^(n−2) < n^n
    n^(2n+1) < m^(m²) < n^(n²).

For fixed j=1 or 2, (n−j)^(n−j) is asymptotic to P divided by (e n)^j. It dominates n^(p+2) but is o(P/log n). Taking logs places delayed 68 between n raised to n^(p+2) and 2^P. The same argument places 102 between n raised to 3^(n²) and 2 raised to n^(n²), since m^(m²) exceeds 3^(n²) and is smaller than n^(n²) by more than any fixed polynomial.

For 137 and 138 compare the innermost powers m raised to ⌊m/2⌋ or ⌊m/2⌋+1 with n 2^n and n^p. Both exceed n 2^n by an unbounded factor. For even n the larger one is m^p, whose ratio to n^p tends to exp(−1/2). For odd n the larger is m^(p+1), between n^p and n^(p+1). The fixed factor gaps persist through the two outer exponentiations because log m / log n tends to one. The old occurrence of 137 is needed only at even budgets. Delayed 143 beats 138 by m^m ≫ n^(p+1), but m^(m^m) is far below 2^P by taking logarithms, giving the upper cut at 139.

Branch 219 adds a further exponentiation to 137, and 218 uses 2^n in place of n^p. Delayed 220 uses m raised to ⌊m^m/2⌋ inside two outer m-powers. This inner quantity dominates n raised to n^p, but is o(n^P / log n). Taking logarithms through the next power gives the required upper comparison against 221, n raised to 2 raised to n^P.

## The one-step loss of self-application

Write Tₙ(k) for k base-n exponentiations from n, and F(x)=x^x. The previous value of branch 491 is F iterated n−1 times from m. It lies strictly between Tₙ(n−2) and Tₙ(n−1), branches 453 and 454.

For the lower bound, F(m)>n buys a whole step. For the upper bound compare **two** steps first,

    F²(m) = m raised to m^n
    Tₙ(2) = n raised to n^n.

The ratio of their logarithms tends to 1/e. Thus Tₙ(2) exceeds F²(m) squared. A square lead z>y² persists since z log n>2y log y for large y. Propagate through n−3 further steps. This is why the previous self-power record drops below a plain tower at the current input. It creates the 37 crossings of record #500.

## Alternating formulas that never need a delay

The relevant rising pairs are listed in `INCREASING`. Moving to the larger branch with a larger input is automatic. Here are the reverse moves.

For current even n the old half-count is p−1. Pairs 441/443 and 442/445 increase because the extra final exponentiation on the odd side merely catches up in height, using a smaller base. Likewise 449/450 and 450/451 increase. For clarity the last comparison is

    F^(p+1)(m) < n raised to F^(p+1)(n).

For current odd n the old count is p. In 444/443 the old exponent Tₘ(p)^m is below Tₙ(p). In 447/446 the old exponent F^p(m)^m is below F^p(n). For both claims the m-fold power margin holds from step two, since n^n / m^m is asymptotic to en, and it propagates under either update. In 491/460 the counts coincide at n−1 with a larger current seed. In 1609/1610 the new r exceeds the old r by more than one. The same large clock difference settles 2192/2194 and 2193/2195, since the last U(x,x,n) fits inside H(x) for x large.

## The list families and the final crossing

Use Eₙ(x)=Tₙ(x), H(x)=U(x,x²+x−2,x). As in [note 41](41-finish.md#two-sorts-of-lists), let eᵢ, vᵢ be i steps of Eₙ and H from n, and bᵢ, wᵢ the same from P. Primes mean **all** parameters at m. Every shift to check in this group occurs at even n, so the old count is p−1.

Here is the height estimate used throughout. If n≤x, a power tower of base x from x of height k updates fits below Tₙ(x+k+1). Indeed Tₙ(x) already exceeds x². A lead z>y² for y≥x persists from z to n^z against y to x^y since z log n>2y log x. Starting at m instead of n only reduces the smaller tower's cost. In the other direction Tₘ(k+1) beats Tₙ(k) for large n by a square lead at the first step and the same argument. Thus an extra polynomial factor in height absorbs base changes and fixed final decorations.

For i≥1 the larger-input sequence beats the corresponding primed sequence by a fourth power for H from either seed. At the first step this follows from the gap in H heights and the larger base. The same holds for Eₙ versus Eₘ from n or P. For E from n the first step of the sequence already has heights n and m. For later steps propagate by the height estimate. Also v′ᵢ>eᵢ⁴ since m²+m−2 is much greater than n, then propagate. These inequalities are uniform in i for sufficiently large n.

* In 2041/2050 the old b′ₚ₋₁ loses to n raised to bₚ₋₁. In 2042/2043 the old m raised to e′ₚ₋₁ loses to eₚ. In 2044/2054 and 2045/2053 even the old heights m e′ₚ₋₁ and e′ₚ₋₁+1 are below eₚ₋₁, hence the old answers lose to eₚ.
* In 2046/2047 the old m raised to v′ₚ₋₁ loses to U(vₚ₋₁,vₚ₋₁,n). In 2048/2057 and 2049/2056 the old lists use base h=v′ₚ₋₁ with heights mh or h and at most one decoration. They fit below H(h), hence below vₚ. The same argument with b and w gives 2051/2058 and 2052/2059.
* For branch 2055 the old answer is m raised to U(h,h−1,h). Since h>eₚ₋₁⁴ this beats n raised to n raised to eₚ, branch 2045. Since u=vₚ₋₁>h⁴ it loses to U(u,u,n), branch 2046. That is precisely the slot occupied by the remembered odd spike on even budgets.

The inequalities above decide the shifted comparisons for this finite census. New periods or new branches between a cut's neighbors require further comparisons. In particular the sorting convention in [note 54](54-records.md) is separate from these assertions about actual winners. Replay with `python3 records.py` and `python3 -m unittest test_records` on goblin.
