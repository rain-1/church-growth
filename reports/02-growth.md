# Two programs tie, then separate forever

Let M_b(n) be the maximum unshared BLC bit length of the full beta-normal form of F Cₙ over closed total programs F of at most b bits. Cₙ = λf x.fⁿ x costs 5n+6 bits. All programs at b = 12 are total.

    M₁₂(n) = 5n+12              for n = 0,1
             5 n^(n^n) + 6      for n ≥ 2

At zero and one the winner is λn.λx.x n. At two the two programs below tie with 86 bits. For every n ≥ 3 the left-associated program wins uniquely.

    000101101010    λn.(n n) n     gives C_(n^(n^n))
    000110011010    λn.n (n n)     gives C_(n^(n²))

For positive a,b, Cₐ Cᵦ iterates the operation of taking the b-th composition power a times. Thus the resulting numeral is b^a. This proves both formulas for positive inputs. The exponents n^n and n² agree at two and are strictly ordered thereafter.

## Exhaustion of the alternatives

The [first 30 rows](../results/atlas.csv) are precisely the terms through 12 bits by the grammar of [note 1](01-totality.md). For n positive their full sizes group as below. The final two terms in the display above are omitted.

| Bits of output | Programs in BLC |
|---|---|
| 5n+6 | 0010, 0001001010, 0100100010, 00000111010, 00010011010, 010000100010 |
| 5n+8 | 0000110, 00011000110 |
| 5n+10 | 0000001110 |
| 5n+12 | 00000110110 |
| 5 n^n + 6 | 00011010 |
| 5 n^n + 8 | 000001110110 |
| 4 | 000010, 0001100010, 000001001010, 000100100010, 000100001010, 010010000010 |
| 6 | 00000010, 000110000010 |
| 7 | 000000110 |
| 8 | 0000000010, 0000011010 |
| 9 | 00000000110 |
| 10 | 000000001110, 000000000010, 000000011010, 000001100010 |

These follow by substitution. Identity applications disappear, unused outer lambdas add two bits around closed results, and a positive power of a constant function or identity equals the same function. In particular Cₙ (λx.Cₙ) gives λx.Cₙ. The only other nonlinear numerical operation in the table is Cₙ Cₙ. At zero use direct evaluation since C₀ C₀ is identity. Two different evaluators check every size at n = 0,1,2 in test_sizes. Comparing the rows proves the claim.

## Ten more bits buy another diagonal

Define G₀ = λx.x x and Gᵢ₊₁ = λn.n Gᵢ n. Each step adds ten BLC bits, comprising two occurrences of index zero, two applications and one binder. More explicitly the added cost is 4 + 4 + 2.

For n positive define g₀(n) = n^n. Obtain gᵢ₊₁(n) by starting at n and applying gᵢ exactly n times. Induction on i and the iteration count gives Gᵢ Cₙ convertible to C_(gᵢ(n)). At zero G₀ gives identity and every higher level gives C₀. This proves totality at every level. For n ≥ 2 each function strictly increases its argument, so each new level beats its predecessor at every such input.

The 18-bit G₁ sends 2 through 4 to 256. Its output costs 1,286 bits. On 3 the numerical trajectory is 3, 27, 27^27, (27^27)^(27^27). Already the 28-bit G₂ at 2 asks for g₁(256). For a fixed level this construction gives a lower bound on the envelope at its program size. It makes no optimality claim beyond 12 bits.

Run python3 study.py and python3 -m unittest test_atlas.Tests.test_sizes test_atlas.Tests.test_hierarchy on goblin. The [sample leaders](../results/observed.csv) have no general optimality guarantee.
