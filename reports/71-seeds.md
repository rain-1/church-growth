# Four more programs beat the old champion

For full β-normal forms without η on Church inputs take the running maximum of unshared output size. All the programs here are strictly numerical by [the census](65-census37.md). We compare their indices on increasing tails, which gives the same ordering since the score for k is 5k+6. Here is an increasing chain. The first entry was the highest through 36 bits. The last three leaders still have their [separate proof](66-feedback.md).

| Program | Bits | Index |
|---|---|---|
| Old winner | 010001101000000101010110101101010 | Bₚ(n) |
| G662 | 0100011010000001010101011010110101010 | n^Dₚ(n) |
| G656 | 0100011010000001010101101011001101010 | Qₚ(n) |
| G652 | 0100011010000001011001010110101101010 | Hₚ iterated n times from n |
| G595 | 0001010101100110100000010110110101010 | g at level n^(n²) on n |
| G660 | 0100011010000001010101100110101101010 | tree clock of [note 42](42-tree-clocks.md) |

The subscript ₚ denotes **P=n^n** here. Put F(x)=x^x. Write f^[k] for k-fold composition. The first four equations come from [the self-application compiler](../diagonals.py), checked again by [cert37](../cert37.py). Use x≥n and n sufficiently large.

    B₀(x) = D₀(x) = H₀(x) = g₀(x) = x^n
    Q₀(x) = x^P
    gᵢ₊₁(x) = gᵢ^[x](x)

    Bᵢ₊₁(x) = x^u        where u = Bᵢ^[F(x)](x)
    Dᵢ₊₁(x) = x^(x^u)    where u = Dᵢ^[F(x)](x)
    Qᵢ₊₁(x) = x^u        where u = Qᵢ^[F(x)](F(x))
    Hᵢ₊₁(x) = x^(u^x)    where u = Hᵢ^[F(x)](x)

All maps are increasing and expansive. D dominates B immediately. The subtlety is the comparison with Q. D has an extra exponential on **every** update. The advantage of Q is at the opposite end of the loop.

## Paying for an exponential with a seed

First Q₁^[2](x)>D₁(x). Indeed Q₁(x) exceeds d=g₀^[F(x)](x), and Q₁(w)≥w^(w^w) for w≥n, so applying it at w>d suffices. Now

    Q₂(F(x)) > F^[2](D₂(x)).

In the Q₂ calculation we have F(F(x)) steps of Q₁. Spend 2F(x) of them to exceed D₁^[F(x)](x). Even five spare Q₁ steps cover both final powers in D₂ and two extra F calls, since Q₁≥F.

This shifted inequality propagates by induction. Compare Qᵢ₊₁(F(x)) against Dᵢ₊₁(x). The inner starts are F(F(x)) against x. Match F(x) calls one for one. By the induction hypothesis the larger state still exceeds F applied twice to the smaller. The spare F(F(x))−F(x) calls again cover the final powers and two F calls.

Now remove the shift at the **last** level. Start Q's inner run at F(x) against x. After each of the common F(x) steps we have v≥F^[2](u) on the two inner answers. Thus Qᵢ₊₁(x)=x^v beats x^Dᵢ₊₁(x), since v≥u^(u·u^u)>x^(x^u) for u>x. This pays for the outer n power of G662. The proof avoids assuming that Q wins the first level.

## Repeating the whole hierarchy

For all i we have Qᵢ(x)≤Hᵢ^[n](x). This is equality at zero since (x^n) iterated n times as a map gives x^P. For the induction, one Hᵢ₊₁ step gives y≥F(x). The following step contains F(y)>n F(x) applications of Hᵢ, from at least F(x). Group these in n's. That pays for every call in Qᵢ₊₁, and the final power dominates. Thus **two** steps suffice from level one on. At P the remaining n−2 steps give strict dominance. The argument works for any final repetition count at least three.

For G595 the term iterates the constructor t ↦ λa.a t a with clock Cₙ (Cₙ Cₙ), giving exactly the g rows shown above. Every Q, D, B or H row at depth i fits below g at level 4i+6. To see this, g₁(x)=x^(n^x) dominates F. With a bound gᵣ, r≥2, reach F(x) in one step, execute at most F(x) calls from there using one gᵣ₊₁ step, then pay at most three more gᵣ₊₁ steps for the powers, with all arguments bounded by the running maximum. These few steps fit in gᵣ₊₂(x) for large n. The initial bound covers Q₀ as well. The n-fold final repetition costs one more level, far short of n^(n²). The tree clock uses that same depth with x^(x²) calls and an additional final power at every successor, so it beats G595.

## Limits and check

The other bounded-depth proofs of [note 66](66-feedback.md) give a polynomial in P level bound for the remaining programs apart from the three leaders. In the limited carrier argument, fixed derivations add costs and each nested changing-map iteration multiplies by at most P¹², with fixed nesting depth. Fixed numerical loop nests have constant level cost. The depth inductions have polynomially many stages. G596, despite the same large clock, uses the first-order recurrence hᵢ₊₁(x)=x^hᵢ(x), already placed by the numerical extractor. These bounds can use g directly since it starts above squaring. Hence G660 and G595 are fourth and fifth. We make no exact global rank claim here for the three programs between G595 and the old champion.

Run `python3 records37.py` and `python3 -m unittest test_records37` on goblin. The arithmetic extraction and record joins are executable. The uniform inequalities are mathematical proofs.
