# Following an argument through a changing function

Take full β-normal forms without η on M=Cₙ. An answer Cₓ costs 5x+6 unshared bits. We study the largest such score on inputs 0 through n. Strict numericality including zero is separate, by [note 65](65-census37.md). Here n is sufficiently large. Names refer to [the 37-bit reducts](../results/37/bounds.csv). Index expressions are increasing on the indicated tail, so eventually the answer is itself the record.

## A test for two independent iterations

G314 has the update h ↦ (x ↦ h(x^x)). Observing h only at n loses the argument at the very first step. Instead apply the constructor to a fresh function symbol h and a fresh numerical index x. Intercept calls to h, saving their arguments. Return the **same** fresh numerical variable y for every such call. Accept only if

* all calls have the same argument v(x), independent of y,
* the output is u(y), independent of x,
* neither has an escaped local variable, for example the current value in an inner loop.

Both expressions may mention the fixed parameter n. The [interpreter](../lift36.py) uses its existing positive-index algebra, with the same lower bound of eight, to prove that each output is again an admissible input. In particular, a symbolic application of h inside an iteration with a changing argument cannot be justified by seeing just one call in the syntax. The bound-variable check matters.

We have proved a function identity on the whole numerical carrier. Applying it k times gives

    hₖ(x) = u^[k](h₀(v^[k](x))).

Induct on k, substituting v(x) for x in the previous identity. The base map need only be meaningful at the resulting inputs. The right side is ordinary iteration and can be sent back to the previous arithmetic prover. This test recovered 24 formulas at this stage. Eighteen matched existing keys. See the last column of [the generated table](../results/records37/maps.csv). Blank means that this extraction failed.

## Why the position of a single power matters

Use F(x)=x^x, E(x)=n^x, T(i)=E^\[i](n), s=n² and P=n^n. The six new expressions repeat a block from n. The block applies the indicated map k times and raises the answer to b. Row numbers below are in [the starting frontier](../results/37/frontier.csv). Reference keys are the [36-bit branch keys](../results/final36/branches.csv) divided by a million.

| Case | Map | k | b | Blocks |
|---|---|---|---|---|
| G326 | F | n | P | n |
| G347 | x ↦ x^(x²) | n | n | n |
| G348 | x ↦ x^F(x) | n | n | n |
| G365 | F | s | n | n |
| G314 | F | n | n | s |
| G374 | F | P | n | n |

G365 and G314 each pay for n³ self-powers. Group the latter blocks by n's. Both sides take the final nth power of each group. G314 takes n−1 extra ones earlier. Thus it wins by monotonicity. It loses to row 1877 which uses the block start as the exponent. The same comparison against rows 758 and 759 works for G347 and G348. G326 beats the s exponent and loses to row 974 with F of the block start. In the first block F(n)=P, then the inequality is strict.

For the lower cuts at 1380,1472,1562,1804, a first internal nth power beats a final Pth power. Indeed for z≥P, F(z^n)>F(z)^P, and each of the other two maps satisfies the same inequality. A lead by a Pth power persists thereafter. This also pays for a last step E(z^n) in place of F(z), or the corresponding last change for x^(x²), as in 2166–2168. For the upper neighbors that improve the first step itself, apply the same estimate in reverse. The gap after the first few steps already covers every later fixed nth power. The aligned comparison with a moving exponent uses [the restart estimates](48-restarts.md).

## When the output still depends on x

A second compiler in [transport37.py](../transport37.py) interprets a constructor body with free numerical argument x and old map h, then interprets its consumer with the constructor as a symbol. It uses Cᵤ Cₓ indexed by x^u, a numeral acting on a map as composition, and I as the identity map. This produces the update and output columns even for nonseparable functions. These are the mathematical reductions used for the first-order cases.

* For h₀(x)=x^u and hᵢ₊₁(x)=hᵢ(v(x))^x the answer is v^\[k](x) raised to u times the product of v^\[j](x) for 0≤j<k. Expand once to prove the induction. For v=F the product is L=logₓ F^\[k](x). At x=n,k=n write z=F^\[n−1](n), so L=z logₙ z. G429 has logarithm P L², between L² and z^n. G612 takes E of the answer with u=n, between 621 and row 2210 since n^P≪nL and nL²≪nz^n. G344 repeats this latter inner map n times. Already nL>P in the first block. It loses to 1381 which increases the second self-power from P^P to P^(nP). The next self-power amplifies that lead beyond the terminal product, whose effect is only to square the logarithm and multiply by n. For v=E, G510 has logarithm T(n−1) times the product of T(0) through T(n−1), between 479.0002 and 480. With v(x)=x^n, G511 has logarithm n raised to n+(P−1)/(n−1), just above row 2573 and below 139.
* For hᵢ₊₁(x)=x^hᵢ(v(x)), first compute v^\[k](x)^u, then use successive bases v^\[k−1](x) down to x. This follows by substitution, with no commutation of powers. G549 uses E and u=1. The first return base T(n−1) beats the late nth power in 853, and the second loses to keeping every base at T(n) as in row 128. G551 uses v(x)=x^n. With Q=n^P its first return gives E(Q P/n), above the fixed polynomial factors after 702. The next loses to the second step of 703, which uses an inner Pth power.
* G357,442,590,625 use F in the preceding fold. G442 starts the return at F^\[n](n)^P. Even the first decreasing base beats row 217 using exponent F^\[n](n)^n. Row 2569 improves the earlier outward part at its first aligned pair of steps. G625 takes E after the fold with u=n. The early nth power beats 1054 with its late power. Row 1229 gives exactly F^\[3](n) first, then exceeds two F steps at that argument since n x^n>x. G357 repeats the fold n times, beating 1481 by the midpoint nth power and losing to 1890 by its early factor s. G590 uses P steps on each side, between 1736 and row 2247. In each midpoint comparison the return with base at least n preserves a square lead over F, since y²>2y logₙ y. The first midpoint nth power gives this margin even against F. For the upper cuts compare against F on both legs, spending the earlier lead at the midpoint.
* G516,561,539 start at identity and respectively take h^\[n](x)^x, x^h^\[n](x), h^\[n](F(x)). All first maps are F. Subsequently the middle one beats the first by x^y>y^x for y>x≥3. It loses to the last because F(y)>x^y and the extra F commutes with the other F steps there. The first contains n^(n−1) full powers, the last exactly (P−1)/(n−1). These lie above the exponential word lengths of 1607.000015 and below floor(P/2), including the fixed tower overhead by [note 62](62-complete36.md).
* G237–239 take **2n** steps from M. Pair the steps by [notes 61](61-list-clocks.md) and [72](72-wrappers.md). The indices are T^\[n](n), F^\[n](n), n^P respectively. In G328,414,461,609 the seed is zero and Xᵢ₊₁ b=Xᵢ b b. X₁ is identity, then on index y each further stage takes a power of base y. Thus G328 repeats the n−1 powers n times with a fresh base per block. G414 and G461 give T(n−1) and T(P−1). G609 adds one E to G414.

The recurrence extraction is automatic. The comparison arguments for the additional cuts are hand proofs and assume the indicated clocks and seeds. On goblin run `python3 records37.py` and `python3 -m unittest test_transport37`.
