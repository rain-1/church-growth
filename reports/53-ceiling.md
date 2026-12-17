# A constant map and a tower that beats primitive recursion

The unique eventual winner through 36 bits is still the [33-bit program](39-diagonals.md)

    010001101000000101010110101101010
    (λx.x x) (λt a.a a t a a).

This concerns closed programs whose full β-normal form on every Church input is a Church numeral, without η. An index k costs 5k+6 bits, so strict eventual comparison of sizes reduces to comparison of indices. We can decide the maximum before finishing the order below it.

## A false alarm at level n^n

G267, `000101010110100000010110110100011010`, spends exactly as many levels as the champion. Write M=Cₙ, n≥2, P=n^n. It builds P levels of V(a) b=b a b from K M and supplies M. If a acts numerically as h, V(a) has action

    x ↦ h iterated x times from x.

From the constant function h(x)=n this gives n immediately and forever. [maps36.py](../maps36.py) recognizes this fixed point. With the same update and a different seed, [third place through 35](45-reset.md) dominates every primitive recursive function.

## A constructor that chooses its own multiplicity

C47, `000101011000011000010110110100011010`, starts at K M too. It performs n updates a ↦ a (V(a)), then supplies M. Its first step gives M. Why does putting the old map on the left make such a difference?

The [right-rank proof](51-depth.md) gives more than the rank. When the argument has positive rank, application returns a positive composition power of its outer constructor, **with the same captured objects**. Repeat the induction there, attaching the constructor and captured objects to the rank. Numeral application multiplies a count. The final leaf of a body is the argument, so the tag survives every induction step.

Thus at every remaining step we obtain a positive power of V(a). The first such power has multiplicity n. If g₀(x)=x^n and gᵢ₊₁(x)=gᵢ iterated x times from x, the resulting map after i such updates is increasing and at least gᵢ on x≥n. The base is M. Iteration preserves this lower bound and extra copies only increase it. The final index is at least **gₙ₋₁(n)**. This diagonal eventually beats every primitive recursive function by the fixed-level domination argument in [note 39](39-diagonals.md). The proof does not need a closed formula for the multiplicities.

## A uniform ceiling

Here is a deliberately generous upper estimate. Use the g functions just defined and take n sufficiently large. Keep a running integer bound z≥n on all stored indices and counts. A product or exponentiation of two stored integers costs at most one application of g₁ to z, since g₁(z)=z^(n^z). Assigning a value below z never requires decreasing the bound. All g levels increase both with their argument and with level on this range.

A fixed sequence of operations each bounded by gᵣ costs at most gᵣ₊₁, because z eventually exceeds the length of the sequence. A loop with count at most z at entry, each step bounded by gᵣ on the current bound, also costs at most gᵣ₊₁. These two rules apply recursively to any fixed finite expression with bounded iteration, even when an earlier operation computes a later loop count.

* Each of the 39 `map` rows of [bounds.csv](../results/36/bounds.csv) has an initial map bounded by g₁ on the running bound. One update uses a fixed syntax of arithmetic and loops invoking the preceding map. By the two rules it raises the required level by at most a constant independent of n and the level. [The compiler](../maps36.py) uses the application rules of note 39 with additional constant seeds, n² clocks and n-fold powers of the new map. Even G287, with repetition count h(x) obtained from the previous map, takes a bounded number of extra levels per update. There are at most n² updates and a fixed final consumer. The P-clock exception is G267 above.
* For C11 and C40, charge a constant number of extra g levels per maximum depth d in [the descent induction](51-depth.md). Applying a depth-d power to a lower block is a loop over lower-depth applications. Applying any positive-depth power to a depth-d block needs one such call for the first copy, then a loop on the lower output. This is a fixed amount of additional loop nesting per depth. Neither the original d nor the number of final arguments exceeds n.
* For C47,54–56,58 the maximum rank is at most n+1. Evaluating one constructor body uses a bounded number of smaller pair applications in sequence, and a power adds one loop. The ordered pairs (maximum, sum) give at most (n+2)(2n+3) successive induction stages. Charge a constant number of g levels per stage, as before. Blocks only store subobjects and counts. Constructing the next one does not expand its composition power. The outer n updates and final consumer cost a constant additional number of levels once the uniform application bound is available.
* C59 and C60 use the memory recurrences of note 39. At each level retain a bound for both stored integers and the last two map evaluations on the running bound. The next integer and map use fixed sequences and loops of the same kind. The bound at each level covers calls with larger running arguments as well, by monotonicity. This costs O(n) levels.

Consequently all of these indices are bounded by g at level c(n+1)² on n for some fixed c. In contrast the champion has index Bₚ(n), with B₀=g₀ and Bᵢ₊₁(x)=x raised to Bᵢ iterated x^x times from x. By induction Bᵢ≥gᵢ, and P eventually exceeds that quadratic level bound.

## Auditing the rest

[The strict census](52-census36.md) is exhaustive. [growth36.py](../growth36.py) applies the old profile and index extractors to every yes. A profile is a finite expression in the arithmetic and fixed recurrences of the through-32 analysis. An extracted iteration has a fixed syntax tree of ordinary numerical loops. These functions are primitive recursive, including residue selection. Equality with an older law is checked by matching the whole branch vector or the same index expression. [Additional equalities](../results/36/equal.csv) use identical trees after forward β simplification. No matched law reaches the champion.

The old laws account for 1,319,365 new programs. Common reducts supplied 1,492 of these matches. Of the 2,562 unplaced programs, 521 have size profiles and 1,709 have index expressions. The other 332 need more work on the higher-order or simplified forms.

The 428 programs outside those extractors are in the bounds file. The C rows use notes 51 and 52. For the other rows, the following distinction matters.

* The 210 G rows with `direct`, `cycle` or `reduction` have the numerical proof of [numerals.py](../numerals.py). The 62 `first-order` rows have an analogous carrier proof with the arbitrary map and compressed list rules disabled. In both cases a fixed abstract state has only finitely many integer slots. They store hidden numeral indices, counts of compositions and, when probing a numeral, lengths of chains of a rigid variable. A closure stores fixed code and a fixed shape of environment. Reintroduce an integer for each occurrence of a slot, even if two abstract symbols coincide. A finite successful derivation gives primitive recursive operations on those slots. A numeral acting on a numeral uses exponentiation, a nested power multiplies counts, and application of a fixed closure uses its subderivation. A repeated abstract state or invariant lets us iterate a fixed tuple update by primitive recursion. A cycle uses finitely many such tuples with a tag. The numerical probe returning a unary chain reads its length. The symbolic simplifications before this analysis use only fixed arithmetic and finite cycle selection. This reasoning would fail if an arbitrary changing map could occupy one slot. That is why [the restricted carrier check](../carrier.py) is useful.
* The 41 observation rows return exactly 0, n or P by [note 44](44-observations.md). G173 cancels reversals in a self-pair and supplies M. The map and fixed-point rows were covered above.
* The 17 remaining `carrier` cases have the following independent reductions. These use the simplified terms recorded alongside the original bit strings.

Write N for any numeral of index at least two and Wₖ(X) for the list appending k copies of numerical X, k≥1. A list applied to N gives a numeral by a finite loop. Two such lists applied to one another also give a numeral, by consuming the first copy then the rest.

1. G172 uses T=M U where U a b=a b b. In T T M, unrolling U n times gives T M followed by n copies of M. In turn T M is U iterated on M, so supplying the first M again unrolls n ordinary applications.
2. G180 and G210 use the alternating numeral and list computation of C23. They finish with a numeral or iterate the resulting action on numerals. In G257 a ↦ a (a (R a)) first sends K M to M. A numeral of index x goes to a list of length x² over that numeral. For a list a of length at least two, a (R a) is numerical as in C23, so the next state is numerical.
3. G212,218,232 use J=R M, appending J repeatedly or self-applying the operation that appends it n times. J itself is a list. Appending J to a numeral gives a list, and appending it to a list gives a numeral. For self-application the first n appends act on the appender itself, leaving the string of 2n copies of J. All final numerical applications are ordinary loops. G288 and G293 start at I and use a (a J) and a a J respectively. The first step gives J and the same two classes suffice. In G288 a numerical left side raises the list multiplicity by another factor. In G293 the self-pair is numerical.
4. G216,236,308,312 have b (K b) a=b on numerical b, independently of a. G285 similarly has b (K M) a=M. G309 starts at K, updates by a (a M), hence visits K² M, K M and M, then stays numerical. The two final copies of M suffice even at n=2.
5. G258 updates a by a M D with D x=x x. From K M it gives the nth power of D. Every next power count is obtained by iterating x ↦ x^x on n with the previous count. G301 forms X₀=M and Xᵢ₊₁=R (Xᵢ Xᵢ). Self-pairs stay numerical by squaring the previous pair by self-application. The last I and M therefore give a numeral.

All these latter loops use a fixed number of nesting levels. The upper estimate proves no ordering among the new diagonals themselves.

## Replay and scope

After [the strict scan](52-census36.md), run `python3 growth36.py` and `python3 -m unittest discover` on goblin. The first command can reuse the earlier work/details and work/details35 files. The checks include the ledger digest and syntactic replay of the map formulas. This is a code-assisted mathematical proof, without formal verification. The [growth ledger](../results/36/growth.csv.gz) uses [35-bit law numbers](../results/order35/laws.csv). Empty IDs refer to the [placement frontier](../results/36/frontier.csv). A blank is an unresolved comparison or derivation, never a claim that a function is new.
