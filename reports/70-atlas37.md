# Twelve residues for the 37-bit record atlas

> This note describes the [archived first edition](https://github.com/rain-1/church-growth/tree/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37). See [the completed ledger](75-atlas37.md) for current IDs and counts.

[Download the offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/index.html) and open the saved file. Try records **#112 and #113**. Both set peaks of index n^(n^n). The first does so every six inputs, the second every four. At budgets 0 through 3 modulo twelve they last set exactly the same peak. The four-step record pulls ahead at 4, the six-step record retakes the lead at 6, and the four-step record wins again from 8 through 11. Their mask is `====BBAABBBB`. Both records are nondecreasing.

The domain is closed BLC programs through 37 bits which normalize to a Church numeral on **every** Church input including zero. Use full β-normal forms without η. The record at N is the largest unshared score 5k+6 of any returned Cₖ on inputs 0 through N. The [numerical census](65-census37.md) is complete. This edition of the growth hierarchy is **partial**.

| Status on goblin | Count |
|---|---:|
| Members of the initial frontier placed | 3,204 of 3,394 |
| Programs with a record ID | 5,305,005 of 5,305,195 |
| Record laws new to this edition | 1,433 |
| Distinct record laws placed | 4,734 |
| Strata by recurring peaks | 4,721 |
| Longest strict chain among placed laws | 4,666 |
| Strictly ordered pairs | 11,202,283 |
| Pairs trading wins | 646 |
| Pairs with ties and one occasional winner | 82 |

The [remaining 190 programs](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/frontier.csv) are all in the higher-order extraction group. The [bounds](../results/37/bounds.csv) give 141 limited carrier proofs, 32 residue proofs, six pair-map, five rank, three right-depth and one each of memory, list-pair and diagonal-map. These methods certify that the output is numerical. Several forget how many copies of a map survive. In particular the first three remaining rows iterate an operator n times, then apply that whole construction twice. Reusing a proof that a result has numeral shape does not recover its magnitude.

## What changed

* [Two words applied to themselves](67-words.md) are #861 and #876. The direction of concatenation affects the third weighted count.
* [The second clock](68-clocks37.md) allows an ordinary orbit prover to compare a number of levels, even across a change of operation.
* [Correction to 36 bits](69-correction.md) moves old #2145 below old #2143 and #2144. The earlier edition is archived. All 477 earlier crossing and tie masks repeat twice without alteration.
* [Four more programs](71-seeds.md) beat the old 33-bit winner. There are now at least eight. [The top three](66-feedback.md) are unchanged. The placement frontier may still contain faster functions than the old champion.
* [Exact annotations and wrappers](72-wrappers.md) recover values lost in numericality proofs. C172 is #113 by [note 64](64-phases.md). C179 removes n−1 pairs of arguments from n constant binders on I. At depths zero and one it alternates. The final M M gives n on residues 0,1 modulo four and n^n on 2,3. This gives #56.

## Reading and reproducing the result

The [resolution table](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/resolutions.csv) uses one-based row numbers in [the original frontier](../results/37/frontier.csv). [Branches](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/branches.csv) describes the raw score laws. Old keys are multiplied by 10,000 except the corrected branch. C and G labels denote the index of the named reduct on its stated residue. [Record laws](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/laws.csv) list the surviving branches with @-d meaning evaluate **every** variable at n−d. [Remap](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/remap.csv) translates previous IDs. [Membership](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/members.csv.gz) lists programs by ID. [Winner masks](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/incomparable.csv) give every exception to eventual strict order among placed laws.

All unbounded raw branches used in a residue are increasing there, or are earlier record laws themselves. The last occurrence of each branch therefore suffices. A repeated value on a smaller input cannot improve it. The new budget period is lcm(4,6)=12. Sorting each vector of twelve positions from largest to smallest defines the browsing strata of [note 54](54-records.md). Only coordinatewise strict superiority gives eventual strict dominance. An early bounded output can matter permanently. Rows 439,451,453 peak at index one and eventually give zero. This is in addition to the 285 earlier exceptions in the 37-bit match pass.

With earlier results present and assertions enabled run on goblin

    python3 records37.py
    python3 browse_records.py --37
    python3 -m unittest discover

[place37](../place37.py) pins the frontier digest and builds a chain against the earlier reference keys. The [comparisons](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/certificates.csv) include exact identities, power comparisons, seed arguments and explicitly named counter cuts. A sorting probe proposes a position. The orbit merger demands both neighbors or an identity. [cuts37](../cuts37.py) also inserts hand-supplied chains. Each group in a chain represents one value. In the [checkpoint table](https://github.com/rain-1/church-growth/blob/84ab29a94589f32851d8a3f05cc15b22e0e8814d/results/records37/checkpoints.csv) a sign is conditional on the envelope for that step. These are research calculations with mathematical arguments, not independent formal certificates for every edge. In particular the many hand placements deserve further checking.

## Guide to the remaining arithmetic in the ledger

Use E(x)=n^x, F(x)=x^x, T(j)=E^j(n), P=n^n, p=floor(n/2), s=n². References below divide old keys by 10⁶. Fixed expansions of the C reductions use [note 65](65-census37.md). C15–17 have count u ↦ 2u+1 from zero. C30 iterates b ↦ b (b M) twice from M, giving n^(n^(2s)). C50 and C137 give T(n), C122 and C166 give T(n−1), C76 gives T(P−1). C101 and C102 compose n letters and n M's in opposite orders, giving E(P+n) and E((1+n)P). In C163 the successive probes on M are n^(n^(i+1)), giving n^(n^P) after the final M. C164 appends n copies to I, acts by M and supplies one last M. C127 on positive numerals alternates M and zero from the first two levels for odd n, since a zero argument resets to M. For even n it stabilizes at M from the second level. The memory maps on K M send both a numerical argument and a self-pair to M, by the same expansions as in note 65.

For the arithmetic insertions take logarithms base n. A product update on n^u becomes an affine map. Row 552 gives (3^(n+1)−1)/2. Rows 785,827,1062 use 2nu+n, s(u+1), P(u+1) respectively from one. Rows 1853 and 2240 use nu+1 for s and P steps. The strict gap between 827 and 788 uses the limiting coefficients 2 and e after division by n^(2n). Row 2239 iterates n E(x) from n. After k steps it is n times the nth power of the (k−1)st iterate of E(x^n) from n, by direct substitution. The other close product change is in note 67.

For switches use the envelope and frozen-base estimates of [note 48](48-restarts.md) and [note 62](62-complete36.md). For example row 255 is exactly F^(2n−2) by (x^x)^(x^x)=x^(x F(x)). The fold at 822.000111 loses to 707 because its later bases decrease, and 707 loses to 255 because it takes only an nth power at its middle switch. Row 396 starts at n^(P²) and then uses E(E(x)²), below the E(E(x)F(x)) of 822.0002. In 1383 the power y ↦ y^(y^x) changes to F in z=y^x. The round is the xth root of F^n(x), strictly between x raised to F^(n−1)(x) and F^n(x). Row 77 has three loops. At an inner restart from y the first step n^(y^n) adds one level, and each of n−1 further steps adds two. Its first outer round costs 2s−n+1 layers. This puts it between s+O(1) and 2s, and its later linear clock preserves the resulting spare powers.

For new delayed finite cuts put m=n−1. The (2m)th power of m dominates (3n)^n but is o(n^(2n)/log n), giving the cut after 87.0001. Similarly m^(m³) lies between 2^(n³) and n^(n³)/log n. Since m^n is asymptotic to P/e, m raised to m^n lies above 3^P and below n^floor(P/2). The delayed 143 is below 2573 because m^m<n^(n−1). The delayed 223 is below 2775 because m raised to m^m is o(2^P), while exceeding the corresponding delayed 220. Row 3183 only gives a tower on odd inputs. The n−1 blocks of n powers followed by E give s−n+1 levels. At even budgets the previous tower has s−3n+3 levels, between the half-square and s−n groups. The unusual four- and six-step envelopes are checked in the same twelve-position comparison.
