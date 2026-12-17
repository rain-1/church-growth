# All 146 placements and the program that crosses 2,052 laws

Through 35 bits, [1,625,131 programs](../results/order35/members.csv.gz) return a Church numeral on every Church input. This edition places every one. Evaluation means full β-normalization without η. For index k the size is 5k+6 unshared BLC bits. The [laws](../results/order35/laws.csv) identify eventual equality. Strict dominance requires strict inequality for every sufficiently large n.

| Result | Count |
|---|---:|
| Distinct laws | 2,239 |
| Layers by longest strict chain | 2,195 |
| Connected components of incomparability | 169 |
| Pairs with an eventual strict winner | 2,500,409 |
| Pairs where both win infinitely often | 4,844 |
| Pairs where one wins infinitely often and otherwise ties on the tail | 188 |

The [146 programs](../results/order35/resolutions.csv) add 108 laws. Twenty-three programs joined existing laws. The other 123 include multiple spellings of new laws. [The 33-bit champion](39-diagonals.md) remains unique. Its nearest new challenger is still [fourth](45-reset.md).

## Two thousand crossings from one term

The default [atlas](../results/order35/index.html) comparison starts with law 23. One program belongs to it.

    H144   00010101011000011000011011010001010
           λn.n (λa.a (λb.b a)) n (λb.b) n

Write U(b,k,s) for k updates y ↦ b^y from s. Put E(y)=n^y, T(k)=U(n,k,n), F(y)=y^y, P=n^n, H(y)=U(y,y²+y−2,y), p=⌊n/2⌋ and v=H^p(n). Superscripts on functions denote iteration. The [M96 calculation](46-order35.md#reading-the-fixed-models) yields the indices

    even n      n
    odd n       n raised to U(v,v−1,v).

Each pair of updates replaces a numeral by a list and then turns the list into a much larger numeral. The last two arguments are I and the input. For a positive numeral those arguments always return the input. For a list they instead start a power tower.

The odd branch goes between [previous branch ranks](../results/35/branches.csv) 1996 and 1997. If e is T iterated p times on n then v>e⁴ by [the list comparison](41-finish.md#two-sorts-of-lists). Thus v−1 exceeds ne and the new branch beats T(ne). It loses to n raised to U(v,v,n) because the latter builds from v^n instead of v with the same remaining count.

Law 23 lies on layer nine, sharing its even answer with the identity. It trades victories with **2,052 other laws** and has seven further incomparable partners. This single program accounts for over two fifths of the crossing pairs in the entire catalogue. A low layer can hide an enormous subsequence. The [pair ledger](../results/order35/incomparable.csv) records the winners on residues 0 through 11, with an equals sign for a tie.

## Guide to the proofs

H numbers enumerate distinct expression strings in order of first occurrence in the [preserved frontier](../results/35/frontier.csv). H42 occurs twice. All bare branch numbers below belong to the **previous** edition. [The new table](../results/order35/branches.csv) retains those keys alongside the H insertions. [The ledger builder](../finish35.py) checks the pinned frontier and old branch file, re-extracts the arithmetic expressions, applies the comparison certificates and the cuts below, then recomputes the hierarchy. The order of every previous branch is preserved.

* [Feedback loops](47-feedback.md) prove all the comparisons from H43 through old 2077 in branch order. There are 125 [adjacent relations](../results/order35/feedback.csv), including nine identities. In particular the interrupted exponential clocks H57 and H53 land between 2067 and 2068.
* [Restart comparisons](48-restarts.md) give 51 [phase edges](../results/order35/phases.csv) and five [changes of variable](../results/order35/coordinates.csv). Every consecutive edge of the chains below with an entry there uses its indicated certificate. Some additional inequalities are proved directly below.
* [The underlying derivations](46-order35.md) supply the index recurrence of every remaining program from n=8. We do not claim that the strict ordering starts that early.

### Finite powers, equalities and two unwound maps

H1, H25, H31, H123, H125, H129, H135–137, H140 and H145 use z ↦ nz. After k steps the result is z n^k. The code normalizes the entire resulting arithmetic tree and finds an existing identical size formula. The pairs H2/3, H5/6, H10/11, H15/17, H71/72, H94/96, H117/118 and H131/132 differ only by multiplication order.

H93, H95, H97, H98, H101 and H102 concatenate n blocks of n identical steps, with no reset, giving branches 1342, 1339, 1339, 1423, 1421 and 1364. H49 and H110 equal 1359 because x raised to U(x,n,n) is U(x,n,x^n). For H127 the map update is hᵢ₊₁(x)=hᵢ(n)^x starting at x^n. Then hₙ₋₁(n)=n^P, so the final loop iterates y ↦ n^(Py), branch 600. H128 and H130 start with the same map and precompose or postcompose with E, giving updates Eⁿ(x)^n and Eⁿ(x^n) respectively.

Set aⱼ=F^j(n). H141 starts with the identity and updates h(x) to h(F(x))^x. Unwinding gives aₙ raised to the product of a₀ through aₙ₋₁. Branch 499 uses just aₙ₋₁ as the exponent. Writing y=aₙ₋₁, the product is below y² since aₙ₋₂^n<y. Hence the log base n of H141 is below y³ logₙ y, less than y^n, the log of branch 500.

For H142 the update is x raised to h(F(x)). This time start at aₙ and successively raise aₙ₋₁, aₙ₋₂, …, a₀ to the current value. This beats n base-n powers from aₙ, branch 878. Each of the first n−1 new operations uses a smaller base than the current state, so the result loses to E applied to a₂ₙ₋₁. This is 879 because y raised to y F(y) equals F²(y) and the seed P is F(n).

### Shorter clocks and changes of operation

In increasing order, these are the insertions between old neighbors. Read each row independently.

| Below | New cases | Above |
|---:|---|---:|
| 452 | H21 | 453 |
| 465 | H126 | 466 |
| 499 | H141 | 500 |
| 566 | H13 | 567 |
| 633 | H15 | 634 |
| 840 | H22, H24, H23 | 841 |
| 877 | H2 | 878 |
| 878 | H142 | 879 |
| 888 | H14 | 889 |
| 955 | H16 | 956 |
| 1025 | H131 | 1026 |
| 1026 | H138 | 1027 |
| 1243 | H18 | 1244 |
| 1303 | H116 | 1304 |
| 1304 | H115, H114, H113, H111, H83 | 1305 |

H21 is T(n−2). After two applications of F from 2 the value is still constant, so starting from n with n−2 remaining steps gives E the square lead it needs against F. The next branch is T(n−1). In H126 let Z(y)=n^(y²). With y=Z^(n−2)(n) the last power is n raised to y^n instead of y² in 465. The binary tower of branch 466 wins because its first two steps give 2 raised to 2^n, greater than Z(n)^(2n) eventually. A lead z>w^(2n) preserves that margin under base-two exponentiation against Z and pays for the last nth power. H2 is branch 877 raised to P.

For H138 let A(y)=n^(y^n). Branch 1026 does n applications of A, n−1 of F and a final E. H138 replaces F with A, and 1027 replaces the final E as well, since A²(y)=n^(n^(n y^n)). All these changes strictly increase the answer. The other cuts use the certificates in note 48.

### Frozen blocks

| Below | New cases | Above |
|---:|---|---:|
| 1311 | H36, H70 | 1312 |
| 1320 | H128, H37, H40 | 1321 |
| 1329 | H27, H117, H26 | 1330 |
| 1335 | H94 | 1336 |
| 1337 | H71 | 1338 |
| 1339 | H5 | 1340 |
| 1342 | H4 | 1343 |
| 1358 | H124, H130 | 1359 |
| 1407 | H112, H48, H50, H82 | 1408 |
| 1408 | H100 | 1409 |
| 1410 | H75 | 1411 |
| 1415 | H73, H74 | 1416 |
| 1420 | H99 | 1421 |
| 1421 | H8 | 1422 |
| 1423 | H7 | 1424 |
| 1508 | H122 | 1509 |
| 1509 | H9, H104 | 1510 |
| 1745 | H134 | 1746 |
| 1746 | H10, H107 | 1747 |

H36 adds an xth power to each block of 1311. H128 begins by raising the first result of 1320 to n. This lead persists. From z≥y^n one has E(z)>F(y) for y large, and indeed E(z)>F(y)². The remaining base-n powers preserve the square lead against the frozen-base powers bounded by F. H128 restores the nth power at the end. H37 increases the finishing exponent from n to x, while H40 differs from 1321 by decreasing x to n. Both comparisons become strict at the second block.

H5, H4, H8 and H7 add a final Pth power to their lower neighbors. H124 uses n² in place of n in the last exponent of 1358. H130 starts with T(n+1) and at the next restart raises that value to n before continuing with E. This beats an uninterrupted n²+1 steps of E even with H124's last decoration. Applying E to z^n instead of z for z=T(n+1) gives more than the n³ power of E(z). A lead of that size persists through E. In particular just before the last base-n power the winning argument exceeds T(n²)^n², as required.

H112 improves on n+1 plain base-n powers per block when x>n. H82 loses to 1408 by replacing the last x-base power with an n-base power. H99 is 2n frozen-base powers per block, improving on the ordinary E trajectory 1420 at the first restart. H9 and H10 take ordinary base-n towers of heights n³ and nP and raise them to P. H104 and H107 use the same heights, refreshing the base at the start of every n² or P inner operations respectively. After the first refresh the very next power from z is z^z, greater than E(z)^P because logₙ z>P. This margin persists. Refreshing every n steps as in 1510 and 1747 is faster still because both longer block lengths are multiples of n. All other comparisons in this table are in note 48.

### Long clocks

H29 goes between 1659 and 1660. Its seed T(n) agrees with 1659 and its remaining P−1 steps use A instead of y ↦ y^(ny), a strict increase. The seed Fⁿ(n) of 1660 beats T(n) by more than an n² power for large n. This follows from F³(n)>T(3)^(n²) and preservation. Then E on the larger side beats A on the smaller side with that margin. H28 has height 2P−4 between the P+n−1 of 1662 and the 2P−2 of 1663. For the upper comparison E² iterated P−1 times beats P−2 iterations of E after F by starting one double step ahead and keeping a square lead.

For clocks given by entire orbits use [note 40](40-races.md#clocks-that-are-themselves-orbits). H139 has height n T(n−1), above all fixed-height clocks and below T(n), placing it after 1970. Put f=Fⁿ(n). H19 does f further F steps from f, equivalent to f+n steps from n. Thus it lies strictly between the f and nf steps of 1975 and 1976. H20 and H12 both use three-height operations where 1981 uses two. Their clocks have heights 3n up to bounded error, compared with 2n for 1981 and order T(2) for 1982. H20 multiplies its clock by n. H12 still wins because it raises the inner argument to n before the innermost base-n power in every update. Already after one update the resulting fourth tower level beats the third by more than an n² power, a margin preserved by the common lower three-power operation. This gives 1981, H20, H12, 1982.

### Different numbers of outer rounds

Write V(x)=T(x−1). The comparisons with the list families below use the [three versus two estimate](41-finish.md#two-sorts-of-lists). Three V steps beat two H steps with a large reserve. This puts the p-round list group below n−1 rounds of even V, and the ⌊P/2⌋ group below P rounds. Two iterations of x ↦ T(x) in turn beat one of x ↦ F^x(x) for large x.

* H30 performs n−1 updates T from n. It goes after 2000 and before 2001, which increases the base on restart. H143 improves on 2002 by starting at P instead of n and adding a final n-power. H43 gets n rounds of U(x,x−3,x). The first gives T(n−3), already far larger than P. Its lead through the remaining n−1 rounds pays for the missing three inner steps and H143's final n-power by the linear-clock estimate of note 47.
* H32 lies after 2077 and before 2078. Its counter starts at 1 and updates k ↦ k T(2k−1) n times, finishing with T(k−1). The first counter is P. The second equals P T(2P−1) and already beats the **first** value F^P(n) of 2077 by many tower levels. For detail, F iterated j times from n lies below T(j+1) by the square-lead bound. If k exceeds F(y)², then T(2k−1) exceeds the square of F applied to F iterated F(y) times from y, since y+F(y)+2 tower levels suffice to bound the latter before squaring. Pair the remaining n−2 counter updates with outer updates of 2077. The final T(k−1) also beats one such update. For 2078 the [counter update](36-loops.md) is k a(k), where a(k)≥T(2k). It wins term by term and the final a beats T(k−1).
* After 2079 insert H120, H119, H121, then 2080. Their n² repeated updates are U(x,x−1,x), F iterated x−1 times from x, and T(x). The first two differ by frozen versus changing base. The third wins at the initial state by the one-step head start. This fourth-power gap persists by height. Branch 2080 increases the base at restart. The lower comparison follows because 2079 is bounded by 2n+2 rounds of x ↦ F^x(x) by note 36, and a fixed number of V updates pays for one such round. Likewise H133, P rounds of T, lies between 2088 and 2089.

## Replay and scope

On goblin from a checkout containing the [previous edition](46-order35.md), with assertions enabled, run

    python3 finish35.py
    python3 browse35.py --complete
    python3 -m unittest discover

The test independently compares all law pairs, recomputes layers, checks the entire membership join and tests extra expressions outside the census. The [remapping](../results/order35/remap.csv) translates law IDs, distinct from branch ranks. The old frontier is preserved as an input to the replay. The ordering combines symbolic procedures and family-specific mathematical proofs, some implemented as explicit cuts against a pinned table. The checks do not constitute a Lean formalization. The result covers exactly the always-numerical class, leaving other output shapes and finite domain exceptions outside this order.
