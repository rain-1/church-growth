# How much does a restart buy?

We compare eventual indices of always-numerical BLC programs on Church inputs n. The unshared size after full β-normalization without η is 5k+6 for index k. H labels refer to the [resolution ledger](../results/order35/resolutions.csv), integers to [old branch ranks](../results/35/branches.csv). Write E(y)=n^y, F(y)=y^y, P=n^n, T(j)=E^j(n), U(b,j,s) for j iterations of y ↦ b^y from s. Superscripts on functions mean iteration.

## Four functions with the same first output

Repeat each row n times, starting at x=n.

| Case | Update |
|---|---|
| H112 | x raised to Eⁿ(x) |
| H48 | U(x,n,n^x) |
| H50 | Eⁿ(x^x) |
| H82 | n raised to U(x,n,x) |

The final values are strictly increasing down the table for large n. All four first updates give exactly T(n+1). On restart, read the n+1 exponentiation bases in computation order, starting at x. H112 uses n for n steps then x. H48 uses n once then x. H50 uses x once then n. H82 uses x for n steps then n.

So H112 loses to H48 and H50 loses to H82 by monotonicity. How can the lone x at the beginning of H50 beat all those x's in H48? At a common large input, the first outputs of the inner calculation are x^x against n^x. For x>n² this is already a square lead. Then n^z > (x^y)² whenever z>y² and y≥n^x. Hence the lead survives the remaining n steps. Monotonicity in the starting value carries the comparison through every outer iteration.

This argument works for any common length at least three and is an example of an automated test in [restart.py](../restart.py). It can compare products and powers in addition to words of bases.

## Freezing a variable changes the geometry

H75 is `00010110000101110000101110101011010`. Its update B(x) starts y at n and repeats

    y ↦ y^(y^x)

n times, with x held fixed. For **any** fixed positive p, setting z=y^p gives

    (y^(y^p))^p = (y^p)^(y^p) = F(z).

The update therefore satisfies B(x)^x = Fⁿ(n^x). The x in the initial value matters on every restart. For old branch 1411, the same inner step starts at x, giving C(x)^x = Fⁿ(F(x)). H100 uses a fixed base as well as a fixed exponent. More generally

    (c^(y^p))^p = (c^p)^z.

So H100's block D(x) satisfies D(x)^x = U(F(x),n,F(x)). The prover factors the exponent as a product of powers of y and adds exponents to discover p, which can itself be an expression in the frozen parameter. It emits [five changes of variable](../results/order35/coordinates.csv). For H13 and H15 the exponent p is 3 and n+1 respectively. Their results are exactly old branches 566 and 633 raised to p. In each case the next branch uses the strictly greater power P.

**H75 sits strictly between 1410 and 1411.** The upper bound follows from n^x≤F(x), strict after the first block, and monotonicity of the original updates. For the lower bound 1410 has update A(x)=x raised to Fⁿ(x). Let Y=Fⁿ(n). Then B(n)=Y^(Y/n)>n^(2Y)=A(n)². If z>y² for the two outer states, n^z>F(y)². Iterating F another n−1 times yields u=F^(n−1)(n^z)>Fⁿ(y)². Also u>z². Hence

    B(z)=u^(u/z) > y^(2 Fⁿ(y)) = A(y)²

for large n. For the strict estimate use u/z>√u>Fⁿ(y) and u>y². This proves the lower bound even though evaluating both maps at the same fresh argument would discard the advantage from earlier blocks.

## A procedure for switching between loops

The [phase ledger](../results/order35/phases.csv) gives 51 strict comparisons. Write Tⱼ(w)=Eʲ(w) and take R=T(5). A positive step of height h lies between Tₕ(w) and Tₕ(w^c) where c²<R. The [envelope proof](33-towers.md#counting-layers) gives, for w≥R,

    Tₕ(w^c)^R ≤ Tₕ(w^R).

This estimate works step by step even when **the step changes**. From state w the output after a tail of total height L lies between T_L(w) and T_L(w^R). A final power by at most R can be included by using the reserve on the last step. Combine intermediate height-zero factors with the following or preceding positive step before applying this argument.

The compiler reads a sequence of loops from inside out. It adds their heights with multiplicity, including any finishing expression. For an inner loop of count k with a frozen outer state, it distinguishes three quantities.

* Measure the first block at x=n by ordinary orbit arithmetic.
* For every later block, substitute the seed into the first inner update. Count its height **in x**. Call this a.
* Count the height h of a later inner update in the moving variable y, and add the finishing height d. Each later block then contributes a+(k−1)h+d.

These counts are used with the envelope conditions checked below. In particular an exponent held fixed during a block can require a change of variable. Height arithmetic by itself supplies no general bound in this situation.

For H73 the inner step is x^(y^y), starting at n. The first block has height 2n. On restart the first step x^P contributes zero heights and n−1 double steps remain. For H74 the step is y^(x^y) starting at n. The first block again has height 2n, but the first step on restart is n^(x^n), contributing one. Total heights are

    H73     2n²−2n+2
    H74     2n²−n+1.

The one-height difference at restart has accumulated to n−1. Both lie between 1415, of height n²+n, and 1416, of height 2n²−2.

### Why the comparisons certify a tail

The code evaluates seven updates of each initial orbit in exact [hereditary base-n arithmetic](33-towers.md#exact-arithmetic-without-expanding-a-tower). It subtracts the heights spent, which can differ between the two programs. These prefixes are above R and bounded by fixed-height towers. If the remaining height difference tends to infinity in either direction, the higher side wins. Otherwise the difference is a fixed integer d. To certify that state u beats v when u has d extra layers, check

    T_max(d,0)(u) > T_max(−d,0)(v^R)^R.

Apply the remaining common tower to both sides and use the envelopes. The whole procedure depends only on the prefix and the sum of the remaining heights. It need not unfold any of the later phases. This gave nine height and 31 prefix comparisons.

For the eleven restart tests take a common x above every fixed-height expression in n and use R=x^10 instead. After seven inner updates both states exceed R. In this ledger the step trees with x frozen have costs at most 10x², with at most one final power or exponent bounded by R. The same inequality proves a block comparison for all such x using the formal large-state variable of note 33. The outer block maps are increasing. Their first blocks agree, or the smaller program ends a plain trajectory with a special last block. In H4, H5, H7 and H8 use the unadorned plain block until the end. The checked upper comparison allows even an extra Pth power on that block. For H71 the upper branch 1338 instead replaces the final step by E. The check allows that weaker upper step at every restart. The remaining restart comparisons have exactly equal first blocks. These arguments justify lifting the comparisons to the full programs.

### Envelope audit for the recorded families

Here are details on using the hypotheses rather than relying on syntax alone.

* Fixed steps and phases use products and powers with positive-height paths based at n or the moving state, and fixed costs below √R. An intermediate nth power in H14, H22 or 1304 folds into the next step. In H18 the intermediate base-n power contributes one full layer. In H117 the step y y^y lies between E(y) and E(y³).
* In a frozen block, once y≥x, bound a base x between n and y. A factor x in an exponent product is at most y. The steps here then have upper bounds E(y⁴) or E²(y⁴), with corresponding lower powers. For a finish raising an inner result to x, absorb x into the last exponent using the input to the last step as an upper bound on x. A restart x^n or x^P of height zero folds into the following power with fixed cost bounded by a polynomial in P. A restart n^(nx) or n^(x^n) has height one with admissible cost. This covers the restarted base loops, including H36, H70, H71, H73, H74, H94, H99, H104, H107, H122 and H134. The first block, with x=n, uses ordinary fixed costs.
* For H100 one cannot replace the frozen exponent x by a fixed cost in n. Instead the entire block lies between U(x,n+1,x) and F^(n+1)(x). The lower bound follows from the first step x^(x^x) and the subsequent inequalities x^(y^x)≥x^y. For the upper bound use the coordinate identity above and dominate the fixed base F(x) by the moving state. Both bounds have n+1 heights with uniform cost. The first block is compared from its own prefix with x=n. This gives the two prefix edges placing H100 between 1408 and 1409.
* The other uses of x as a frozen exponent in the new placements are handled by the exact coordinate argument for H75. The compiler's numerical height is never used on its own to certify those cuts.

The code applies these tests to a pinned inventory. New terms require checking the same envelope and propagation hypotheses. The inequalities are mathematical proofs, with symbolic certificates and regression tests, without proof-assistant verification. Run `python3 finish35.py` and `python3 -m unittest test_finish35` on goblin. [The closing note](49-complete35.md) records the remaining placements.
