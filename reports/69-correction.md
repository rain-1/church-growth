# A missing level in the comparison at 36 bits

The order of the previous atlas needs a correction. With full β-normalization without η on Church inputs, take the largest unshared output size through input n. Among [the 36-bit record IDs](../results/final36/laws.csv) the corrected increasing order here is

    2142 < 2145 < 2143 < 2144 < 2146.

Record 2145 is `010001100110001100000010110011101010`. The correction reverses exactly two strict pairs in the old table. The [new remap](../results/records37/remap.csv) implements this change. The census, champion, record equivalence groups and incomparability masks are unaffected. We preserve the earlier files and [original argument](62-complete36.md#frozen-parameters-and-whole-clocks).

## Put the two computations on the same clock

Let E(y)=n^y, F(y)=y^y, A(y)=y^(y²), P=n^n. All functions below are increasing on the relevant tail. It suffices to compare output indices because the score for index k is 5k+6.

Record 2145 takes n rounds from x=n. In each round start y=x^n and repeat y ↦ x^(y^x) exactly n times. For one round put z=y^x. Now the computation is

    z₀=x^(nx),       zⱼ₊₁=F(x)^zⱼ,       yₙ=zₙ^(1/x).

The old argument compared initial values n raised to n raised to n² and n raised to n raised to n+1. The first of these **already used the seed P and a step**. The old neighbor has an additional iteration. At a common horizon it is the larger one.

The new frontier conveniently supplies two intermediate bounds. Call row 1339 L, with round A^n(F(x)), and row 1195 R, with round F^n(A(x)). Then

    2142 < L < 2145 < R < 2143.

Here 2142 has round F^n(F(x)). This gives the first inequality. For the third, z₀≤A(x) and z₀>F(x). Thus the variable-base F trajectory from A(x) wins at every positive step, even before taking the root.

For the second, compare at a common x≥n. After the first step of L its logarithm to base x is x·F(x)². For 2145 the logarithm is x^(nx). Their ratio exceeds x⁵ eventually, uniformly in x≥n. Thereafter a fourth-power lead for y over w propagates since x^(y^x) dominates w^(4w²) for y>w⁴. Both maps increase with their argument, so this proves the inequality through all n rounds.

Finally 2143 does n²+n−1 steps of g(y)=n^(y^n) from n, then one E. Compare with R's n²+n steps, each either A or F. At step one n^P beats n^(n²) by more than a fourth power. At y>w⁴ both g(y) and even E(y) exceed A(w)⁴ for all sufficiently large w≥n. This proves the last inequality, including the final weaker step. The initial gap also admits the intermediate row 1820 using n steps of A and one frozen-base power per round. It beats R by replacing F after their common initial A and using the earlier gain to pay for the last frozen power.

## A reusable error detector

[cert37.check](../cert37.py) compares a neighborhood of earlier and proposed cuts with the independent power checkpoint of [note 48](48-restarts.md). It found the reversal while checking the insertions, even without a direct comparison of every pair. The [checkpoint log](../results/records37/checkpoints.csv) records conditional signs on the corrected order. Its use depends on the power envelope for each map. A comparison which returns no sign proves nothing. The direct proof above is independent of that implementation.

On goblin run `python3 records37.py` then `python3 -m unittest test_records37.Atlas.test_correction`. The test checks the actual two reversals and the full relative order of all 3,301 earlier IDs.
