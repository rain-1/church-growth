# Six is the first failure

For a closed program F, ask whether F Cₙ has a full β-normal form equal to some Church numeral Cₖ, without η reduction. A failure may be a perfectly good normal form. At **35 bits** the least sufficient initial test set 0,…,b has b=6. Through 34 bits b was five.

The only program requiring the new input is [O30](../results/35/resolutions.csv).

    00010101101000011000011000111000110
    λn.n n (λa.a (λb.b (λc.a))) (λa.n)

It normalizes on every input. Its output is Cₙ except at **positive multiples of six**, where it is λy.Cₙ.

## An orbit changes period

Write M=Cₙ, X=K M with K u v=u, R u v=v u and A a=a (R (K a)). For n positive we perform P=n^n updates A starting at X. We have

    X → M → W       where W z = z X … X   (n copies).

Indeed R X appends X and M iterates that operation n times. Now W (R (K W)) reduces to X (K W) followed by n−1 further copies of X. Start at M and append those copies. Since M X=X and X X=M, the third state returns to M for odd n and X for even n.

For odd n the transient consumes one step, then an even number of steps remain in a two-cycle. For even n we have a three-cycle from the start. When 3 divides n, P is zero modulo three. Otherwise an even exponent makes P one modulo three. This proves the formula for n positive. At zero C₀ C₀ reduces to I, so we perform one update, obtaining C₀.

The extra binder in X survives normalization. Testing one more input detects something that neither parity alone nor divisibility by three alone could detect.

## Automatic obstructions

[power35.py](../power35.py) reasons about a **fixed input**, even when the repetition counts inside the term become enormous. For this census it keeps counts below eight exactly and larger ones modulo six, tagged large. Addition and multiplication respect this equivalence. So does exponentiation. The small exceptional bases 0 and 1 and zero exponent are distinguished. For other bases the threshold test is immediate. Modulo two and three, powers are determined by the base residue, positivity of the exponent and parity. The optional modulus twelve also needs modulo four, where an even base vanishes from exponent two onwards and an odd base has period dividing two.

For a positive count k the application Cₖ g represents k-fold composition. Repetition of a constant function leaves that function. Repetition of Cᵦ gives C indexed by b^k, by expanding its two binders. The calculus avoids identifying C₁ with I. Powers of powers multiply their counts. To apply a power to a seed, run the abstract action. An exact small count can finish directly. Otherwise require a repeated abstract state with entry no later than the threshold and period dividing the modulus. The transfer rules hold for every concrete representative, so iterating around this abstract cycle preserves the stated information. No equality of concrete closures is assumed.

Probe the result under one and then two binders with rigid variables. A rigid head after one, a lambda after two, or a rigid head with at least two arguments after two excludes every numeral by confluence. The two variables can share one abstract tag for these tests. Nothing depends on which variable was seen. Even divergence in an unexamined operand cannot repair a rigid head. Failure of the abstract evaluation yields no verdict.

This accounts for 47 short results, nine long ones and two forks in the last pass. The other five rejections come from the [absorber](36-divergence.md) under an unused binder, three certified head pumps after β-simplification, and O42 where an iterated K applied to I has at least three lambdas on input two. For the pumps a β-reduct with no normal form suffices by confluence.

## Scope and replay

The upper bound is a finite exhaustive result using the [positive proofs](44-observations.md) and the rejection ledger. Every negative entry supplies an input at most six. Only O30 uses six and its smaller cases were proved above. Other witnesses need not be minimal. This does not give a cutoff for larger programs or a first-divergence theorem.

On goblin run `python3 extend.py 35 --jobs 10`, `python3 tier35.py` and `python3 -m unittest test_tier35` with the published growth files. The [strict ledger](../results/35/strict.csv.gz) covers exactly 35 bits. Combine it with the previous editions for smaller lengths.
