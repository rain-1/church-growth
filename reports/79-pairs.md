# How many copies are on the right?

The programs here take Church inputs M=Cₙ. We count unshared BLC bits in full β-normal forms without η. Since [the census](65-census37.md) proves numericality, we can use the index y before scoring 5y+6. We compare running maxima through input n for sufficiently large n. The first four [programs](../results/37/bounds.csv) start at K M, iterate a constructor n times, then probe with M.

## Refining a numericality proof

In [the original pair rule](../proof37.py), one X acting on any positive composition power of X gives a numeral. The [new compiler](../selfpair37.py) retains its index q(s) for X acting on s copies. Write X(x) for the numerical action, d=q(1), Y for the next map, m for the index of Y applied to the term X. Initially X(x)=q(s)=n. With brackets denoting composition, the critical distinction is

    X^[s] applied to X     has index X^[s−1](d)
    X applied to X^[s]     has index q(s).

There is no commutation law here. To obtain the [three new equations](../results/records37/pairs.csv) interpret the constructor first on a number, then on X, then on s copies of Y. A numerical operator multiplies a block length or raises a numerical index to a power. A block of length j on another block first contracts one copy and then executes j−1 numerical steps. For the mixed case Y applied to a power of X, expand the same constructor once with this argument. This uses only old X contractions. Thus the interpreter proves the induction by finite substitution.

For C136 the next map is X^\[x−1](q(x)). It remains constant n for x≥n since the old map sends every admissible number to n and all q values are ≥n. This is so even though the self-pair squares its own exponent tower. For C132 put Zᵤ(y)=u^(y²). The next map is Z_d, and the new d is Z_d(Z_d(d))=d^(d^(2d²)). The result after n steps is dₙ₋₁ raised to n². It beats the fixed-base double application of Zₙ after the common first pair and loses at that pair to the n³ exponent in row 409. The first difference is amplified by the next pair beyond the final n² power, giving the cut in 827.

## C134 and C133 in increasing order

The two bodies are b ((b X) X) and b (X (b X)). The equations in more readable form are

    C134    Y(x) = X^[x−1](d)^x
            m = q(d)
            a = Y^[s−1](m)
            b = X^[a−1](d)
            q_new(s) = Y^[s−1](X^[a−1](q(b)))

    C133    Y(x) = q(x)^x
            m = X^[2](d)
            q_new(s) = Y^[s](X(Y^[s−1](m))).

The first map in both cases is E(x)=n^x. The second maps use T(x−1)^x and T(x)^x respectively, with T(j)=E^\[j](n). In C133 a whole second run of s−1 calls lies inside the s calls of q_new. At high levels this buys almost twice as many calls as C134. The latter's benefit is a large initial argument.

Here are uniform estimates giving the cuts. Use the g rows of [note 39](39-diagonals.md). For i≥3 each level-i numerical map H at x≥n has a window bounded by

    gᵢ₋₁^[a x−10](n) < H(x) < gᵢ₋₁^[a x+50](x),

where a=1 for C134 and a=2 for C133. These bounds also apply with the final xth power removed. For i≥2 a square lead in the argument therefore gives more than ten spare gᵢ₋₁ calls across these two families and the linear families of note 39. At i=2 the same implication follows by the explicit tower formulas, with at most a fixed number of E steps per first-row call.

For detail, prove the windows together with the auxiliary bounds

    mᵢ,dᵢ < gᵢ^[40](n),      qᵢ(s) < gᵢ₊₁^[10](max(s,n)).

At level one C134 has m₁=d₁=n and q₁(s)=T(s−1), while C133 has m₁=n, d₁=P=n^n, q₁(s)=T(s). At level two the numerical maps are bounded by two g₂ calls.

Indeed a run of H from mᵢ uses at most a fixed number of gᵢ calls per step. Two gᵢ₊₁ calls cover the start and the run. For C134 the two inner runs of the previous map at count a each fit in two gᵢ calls on the running maximum. The previous q uses at most ten gᵢ calls there. One further gᵢ₊₁ absorbs these fixed costs, followed by two for the final run. At s=1 both current runs disappear. The previous q at d costs ten gᵢ calls after one to dominate d, then two runs costing two each and a further previous q costing ten. This is below forty. In C133 at s=1 there is just one current call after the old map, also within forty. These estimates hold at level two by the same reasoning.

For the window itself C134 starts at dᵢ₋₁, below the first 41 calls of gᵢ₋₁ on n with a square to spare. Pair the remaining calls by the square implication at i−1. In C133 the inner start is mᵢ₋₁=Xᵢ₋₂^\[2](dᵢ₋₂) below one gᵢ₋₁ call. The intervening lower map and final power each fit in a further call. For the lower estimates discard the first call to get the initial square lead and drop the intervening map and final power. This proves the stated induction with the **upper additive allowance 50**, and lower allowance 10. These absolute constants suffice uniformly. The square implication follows since z≥x² pays for either linear count, the starting argument and the additive allowances.

Thus C133 at n beats C134 and loses to the square-clock G623. For the lower neighbor T′ₙ of note 39, C134 must make up a missing call. At level i, mᵢ=qᵢ₋₁(dᵢ₋₁) dominates Hᵢ₋₁^\[dᵢ₋₁−1](n) directly from the equation. Here dᵢ₋₁≥n and in fact dⱼ≥Hⱼ₋₁^\[n−1](n) from level three. Hence mᵢ beats the square of the stored T′ seed d′ᵢ₋₁, bounded by eight gᵢ₋₁ calls, for large i. Also dᵢ≥Hᵢ₋₁^\[mᵢ−1](n) and the same estimate at the next level provides the following stronger comparison. Put i=n−1. The desired starting advantage is dᵢ>d′ᵢ², with d′ᵢ=T′ᵢ(d′ᵢ₋₁). In dᵢ the inner b=Hᵢ₋₁^\[mᵢ−1](dᵢ₋₁) already exceeds T′ᵢ(d′ᵢ₋₁) squared by the window counts. The term qᵢ₋₁(b) exceeds b. Pair the remaining n−1 calls, proving the lower cut.

## A paired-list sandwich for C156

Use the Wᵢ of [note 64](64-phases.md). Let Lᵢ(y) append two Wᵢ to a numeral, and dᵢ be the index of Wᵢ Wᵢ. For y of the parity of n,

    L₀=E^[2],   d₀=P
    Lᵢ(y)=Lᵢ₋₁^[(y+1)n/2−1](dᵢ₋₁)
    dᵢ=Lᵢ₋₁^[n−1](dᵢ₋₁).

Indeed the two operands produce a string of (y+1)n lower operands, the first two of which yield dᵢ₋₁. At odd n the answer is E(Lₙ₋₁^\[(n−1)/2](n)). At even n put z=Lₙ₋₁^\[n/2−1](n). The answer is Lₙ₋₂^\[nz/2](n), as the last unpaired list consumes M.

Each Lᵢ(y) lies between gᵢ₊₁(y) and a fixed number of gᵢ₊₁ calls at y **from level one**. For the start L₀ dominates E and two applications cover g₁. The long count at level one pays for the factor two and the reset. At subsequent levels use n y/2 or more calls to reach y and then carry out y steps. For the upper bound dᵢ≤Lᵢ(n) for n large. A first higher-row step covers this stored argument and O(ny) previous calls, and a second executes them. The final even expression therefore lies between gₙ(z) and a fixed number of gₙ calls from z. So both residues beat G657 of [note 74](74-windows.md). Both lose to n calls of Sₙ. Indeed two Sₙ calls from n exceed the fourth power of Lₙ₋₁(n), since the second has more than n² inner iterations. From z≥y⁴ one Sₙ call beats Lₙ₋₁(y) to the fourth by the same window against O(ny) steps. There are ample spare S calls to absorb the even finish. This sandwiches the running maximum as well, even without assuming monotonicity across residues.

Run `python3 records37.py` and `python3 -m unittest test_transport37` on goblin. The pair compiler checks the equations. The uniform bounds and placement choices are mathematical arguments.
