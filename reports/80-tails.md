# The remaining folds and the period-three record

Take full β-normal forms without η on M=Cₙ. Work with increasing indices or the indicated periodic indices before applying the running maximum and the unshared score 5x+6. All terms are in [the 37-bit dictionary](../results/37/bounds.csv) and have the separate numericality proof of [note 65](65-census37.md). Write E(x)=n^x, F(x)=x^x, P=n^n, Q=n^P, T(j)=E^\[j](n), p=floor(n/2), r=floor(P/2). Bracketed exponents on maps count applications.

## Yesterday can win twice

In C178 the update sends a to M (a (K (K a))). From numeral x it passes through K (K x) and K x, then returns to x^n. Applying two final M operands therefore gives the following indices with q=floor(n/3) and z=n^(n^q).

| n modulo three | Index |
|---|---|
| 0 | E(E(z)) |
| 1 | z |
| 2 | E(z) |

The first peak wins on all three budgets. Even at m=n−2 the innermost m^floor(m/3) is larger than 2^n by an unbounded factor and smaller than (n−1)^floor((n−1)/2) by an unbounded factor. Taking three outer logarithms places the retained peaks above 218 and below even a delayed 219. Those logarithms also show that the next two raw answers lose. The two shifted positions are ordered by recency within that gap.

For the change in direction at period two, the constructor in G362,448,593,630 sends a numeral a to K a and K a to a a. This is because a (K a)=K a and the other operand is a positive numeral. The update in C98,G450,C180 sends a to K a and K a to a M. Write v=F^\[p](n). The following pairs give the even and odd indices.

| Cases | Pair |
|---|---|
| G362 | E(v^n), v |
| G448 | E(F(v)), F(v) |
| G630 | E(E(v)), E(v) |
| G593 | E(F^\[r](n)), F^\[r](n) |
| C98 | T(p)^n inside E, T(p) |
| G450, C180 | T(p+2), T(p+1) |

The first three and last two rows retain the even output on odd budgets. With m=n−1 at an odd budget, F^\[p](m) exceeds n times F^\[p−1](n) by a growing power but is far below T(p) at base n. The latter follows by the second step since m·m^m is asymptotic to P/e. The former follows from the one-step advantage in the other direction. Use the square propagation in [note 55](55-shifts.md) for all subsequent steps. Thus delayed 444,447 fall after 442, and delayed 448,449,450 after 447 in that order. At even budgets the intervening odd value is also smaller by monotonicity. G593 increases since r grows by more than a whole step.

G296,303,307 use J b=b (K a) or b (K M) in a numerical loop. Applying J repeatedly from a or M alternates the chosen numeral and its constant wrapper. Even n therefore leaves the outer numerical update E, F or x ↦ x^n, respectively. Odd n leaves n fixed. The pairs are (T(n),n), (F^\[n](n),n), (Q,n). The delayed cuts already occur in the previous dictionary.

C146 follows the same constant pair as G421 in [note 72](72-wrappers.md) since the additional application does not change the constant. C148 is the update of G422. C149 gives the self-power pair starting at P after one update, so its indices are v and E(F(v)). G584 alternates x with K(x^n), then uses I and M as probes. This gives n and E(n^(n^(p+1))). For C103 put A a=a (K (a M)). The first call of A on its own nth composition power gives A^\[2n−1] M. The rest bring the count to 3n−2. Pairing steps from M and applying one final M gives T(floor(3n/2)), between the n+O(1) and 2n−O(1) groups. G390 uses the operation a ↦ λb.a b M. Its nth power H satisfies H a b=a b followed by n copies of M. Thus H H M gives a string of 2n+1 copies of M, index T(2n).

## Powers of a changing map

G476 and G480 use h₀(x)=n. Their successors are hᵢ(hᵢ(x))^x and x^hᵢ(hᵢ(x)). In G476 the first row is E. It loses to old G278 by replacing E with F, strictly at the second call. Both have 2^(n−1) full steps and beat the fixed polynomial clocks. G480 has first row x^n and second row H(x)=x^(x^(n²)). From there the word has 2^(n−1)−1 full steps, counting H or a return power as one. The missing step is deceptive. Compare the first H(n)=u=n^(n^(n²)) with the first **two** full steps of the neighbors. G278 reaches F(F(n))^n, smaller by more than a 4nth power. Between its F calls at most n scalar powers can coincide, with combined exponent at most y^n at state y. A lead above y^(4n) before decorations is preserved by the next base-n power against these operations and F. G480 therefore wins. Old G279 instead reaches F(P^n)=u^(n²) at its second step, then takes a further nth power before the next F. This beats H(u) by more than the power 2n² after that F. A lead of y^(2n²) persists against H and every return power of G480, whose base is bounded by the current state. This places G480 between G278 and G279.

For G484 and G486 each new row repeats the map h(x)^x or x^h(x) **n times** from x, starting with h constant n. Thus G484 starts with E^\[n] and has P full levels. It takes an nth power after the first n, beating 1633 where the corresponding improvement comes only on the last step. Branch 1634 gets a one-step advantage at its first step E(P), then an nth power inside the next exponent. It keeps this advantage even against all later decorations. More explicitly, expand the nested blocks. Between full steps the extra powers have exponents at most the current value, with at most n simultaneous block endings. Their combined exponent at a pre-decoration state y is at most y^n. All occur after at least n full steps. A lead greater than y^(4n) before a decoration pays for them at the next exponential and restores the lead. For G486 the first map is x^P and the second repeats x ↦ x^(x^P). There are n+n²+…+n^(n−1) full powers. The first gives T(3), already larger than the square of F^\[2](n). This pays for the one extra F of G539, and each later level keeps the lead. For the upper bound even a fixed number of powers per full step is below r by the geometric sum, giving the cut before G575. In this estimate a block of t full steps with elementary post-powers fits in O(t) levels because the total number of internal nodes of the n-ary expansion is at most t.

## A function whose seed is itself a transformer

For C185 let U(x) a b=a (x b) b and B x=x (U(x)). The program reduces to B B M. Expansion gives

    U(M)^[n] (U(B) M) M
    (U(B) M) Cᵧ = U(Cᵧ)^[ny] Cᵧ.

On numerical maps U(Cᵤ) acts by h ↦ (x ↦ x^h(x^u)). Unwind the first equation down the argument chain xⱼ=n^(n^j), ending at xₙ=Q. Here the seed returns a map. The first returning argument xₙ₋₁ evaluates that map. Hence there are nQ inner levels of the same fold with fixed exponent Q, then n−1 further ordinary powers with bases xₙ₋₂ down to n.

The starting value of the inner return is xₙ₋₁ raised to Q^(nQ+1). It exceeds every fixed power of Q and is below T(7) by taking logarithms. All return bases are at least n, so it beats the F loop from Q after 1963 by the square estimate. Even the x ↦ x^(x^n) loop there fits under T(nQ+4) since a lead over y^(2n) persists through one E step. The inner bases are bounded by the starting return value, so domination by F bounds the result by T(nQ+n+9), below 1963.0001 with 2nQ levels. This calculation uses a map-valued seed at the switch. Treating the seed as just another number would change the clock.

These are hand inductions, tied to the placement table by [tails37.py](../tails37.py). Replay `python3 records37.py` and `python3 -m unittest discover` on goblin. No general period bound outside the enumerated cases is inferred.
