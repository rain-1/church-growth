# A seed lead can disappear on the second call

We compare the numerical indices of the [37-bit programs](../results/37/bounds.csv) by their eventual running maxima. Use full β-normalization without η on Church inputs. Index y costs 5y+6 bits. The recurrences below increase with n on the tail by induction, hence work for records. The [generated updates and consumers](../results/records37/maps.csv) use the conventions of [note 73](73-transport.md). Powers of maps count applications. Put s=n², P=n^n, E(x)=n^x, F(x)=x^x and take x≥n large.

## The two clocks

Let g₀(x)=x^n and gᵢ₊₁(x)=gᵢ^\[x](x). Consider two other families, with the same initial row.

    Kᵢ₊₁(x) = Kᵢ^[x²](x)
    Bᵢ₊₁(x) = Bᵢ^[F(x)](x)

Here B has **no** final power, unlike the old champion. A prime on a family changes the initial row to x^P. Then for large i

    K′ᵢ(n) < E(gᵢ(P)) < E(Bᵢ(n)) < B′ᵢ(n).

The left comparison is a gift of the starting value. At level one g₁(P)=P^(n^P) and K′₁(n)=n^(P^s). At level two there are P calls against s. But in the middle comparison both sides get P calls. Worse, the first call goes the wrong way. Put y=B₁(n). Then g₁(P)=y^n. **The next call reverses it** because

    B₁(y) = y^(n^F(y))
    g₁(y^n) = y^(n n^(y^n)).

The larger answer even exceeds F of the smaller to the fourth power. The same comparison works from any larger argument against a smaller one once the larger argument exceeds F of the smaller to the fourth power. At higher levels only the first calls at n and P need the preceding comparison. The following calls amplify it. Priming B gains a square already in its first call, hence more than an E at high levels.

Here is a precise way to propagate leads across different clocks. For rows with counts x, x² or F(x), starting arguments from x through x^(x²), and at most the displayed elementary power decorations, the first row lies between g₁ and ten iterations of g₁ for seeds n or P. This follows by expanding the initial power map, with at most a bounded tower of height ten even for the F clock. At level two two g₂ steps suffice for an upper bound. The first exceeds 10F(x)+20 and the squared start. The second supplies that many g₁ calls, enough to pay for the previous row at most F(x) times and all decorations. Inductively the same argument with two in place of ten gives

    gᵢ(x) ≤ hᵢ(x) ≤ gᵢ^[2](x)       (i≥2).

For paired calls with z>F(y)^4, the lower gᵢ(z) also beats F of the upper answer hᵢ(y) to the fourth power. Use at most 10F(y)+20 calls of gᵢ₋₁ starting at z instead of two whole gᵢ calls. At level one use the explicit formulas, with at most a fixed number of extra powers after the count. In particular when both calls use F clocks the larger argument need only be a square to produce this margin. For the comparison with K′ use the explicit first-level formulas with z>F(y)^4, then the same argument. These estimates concern the stated family without stored seeds.

There is a second reversal to guard against. G657 uses Yᵢ₊₁(x)=x^(x^(x·Yᵢ^\[x](x))) starting at P in the final consumer. In fact Y₁(P)>F(B′₁(n))^4. In base-n double logarithms the left side has a factor P^(n^P), whereas the right is of order P^P. The P calls now keep the lead. This proves the order G623,440,470,626,443,657 between the primed memory Tₙ and n repetitions of Sₙ in [note 39](39-diagonals.md). At the lower end the n² calls pay for the n+4 upper window of T′. At the upper end Sₙ(n) already exceeds P², so the second Sₙ call wins by the linear window against Yₙ(P).

## Other uses of the window

Write z=h^\[x](x). For linear clocks the updates used here include

| Name | Next value |
|---|---|
| g | z |
| A | z^x |
| D | x^z |
| U | x^(z^x) |
| W | x^(x^z) |
| Y | x^(x^(xz)) |
| L | h^\[x](n) |
| J | h^\[x](F(x)) |
| V | x^(h^\[x](F(x))) |

Seeds default to n in x^n. Double primes use n^s. An explicit identity seed uses x. The window in [notes 39](39-diagonals.md) and [45](45-reset.md) extends unchanged to these linear updates. At level one each costs between one and ten E steps, counting from x. At subsequent levels the argument x^(x²) in G654 still fits under the square root of the first gᵢ₋₁ step for i≥3. All the finite decorations cost at most one extra gᵢ₋₁ step there. Thus at levels i≥2 a square advantage in the argument leaves ten gᵢ₋₁ calls to spare. We use this on the second and subsequent paired calls after a first comparison at n.

* For the common start x, substituting z=x^(u^x) at the first level orders g, A, g′, A′, g″, D, U, D′, W, Y. For example x n^x<P^x, and x^(n^x) outgrows (n^s)^x uniformly from n. The gaps are at least squares. Where the larger entry has a weaker final decoration, pair at least two inner calls and absorb the decoration in the surplus. At level two the same argument follows directly from the displayed first-level powers with the larger argument squared. The reset L′ also exceeds A at n, since n^(P^n)>n^(nP)². This gives G384,613 before L′, G430,413,627,444 between g′ and E(W), and G653 above E(W). Here E and scalar nth powers on final answers are as in the table of consumers.
* C154 probes the memory map T with K M then M. This gives Tₙ₋₁^\[n](n). The first Tₙ₋₁ call beats Yₙ₋₁(n) by its stored seed. The repeated calls even pay for the powers in G653. G529 instead starts those n calls at P, beating C154 by the window. Its identity-seeded update h^\[x](E(x)) loses to J with the same seed since E≤F, strictly above n. The same-start J rows with seeds n and P then give G619 and G437, below V′. G654 improves V′ in both initial row and start, still below T by the stored seed dₙ₋₂. That seed exceeds even the squared new start at n.
* At n repetitions the first comparison at n suffices, followed by the square bound. Between the old g and U repetitions come G345,327,359. Between U and T repetitions come G352,650 with their F start. Next G355,358 repeat K and B. Their advantage over T follows from the counts. Rₙ₊₁ in note 39 has an extra inner call, which gives an argument bigger than F(n)^4 before pairing the remaining n calls. G315,649 use s repetitions. They beat the n+4 upper window for R and fit below three calls of gₙ₊₁, hence below C47 by [note 59](59-multiplicity.md).
* At s levels G634,453,661,655,366,651 occur in that order. First increase the seed, then the count to x², then the start to F(x). Finally n applications of g or the decorated square-count family beat any one such call by the two-call bound. These levels are above the linear upper bound for the multiplicity families and below P. At P levels G460 is g′, below T by memory. G588 is K, between T and the old champion by the counts. **G375 beats the 33-bit winner**. It applies gₚ n times. The two-call bound covers even G656 from [note 71](71-seeds.md). G652 beats it pointwise at equal repetition count. Here ₚ denotes P.
* Low down, C153 and C165 with the final probes K M and I respectively followed by M yield E(Sₙ₋₁(n)) and E(Lₙ₋₁(n)). The former exceeds E(eₙ₋₁) by the stored-seed estimate in note 39, using eₙ₋₁=Sₙ₋₂²(eₙ₋₂). For G526,554,530 the first map is x^n and there are n−1 levels remaining. Their updates are z^n, x^(h^\[x](n)), h^\[x](x^n). At the next row and argument n the first two give n^(n·n^n) and n^(n^(n^n)), beating L₁. The reset in the second loses to the ordinary D row of old G255 after a second paired call. The last beats G255 by its P start and loses to dₙ₋₁ by the stored seed. For G513 the first map is E and the next update is h^\[x](n)^x. It beats S′ by the extra inner call available against the stored start, as in note 45, and loses pointwise to old G241 away from n. G544 has first map E then update E(z). At row two T(n+1) beats F^\[n](n)^n by the one-step head start and loses to E(F^\[n](n)). This puts it between identity-seeded A and D. All these comparisons propagate by the linear window, starting the window at the first expansive row.

Run `python3 records37.py` and `python3 -m unittest test_transport37` on goblin. The compiler and assembly are executable. These inequalities are hand arguments for the specified families, without a proof assistant or a decision procedure for arbitrary updates.
