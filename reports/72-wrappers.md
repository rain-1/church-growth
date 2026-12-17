# Reading the value through the wrapper

Take full β-normal forms without η, Church input M=Cₙ and maximum unshared size through input n. For a numerical answer Cₓ we compare the index x since it costs 5x+6 bits. The following rules derive **tail indices** from programs already proved numerical in [the 37-bit census](65-census37.md). G and C names refer to [the reducts](../results/37/bounds.csv). Write K a b=a, I x=x, Z=C₀, P=n^n, p=floor(n/2), s=n², d=floor(s/2), r=floor(P/2). Write E(y)=n^y, T(j)=E^j(n), F(y)=y^y, J(y)=n^(y²), and eᵢ=T^i(n). Powers of functions count iterations. We take n large below.

## Preserve exact answers through an abstract cycle

[The power interpreter](../power35.py) now optionally stores a short expression with each abstract number. At a multiplication or power, apply the operation to the expressions too. On overflow discard that expression. The congruence proof of [note 43](43-six.md) still applies because the unannotated component and the tests for zero and one are unchanged. A cycle must agree on the annotations too. Its exact retained expressions thus hold for **every** represented repetition count. In particular if an expression is lost in a discarded argument, the final answer can still be exact. The comparison of annotations is syntactic and can miss identities.

[tags37.py](../tags37.py) ran this test on the unclassified reducts. C42, C55 and C59 have zero tail, including the duplicated spellings. In G370 and G636 the answer is n except on multiples of three, where it is n^P. In G457 and G639 it is P with the same exception. Those four records coincide. The last n^P peak even two inputs old beats P, by taking logarithms. The test uses representatives from 5 or 8 with period 2 or 6. Bounded cases have a separate prefix check.

## Four operators, one two-step calculation

Start at K M. Each operator below takes a positive numeral to a constant, and a constant back to a numeral. We write a numerical index beside its representation. The first odd state is obtained directly.

| Operator on a | State at 2i, i≥1 | State at 2i+1 |
|---|---|---|
| a (K (a a)) | K F^i(n) | F^i(n) |
| M (a (K a)) | K n^(n^i) | n^(n^(i+1)) |
| a R with R b=b M | R to composition power eᵢ₋₁ | eᵢ |
| a (K (a M)) from **I** | T(i−1) | K T(i) |

The third row uses an appender in place of a constant. A numeral x gives R^x. Applying this to R produces R M followed by x−1 more M operands, hence T(x). For the last row putting a second a inside the wrapper gives J in place of E. Putting a second a outside the wrapper changes neither transition. These identities follow by applying Cₓ Cᵧ=C indexed by y^x and Cₓ(K b)=K b for positive x. K M as seed also results from M(K M).

Here are the consumers. An ordered pair lists the even and odd indices. The power notation in this table uses the conventions above.

| Cases | Indices |
|---|---|
| C63, C64, G421 | (F^p(n),0), (F^p(n),E(n·F^p(n))), (F^p(n),E(F^p(n))) |
| C65, C66, G422 | (a,0), (a,E(n b)), (a,E(b)), with a=n^(n^p), b=n^(n^(p+1)) |
| C62, G262, G420 | (T(eₚ₋₁−2),0), (E(eₚ),E(n eₚ)), (eₚ,E(eₚ)) |
| G334 | (T(n eₚ₋₁), E(eₚ^n)) |
| C67, C128, C160 | (0,T(p)), T(p), T(p) |
| G562 | (E(J^(p−1)(n)),J^p(n)) |
| G492, G493, G497 | G420, G421, G422 with d substituted for p |
| G501 | G422 with r substituted for p |
| C161 | T(d) |
| C155, C167 | (n,T(eₚ)), (n,T(p+2)) |
| G505, G506 | (n,E(F^(p+1)(n))), (n,E(b)) |

For example, C62 supplies Z to the third row. The first two M operands after Z give I and then M, leaving eₚ₋₁−2 appends. G334 instead repeats the appender n times. The last two lines start at M, advancing the first or third pattern by one step. For C167 start the last pattern at M, two steps after I. The constant probe in C155 discards its first operand. C167 uses I at the probe.

The old [shift lemma](55-shifts.md) and [list comparisons](61-list-clocks.md) apply directly. For the new cuts write m=n−1. At odd budgets F^p(m) is below T(p) because m·m^m is asymptotic to P/e, so the second step gives a power lead which propagates. At even budgets Tₘ(p−1) is also below T(p). Both still exceed every fixed-height power expression. In G562 the new even step after the previous odd step adds an E at a larger base, and the odd step improves E to J. In G335, G342 the shifted comparisons follow from Tₙ(j)>Tₘ(j)^m and F^j(n)>F^j(m)^m for j≥2. G336 has odd index E(E(n^(p+2))) and even index E(n^p). Its retained odd value at even n uses m^(p+1), between n^p and n^(p+1). C66 instead uses the inner quantity m^p with an additional factor m outside its first power, still below the n^p cut after taking logarithms. G501 retains the old odd branch since m^(floor(m^m/2)+1) exceeds r. The same comparison for G497 has m raised to a quadratic exponent against a quadratic. These branches lie strictly between the corresponding lower and upper entries of [the branch ledger](../results/records37/branches.csv). For G492 compare T^d(1)<T^d(n)<T^d(P). Each gap buys more than one final exponential. C62 with its shortened last tower remains above the squared-map start of branch 2041.000003 even at the previous input by the large first-round gap of note 61.

## Three more shortcuts

* With X₀=K M and Xᵢ₊₁ b=b (Xᵢ Xᵢ), the self-pair has index F^i(n) at level i. Indeed the next self-pair is Xᵢ₊₁ (Xᵢ Xᵢ). Thus G261, G419 and G491 give F^(n−1)(n)^P, F^(n−1)(n)^n and F^(s−1)(n)^n. G333 iterates the base F^(n−1)(n) from n for n powers, exactly row 707. G338 uses b (Xᵢ M) from I. Now Xᵢ M has index n^(n^i) and the last n powers have base n^(n^(n−1)). They agree with T(n+1) for the first two levels, then gain a factor n^(n−1) in the next exponent, well before the later decorations of row 2211.
* Xᵢ₊₁ b=Xᵢ (b M) from I just appends M once more. This gives T(s) for G339 and G568 and T(n) for G425. G6 reduces under f to M iterated through n self-pairs applied to f, giving F^n(n). G39, G202, G204 and G212 alternate M and K M before the final probe, giving (P,n). In G202 the operator is a ↦ λb.a (K a) b. On abstractions the expansion contracts by β. G203 uses K C₁ and gives (n,1).
* In C58 the first step takes Z to M. From a numeral a the next action appends K a repeatedly to M, a times. An even number of appends gives a, an odd number gives K a. From K a the next step gives a M. This yields (n,T(p)). G270 and G271 apply a positive numeral to Z. In G273 each pair of appender updates from a numeral gives another numeral by [note 61](61-list-clocks.md), and an unpaired appender supplied M also gives a positive numeral. Thus all three final Z probes give zero.

Run `python3 records37.py` on goblin for the tag proofs, the [hand ledger](../cuts37.py) and the delay calculation. These equations cover the specified seeds and probes. They do not supply an extraction algorithm for arbitrary higher-order maps.
