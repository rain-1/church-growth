# Fourth place by forgetting the argument

The fastest new program at exactly 35 bits among those returning a Church numeral on every input is

    00010101011010000001011011011101010
    λn.n n (λa b.b a n) n n.

It is fourth through 35 bits. The 33-bit [winner](39-diagonals.md) remains unique. Our order compares the unshared sizes of full β-normal forms, without η, by strict inequality on all sufficiently large inputs. Since Cₖ costs 5k+6 bits, we can compare indices.

There is a one-variable difference between third and fourth place. In third place the body is b a b. In fourth place it is b a n. Both build n^n levels. What does that last variable buy?

## A compiler for the next level

Write M=Cₙ, P=n^n, F(x)=x^x. For positive indices Cᵤ Cₓ gives index x^u. A map h takes numerals to numerals and we describe it by its action on indices. Cₓ applied to that map repeats it x times. In b a n with b=Cₓ and a representing h the result has index h^x(n). Here and below a superscript on a function counts iterations.

So the program returns C indexed by Lₚ(n), where

    L₀(x) = x^n
    Lᵢ₊₁(x) = Lᵢ^x(n).

The application n n supplies P. It iterates the map constructor from M, and the last M asks for the answer at n. In third place Gᵢ₊₁(x)=Gᵢ^x(x) from the same level zero. For x>n the reset loses already at level one. At x=n the first levels agree, but at level two the second internal step acts on a value greater than n. Strict monotonicity propagates the loss forever.

[models35.py](../models35.py) finds a binary abstraction, interprets its application tree at an arbitrary level with a free input parameter, then reads the clock, seed and final consumer. It handles one-step calls, powers of maps and extra applications. For h₀(x)=x^u the following are the seven new cases beyond primitive recursion. A prime means u=P, plain L has u=n and A,C,D use u=1, the identity seed. All formulas hold for n≥8. The census handles normalization at smaller inputs independently.

| Case | Next level from h | Final index | Strictly between, slower first |
|---|---|---|---|
| M74 | (h^x(x))^x | Aₙ(n) | S′ₙ(n) and Dₙ(n) |
| M87 | x^(h^x(x)) | Dₙ(n) | Aₙ(n) and n^Lₙ(n) |
| M111 | h^x(n) | n^Lₙ(n) | Dₙ(n) and n^Gₙ(n) |
| M61 | h^x(n) | L′ₙ(n) | n^Gₙ(n) and G′ₙ(n) |
| M80 | h^x(F(x)) | Cₙ(n) | n^Wₙ(n) and V′ₙ(n) |
| M42 | h^x(n) | Lₙ^n(n) | Sₙ^n(n) and Gₙ^n(n) |
| M99 | h^x(n) | Lₚ(n) | Rₙ₊₁(n) and Gₚ(n) |

Letters in the bounding columns refer to [the earlier hierarchy](39-diagonals.md#ordered-results). The C family inside the table is a map hierarchy. Elsewhere C used for a Church numeral denotes a lambda term.

## Paying for a reset

Here is the comparison proof, using the [uniform window lemma](39-diagonals.md#a-uniform-comparison-proof). Write g=G with seed n. All estimates are for sufficiently large n, uniformly over the stated levels, on arguments at least n.

The same window and square-lead implication hold with L, L′, A, C and D added. Indeed their first levels are n^(u^x) for L and F(x) for the other three. Each costs between one and ten base-n exponentiations from x. At level two the seeds n, x, F(x) cost at most two powers from x, with a lower start at n. Each performs x calls, and either final decoration costs at most two more powers. This gives exactly the level-two estimates used in that lemma. In the inductive step a single gᵢ₋₁(x) beats every starting value squared. For the lower bound one call from even the smallest seed n beats n². Pair the remaining calls and allow one last step for the decoration, as in the lemma. In particular for i≥2 and z≥y²,

    hᵢ(z) > gᵢ₋₁^10(kᵢ(y))

for any two members h,k of this enlarged set. We use this inequality to keep a square lead through equally many steps, including when the two sides use different functions. The ten spare calls on the last step absorb any displayed final power at argument n.

* A₁=D₁=F. At every later level D beats A pointwise because x^y>y^x for y>x≥3. At n, Aᵢ beats S′ᵢ and Lᵢ beats Sᵢ by a square for large i. Their first inner call at n beats the square of the stored S seed. Indeed that seed is below gᵢ₋₂^8(n) by note 39, while the window gives more than n−4 calls at that level. Now pair n−1 calls and absorb the final S decoration as in note 39. Further paired calls preserve the square lead, proving the lower bound for M42.
* L₂(n) is a tower of 2n base-n powers from n. D₂(n)=n raised to Fⁿ(n) costs at most n+2. In fact a single tower step of head start preserves a square lead against F since y²>2y logₙ y for large y. Propagate the square lead of L at n to each next level. Pair the first calls at n by induction, then the remaining calls by the square-lead implication. This leaves room for D's final n-power. The upper bounds against G, G′ with the same seed follow from the reset argument above.
* L′₁(x)=n^(P^x)>G₁(x)²=x^(2 n^x) uniformly for x≥n, since (P/n)^x>2 logₙ x. At level two pair first-level calls at n, preserving a square lead by monotonicity and this inequality. Continue at higher levels by the square-lead implication after the first call. Its final margin exceeds another n-power.
* Cᵢ(n) starts its internal calls at P against Wᵢ(n) at n. That square lead absorbs the two W decorations and the extra n-power. V′ beats C pointwise from level one because it uses the same inner starting argument F(x), a larger base map and an additional final power.
* At level P the lower window for L exceeds the upper window for R at level n+1 by monotonicity in the level of g. For example gₙ₊₁²(n)>gₙ^(n+4)(n), and P−1 exceeds n+2. This completes the fourth-place comparison.

## Why the open comparisons cannot change the lead

[The census and residual formulas](46-order35.md) exhaust the possibilities. In particular all ordinary arithmetic expressions use finite syntax and primitive recursion. There is a subtler test for a generated sequence of maps. If each update has just one call h(q(x)) surrounded by ordinary arithmetic, unwind the arguments down to level zero and then replay the decorations in reverse. The argument at depth j is obtained by j applications of q, so it can be recomputed during replay. Both loops are primitive recursive, even with an external clock P. A fixed number of additional loops around the result remains primitive recursive. A repeated call to h starting at the identity can also collapse when the identity is invariant.

All remaining cases outside this note and the previous 16 diagonal laws are covered by those reductions or explicit primitive recursive recurrences. The slowest old diagonal already exceeds every primitive recursive function by note 39. Thus **24 programs in 23 distinct laws** form a fully ordered top segment. The top four are Bₚ(n), Tₚ(n), Gₚ(n), Lₚ(n) in descending order. The unplaced cases cannot enter it.

Run the [replay](46-order35.md#replay) on goblin. The compiler checks the recurrences and the ledger checks their placement. The uniform inequalities are mathematical arguments, without proof-assistant verification. This result concerns the strict numerical census. It says nothing about a maximum among arbitrary normal forms or programs allowed finitely many failures.
