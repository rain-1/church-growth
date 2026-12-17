# A 33-bit program that builds its own hierarchy

Consider full β-normalization without η on Church inputs M=Cₙ. Restrict to closed programs through 34 bits that return some Cₖ on **every** input. A larger k means a larger output, of 5k+6 unshared BLC bits. Our claim is about strict eventual inequality. No cutoff for small inputs is implied.

The unique eventual winner in this class is

    010001101000000101010110101101010
    (λx.x x) (λt a.a a t a a).

Here is a way to appreciate the jump. Even the **slowest** of the 17 programs studied below eventually beats every primitive recursive function of n. The [previous leader](36-loops.md) is primitive recursive. Two other programs reach the winner's recursion depth, and one of them builds lists of lists.

This result uses the [strict census](35-carriers.md), the [old ordering](38-order.md) and coverage of the [remaining programs](../results/order34/resolutions.csv). The latter are accounted for by [nested loops](40-races.md) and [finite arithmetic and lists](41-finish.md). For the maximum alone, it suffices that their expressions are primitive recursive. In particular none of the close calls about the relative order of two fixed loop nests affects this maximum.

## The compiler

Fix n large, P=n^n. Superscripts on functions mean iteration, including a zero-fold identity. All families below start with h₀(x)=x^u for seed u equal to n or P. Write h′ for the P seed and use n by default. The base is the action of Cᵤ on Cₓ. Cₓ acting on a map instead composes it x times. A map here takes numerals of index at least two to the same class.

Let B t a = a a t a a. Evaluate twice, first with t abstract and then with t=B. In the first evaluation a=Cₓ. The subterm a a supplies x^x, so the next map is

    Bᵢ₊₁(x) = x ^ (Bᵢ iterated x^x times from x).

In the second evaluation a=M. Now a a supplies P and (a a) B M constructs the map at level P. The remaining M evaluates it at n. Thus **the answer is C indexed by Bₚ(n)**. Both inductions are finite. Each new map preserves the class, and the computation normalizes by β-conversion. The census handles zero and one separately.

[diagonals.py](../diagonals.py) interprets application trees with symbolic indices, maps and map constructors. It requires both evaluations to succeed. For example it discovers that the two different bodies t (a t a) a and a t (t a) a both apply t exactly x+1 times. Their seeds also coincide because B composed with its nth power agrees with that power composed with B. The following table lists the update **at the next level**, with h the current level and F(x)=x^x.

| Family | Body | Update |
|---|---|---|
| G | a t a | h^x(x) |
| U | a (a t a) a | x^((h^x(x))^x) |
| V | a t (a a) a | x^(h^x(F(x))) |
| W | a t a a a | x^(x^(h^x(x))) |
| R | either body above | x^(h^(x+1)(x)) |
| B | a a t a a | x^(h^F(x)(x)) |

For explicitly iterated constructors the four contexts are hₙ iterated n times from n, h′ₙ(n), n^hₙ(n) and hₚ(n). They follow by consuming the remaining arguments. We use P as the subscript denoted by ₚ.

## Two families with memory

Let X₀=Cᵤ and Xᵢ₊₁ b = b Xᵢ Xᵢ. Denote the action of Xᵢ by Tᵢ and the index of Xᵢ Xᵢ by dᵢ. Put d₋₁=u. Then

    dᵢ = Tᵢ(dᵢ₋₁)
    Tᵢ₊₁(x) = Tᵢ^x(dᵢ₋₁).

Indeed Xᵢ₊₁ Cₓ applies Xᵢ to itself once, then acts x−1 times on the result. For the self-pair expand Xᵢ₊₁ Xᵢ₊₁ to Xᵢ Xᵢ Xᵢ Xᵢ, which is Xᵢ₊₁ applied to the numeral of index dᵢ. The base self-pair has index u^u. An entire nested list is now summarized by a map and one integer.

For Y₀=Cᵤ and Yᵢ₊₁ b = Yᵢ (b Yᵢ), let Sᵢ be its action and eᵢ the index of Yᵢ Yᵢ. Then

    e₀ = u^u,   S₁(x) = u^(ux)
    eᵢ₊₁ = Sᵢ(Sᵢ(eᵢ))
    Sᵢ₊₂(x) = Sᵢ(Sᵢ₊₁^(x−1)(Sᵢ(eᵢ))).

Indeed Yᵢ₊₁ Yᵢ reduces to Yᵢ (Yᵢ Yᵢ). For the last line expand twice to Yᵢ ((Cₓ Yᵢ₊₁) Yᵢ). The first of the x applications gives exactly the pair just computed. This refines [the closure proof](37-stacks.md).

## Ordered results

Here D numbers label the derivation cases in [the ledger](../results/order34/resolutions.csv). Read **downwards from fastest**. The only equality is in the two-spelling row.

| Cases | Index |
|---|---|
| D51 | Bₚ(n) |
| D97 | Tₚ(n) |
| D37 | Gₚ(n) |
| D113, D114 | Rₙ₊₁(n) |
| D63 | Tₙ^n(n) |
| D49 | Uₙ^n(n) |
| D10 | Gₙ^n(n) |
| D60 | Sₙ^n(n) |
| D77 | T′ₙ(n) |
| D107 | n^Tₙ(n) |
| D50 | V′ₙ(n) |
| D52 | n^Wₙ(n) |
| D21 | G′ₙ(n) |
| D45 | n^Gₙ(n) |
| D76 | S′ₙ(n) |
| D106 | n^Sₙ(n) |

## A uniform comparison proof

Here are details because the level itself tends to infinity. All estimates hold for sufficiently large n **uniformly in the level**. Include G, U, V, W, R, S, T with either seed in a set of families. Omit B for now. Write g=G with seed n. Arguments are integers at least n. These functions are increasing and expansive there by their recurrences (for T and S use the increasing iteration count). At levels one and higher each exceeds n^x for large n. The g functions also increase with level.

**Window lemma.** For each family h in the set and i≥3,

    gᵢ₋₁^(x−4)(n)  <  hᵢ(x)  <  gᵢ₋₁^(x+4)(x).

The following consequence also holds at i=2. For any two families h,k, if z≥y² then

    hᵢ(z) > gᵢ₋₁^10(kᵢ(y)).                                  (*)

For i≥3 this follows from the window since gᵢ₋₁(y)>y² and a trajectory from n reaches y within y steps. At i=2 count base-n tower steps. Each first-level operation on w≥n is between n^w and ten steps of w ↦ n^w, by substitution in the displayed recurrences (even P≤n^w). The seeds in level two are bounded by ten such steps from x, and final decorations cost at most ten. Thus the upper bound including ten more g₁ steps is at most 10y+130 steps from y. The lower bound is at least z−1 steps from n. This proves (*) at two.

For clarity, here is the simultaneous induction proving the window. The extra seeds dᵢ₋₂, Sᵢ₋₂(eᵢ₋₂) at level i are smaller than the square root of gᵢ₋₁(n). In fact, at each j≥1,

    dⱼ, eⱼ, Sⱼ(eⱼ) < gⱼ^8(n).

At j=1 these terms have bounded tower height, but the constant matters. From u≤P, e₀=d₀≤T₃ where Tₖ here denotes k base-n powers from n. The maps S₁(w)=u^(uw) and T₁(w)=u^(u^w) cost at most three and four powers respectively for w≥P. Thus the bound follows since g₁ adds at least two powers and eight applications suffice. For the induction step dⱼ₋₁ and eⱼ₋₁ are below gⱼ(n) by the previous bound. Also eⱼ=Sⱼ₋₁²(eⱼ₋₁) is below gⱼ(n) for j≥3 by two uses of (*) at j−1, starting with gⱼ₋₁^10(n) above eⱼ₋₁ squared. For j=2 use the bounded-height formulas for e₁ and S₁. Now (*) at j bounds Tⱼ(dⱼ₋₁) and Sⱼ(eⱼ) by gⱼ³(n). This auxiliary argument uses (*) only through j.

To prove the window at i, use (*) through i−1 and the auxiliary bounds through i−2. For the upper comparison start gᵢ₋₁ at x. One step beats the square of every possible initial argument, including F(x) and the extra seeds. Pair at most x+1 applications of hᵢ₋₁ with gᵢ₋₁ steps. By (*) a square lead persists. The final decorations cost at most one further gᵢ₋₁ step. For S this uses Sᵢ₋₂(w)<gᵢ₋₁(w) for w≥n, by the preceding window at i−2 or the tower bounds at levels one and two. For the lower comparison the first hᵢ₋₁ step exceeds n². Pair the remaining at least x−2 steps with gᵢ₋₁ starting at n. This closes the induction.

In particular for large i a single hᵢ(n) beats every fixed number of applications of gᵢ₋₁ at n. The diagonal even escapes all primitive recursive functions. To see this, any fixed primitive recursive definition on arguments at most x, x≥n, is bounded by a fixed row gⱼ(x). Basic functions fit at level zero. Composition costs at most two applications of the larger row. Primitive recursion costs at most x+1 applications including the base case, absorbed by two more levels. This induction is uniform in the external parameter n. Apply the window to Sₙ(n).

## Spending the lead

* Tᵢ(n) beats Gᵢ(n) and Uᵢ(n) by a square for large i. Its inner iteration starts at dᵢ₋₂, already above n². Pair the x=n steps with (*) at i−1. The last margin of ten applications of gᵢ₋₂ absorbs even the final power decorations of U. The same argument beats V′ᵢ(n) since dᵢ₋₂>P². A square lead between level-i values persists through further paired applications by (*). Also U dominates G pointwise from level one by induction.
* Rₙ₊₁(n) gets n+1 inner steps. Its first Rₙ(n) exceeds n², then (*) suffices against n steps of Tₙ. Gₚ(n) beats Rₙ₊₁(n) by the window and monotonicity in level.
* S′ᵢ(x)<Gᵢ(x) for i≥3. The first Gᵢ₋₁ step beats the square of S′ᵢ₋₂(e′ᵢ₋₂). Pair x−1 more steps by (*). The remaining S′ᵢ₋₂ decoration fits inside the final ten gᵢ₋₂ steps. More explicitly S′ⱼ(w)<gⱼ(w²) by (*), and gⱼ(w²)<gⱼ²(w). For j=1 use the explicit formula. The same proof works with seed n. Consequently Sₙ^n(n)<Gₙ^n(n), while two Sₙ steps already exceed T′ₙ(n) by the window or (*) applied at n².
* Increasing the seed to P increases all the maps and stored integers by induction. For T and S the primed extra seed eventually exceeds the square of the unprimed one. Indeed d′₀>d₀², e′₀>e₀² and the first-level primed maps carry a square lead to a square lead by their formulas. At level zero raising a larger argument to P also preserves it. Continue with (*) at every higher level in the recurrences for d and e. Thus (*) on the last paired inner step gives T′ᵢ(n)>n^Tᵢ(n) and S′ᵢ(n)>n^Sᵢ(n) for large i. For S, absorb the unprimed postcomposition as in the preceding bullet.
* G′₁(x)=x^(P^x)>G₁(x)². The square lead persists at level two by the explicit first-level formula, then at every higher level by (*), giving G′ᵢ(n)>n^Gᵢ(n). Already W₁(x)=x^(x^(x^(n^x))) exceeds G′₁(x), and the pointwise inequality propagates. V′ᵢ(n) starts its paired iteration at P>n² against Wᵢ(n) starting at n. Again (*) leaves room for both power decorations and another n-power.

Finally compare T with B directly, at **the very same level**. For seed n prove Tᵢ(x)≤Bᵢ(x) and dᵢ₋₁≤Bᵢ(n). Both assertions start at zero. Then dᵢ≤Bᵢ²(n)<Bᵢ₊₁(n) and

    Tᵢ₊₁(x) ≤ Bᵢ^x(Bᵢ(n)) ≤ Bᵢ^(x+1)(x) < Bᵢ₊₁(x).

One extra iteration pays for the whole stored list. The winner has x^x iterations available.

## Reproduction and scope

On goblin run `python3 finish34.py` and `python3 -m unittest discover` with assertions enabled. The code extracts the maps, checks the census join and applies the mathematical order above. The uniform inequalities are hand proofs, without proof-assistant verification. The result concerns always-numerical programs. An arbitrary normal form, a cofinite numerical domain or the pointwise champion at a specific input is a separate question.
