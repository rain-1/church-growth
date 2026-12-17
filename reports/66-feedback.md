# When the answer chooses the next hierarchy

**The 33-bit champion has fallen.** Even the [37-bit tree clock](42-tree-clocks.md) that beats it at every input from two onward loses eventually to each of these three programs. They are the top three, in this order, among closed programs of at most 37 BLC bits that return a Church numeral on every Church input.

| Rank | Program | Constructor T |
|---:|---|---|
| 1 | `0100011001101000000101011011001101010` | V t a = a t (a a) a |
| 2 | `0100011001101000000101100101101101010` | U t a = a (a t a) a |
| 3 | `0100011001101000000101010110110101010` | W t a = a t a a a |

Each program is **(λb.b (b b)) T**. Application associates left. We take full β-normal forms without η and compare the greatest unshared output size on inputs 0 through n, eventually. The size of Cᵧ is 5y+6, so we can use its index.

## Where the four bits went

The old program used λb.b b with a different constructor. Adding one application and one variable costs four bits. The inner b b still builds a diagonal function. The extra b takes that entire diagonal as an argument and iterates it. **The result of each round becomes the level of the next hierarchy.**

Here is the exact calculation. Write f^[k](y) for k applications of f starting at y. Fix an input x≥2 and define rows h₀(y)=y^u for parameter u. Construct each next row from the preceding h by the middle column. Let D be the numerical action of T T, given by the last column.

| T | Next h at y | D(x), using the indicated seed u |
|---|---|---|
| V | y^(h^[y](y^y)) | hₓ(x) with u=x^x |
| U | y^((h^[y](y))^y) | hₓ^[x](x) with u=x |
| W | y^(y^(h^[y](y))) | x^hₓ(x) with u=x |

When t is a numerical map, a=Cᵧ iterates t exactly y times. Applying a numeral to Cᵧ raises y to that numeral's index. This gives the middle column. Substitute T itself for t. Now a T constructs x levels of maps on the seed supplied next, giving the last column. All these operations normalize by induction on the level and the finite iteration count. The two small inputs are verified directly in the [census](65-census37.md).

Finally substitute T T for t, using the middle column **one more time**. Put P=n^n. The answers on input n≥2 are

    V    n ^ (D_V^[n](P))
    U    n ^ ((D_U^[n](n)) ^ n)
    W    n ^ (n ^ (D_W^[n](n))).

The outer power of n in V matters. Each row is increasing in its argument and nondecreasing in the seed, and consecutive rows strictly increase on arguments ≥2. Thus each formula eventually sets a record at every input.

## A uniform ruler

Take A₀(y)=y² and Aᵢ₊₁(y)=Aᵢ^[y](y). These rows increase in both coordinates for y≥2. For any fixed primitive recursive expression on inputs ≤y, some **fixed** A row bounds its value for sufficiently large y. The induction uses a larger row for composition and two extra rows for primitive recursion with at most y+1 calls including the base. A constant number of extra steps at a fixed row can always be paid by another level.

For large x we have, uniformly for all three diagonals,

    Aₓ(x) ≤ D(x) ≤ A_{2x+5}(x).

For the lower estimate every base row dominates squaring and every update dominates y repetitions of its predecessor from y. For the upper estimate work on y≥x. The seed is ≤x^x, so y^u≤A₂(y). If h≤Aᵣ, r≥2, the starting value y^y fits in one step. Every power decoration involves at most two stored values and is bounded by one further step on their maximum, since A₁(z)=z^(2^z). Thus a successor costs at most y+4 steps of Aᵣ, hence fits in Aᵣ₊₂. The remaining diagonal evaluation fits in the stated bound.

This proves that **two rounds** from n already beat A_{p(n)}(n) for every primitive recursive p. The first reaches z≥Aₙ(n), eventually greater than p(n). The second is at least A_z(z). This is the key distinction from a tower with a very large, precomputed level.

## Sorting the three

V begins at P, while U and W begin at n. If y≥x², even the weakest lower estimate A_y(y) beats A_{2x+5}(x) by more than a square, uniformly for large x. In fact it beats A₁ applied three times to that upper bound, by spending two spare levels. This margin persists and absorbs the final powers. V wins.

U and W start together. With common seed u=x write Uᵢ,Wᵢ for the corresponding rows. For sufficiently large x and all y≥x,

    Wᵢ(y) ≤ Uᵢ^[2](y).

The base case is immediate. At the next level put z=Uᵢ₊₁(y) and v=Uᵢ^[2y](y). The induction bounds Wᵢ₊₁(y) by y^(y^v). We have z>4y. The z iterations of Uᵢ starting at z pass v within 2y steps.

For i≥1, Uᵢ(w)≥w^w for w≥x by its recurrence. One step after v exceeds y^v. For i=0 compare explicit formulas. Then v=y^(x^(2y)), z=y^(y^(y x^y)), and U₀^[z](z)=z^(x^z)>y^v since z>x^(2y) logₓ y for large y uniformly in 2≤x≤y. This proves the induction also at the bottom.

Consequently D_W(x)≤x^(Uₓ^[2](x)). For large x, D_U(x) has x applications of Uₓ, enough for this bound and two more powers with base at most x. Thus U moves ahead on the first round and retains the margin on every round by monotonicity. Its final answer exceeds W's despite W's extra exponent.

## An infinite comparison procedure

Replace V by V_Q t a = a t Q(a) a for any nonempty application tree on a. Let q(x) be its numerical index. The same derivation starts the outer iteration at q(n), the diagonal at seed q(x), and the next-row inner iteration at q(y). At zero the answer is Q(C₀) C₀, so the implication test of [note 42](42-tree-clocks.md) applies. At one all such trees return C₁ and the result reduces to C₁. An accepting tree has at least two leaves and q(x)≥x^x.

If q>s eventually, the recurrences for q dominate those for s by induction on the level, on the common tail. The strictly larger starting seed gives strict eventual dominance. Equal clocks on a tail give equal answers there. [compare_feedback](../growth37.py) uses the hereditary power comparator on these trees and the two inequalities above for U and W. It declines trees that fail at zero. Thus the podium calculation yields an automatic rule for arbitrarily large programs.

## Why no fourth program can catch them

For all remaining numerical programs through 37 bits the index on the tail fits under A_{p(n)}(n) for some primitive recursive p. We only need an upper bound. Such a bound transfers to running records by replacing p with its prefix maximum and absorbing finitely many early outputs.

[Note 53](53-ceiling.md) gives this through 36. The g rows there start at y^n≤A₁(y) for y≥n and add one iteration level per row. The old champion's P updates also cost only a constant number of additional levels each. For the new tier, [growth37.py](../growth37.py) extracts a profile or ordinary numerical expression when possible. These use fixed nests of arithmetic, residue tests and bounded iteration, hence are primitive recursive as in note 53. The [bounds ledger](../results/37/bounds.csv) covers **all 1,162 exceptions**.

* The 391 first-pass numerals, 106 observations, nine closed identities, four pair orbits, nine lift cases and 60 residue cases require only fixed nests of arithmetic loops. In the finite abstractions, restore a separate integer for every hidden index or power count in a shape. A cycle has a fixed tuple of slots at its entry and a finite derivation for one pass. It can be evaluated by ordinary iteration on those tuples, with a finite tag for the phase. Positive words likewise admit primitive recursive coding by lists.
* The remaining C rows use [notes 64](64-phases.md) and [65](65-census37.md). The reductions and fixed probes use fixed numerical loops. For C185, evaluation of U(N) on a map at argument b invokes the old map once at N b and supplies b on return. Store the b's and unwind after a bounded loop. The seed M (B b) b uses n groups of index(b) such calls, also ordinary loops. The rank arguments including the three right-depth rows, pair-map induction, memory and lists use a bounded number of extra levels per induction stage as in note 53. Ranks or list depths here are at most P+1. For a pair of ranks there are only quadratically many induction stages. The memory and pair proofs have at most n² updates. In C156 pair off copies at one depth in a bounded loop using the lower-depth routine. These give primitive recursive level bounds even when the values being passed around are much larger.
* Two large-clock carrier rows use n^(n²) updates of a numerical map, each a fixed number of loops over the preceding map. The tree clock of note 42 uses the same level count. All three fit by the same estimate.
* That leaves **455** carrier proofs. The three feedback programs and two large-clock rows account for five. The other **450** pass a new restriction of [the carrier interpreter](../carrier.py). Here is why that matters.

A carrier H may hold an *arbitrary changing numerical map*. The integer-slot argument alone would be invalid for that case. Give an H slot a level r, meaning that evaluating the map on any numerical argument up to the running bound z costs at most Aᵣ(z), with z at least n and all captured integer data. Raise r to cover any other stored maps. A finite derivation has an additive level cost independent of r. Arithmetic costs at most a fixed number of levels. A sequence of calls or a bounded loop over integer states adds a fixed number more. Forming a map by a derivation with an arbitrary numerical argument gives the same bound on its future evaluation. Composing a fixed H a numerical number of times needs one further loop.

An iteration **replacing** an H slot can add this cost afresh at every step. In limited mode the checker allows such an invariant or a cycle containing H only when its counter has a certified bound P^d, d≤12. It labels the input n, recognizes n^n, and adds degrees in products, dropping the label on overflow or an unsupported operation. The input label is distinct from degree one. A large unlabelled loop may still update numerical data or run through shapes with no H at the cycle boundary. Its fixed external maps do not change. By structural induction on the finite derivation, the additive cost is bounded by a primitive recursive function of n alone. In the changing-map case multiply the bound for one update by the certified counter bound. The rule applies recursively to nested updates. It specifically fails on all three new leaders.

## How much of the atlas is placed?

Of 2,358,137 new programs, **2,354,743** already have a [record ID from the 36-bit edition](../results/37/growth.csv.gz). Match identical unbounded profile vectors or index expressions, or [identical forward reducts](../results/37/equal.csv). For bounded constant tails evaluate inputs 0–7 separately. [285 early peaks](../results/37/exceptions.csv) permanently change the record. The one zero-tail shortcut λn f.(n (λa.n (λb.a b)) n) I gives I under f for every positive input by numeral closure, and also at zero. The two enormous constants are C33–34.

The [3,394 blank IDs](../results/37/frontier.csv) comprise 118 profiles, 2,464 expressions and 812 other cases. They include the three leaders, since the earlier atlas has no ID for them. This is a placement frontier, not a list of distinct new laws. The full order below the podium remains open. Reproduce with the commands in [the census](65-census37.md). These are mathematical arguments with executable coverage checks, without formal verification.
