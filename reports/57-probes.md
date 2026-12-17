# Reading a whole hierarchy through one argument

Consider these 36-bit programs, from the [case ledger](../results/36/bounds.csv).

    G226   000101011000000110011101001100011010
    G244   000101011000000111100111000100011010

Both produce C indexed by **n^(n^n)** on all sufficiently large Church inputs. Both belong to record #101 of the [expanded atlas](56-stairs.md). Their internal functions differ. One only needs to observe a single argument. The other eventually ignores every argument.

Here and below M=Cₙ, I is identity, K a b=a and P=n^n. We count 5k+6 unshared bits for Cₖ after full β-normalization without η. The interpreter claims formulas from n≥8. Our eventual order uses their running maxima. The underlying [numericality proof](52-census36.md) covers the small inputs too.

## A proof rule for functions of functions

Suppose a program builds h₀,h₁,… by hᵢ₊₁=B hᵢ and asks for hₖ z. Introduce a fresh opaque H with a single reduction rule

    H z → Cᵥ

where v ranges over all integers at least eight. Suppose (B H) z reduces to C indexed by g(v), with g(v)≥8. If h₀ z reduces to C indexed by s≥8, then hₖ z reduces to C indexed by the kth iterate of g from s.

The proof is substitution and induction. Every use of the additional rule at stage i can be replaced by the actual reduction of hᵢ z. This also works with a fixed observed value in place of the variable if one update reproduces it. It makes no assertion about hᵢ on any other argument. A request to read an opaque H at another argument fails the test. Fresh symbols ensure that nested tests cannot conflate two hypotheses.

G226 has h₀=M (K M)=K M and B a b=b (a b). At z=M we obtain M (H M), hence g(v)=v^n. Starting at n, after j levels the answer is n raised to n^j. At j=n it is n^P. G176 makes the same observation at C indexed by P with a constant starting function. Its result is n raised to P^n, or n^(n^(n²)).

G244 starts from K M and updates a to K (M (a I)). Every stage is a constant abstraction. Strip this fixed binder, calculate the same scalar recurrence v ↦ v^n, and put the binder back. This argument works with any fixed number of unused binders. G214 starts with M and updates a to K (M (a a)). Its first update gives a constant of index n^(n²). A constant applied to itself just returns its payload. After n−1 more updates the payload has index n^(n^(n+1)). Iterating that constant on M returns the same payload. One initial exception in the *function* orbit has changed the top exponent by one.

## What the executable proof search does

[lift36.py](../lift36.py) interprets the β-reduct in the case ledger. It carries closures, identities, unused binders, large numerals, positive composition powers, suspended iterations and opaque observations. The equations follow from Cₐ Cᵦ = C indexed by b^a for positive a,b, and Cₐ g z = g iterated a times from z. Composition powers multiply their counts. A positive composition power of a constant abstraction or I reduces to the same abstraction or I.

For an iteration it tries a scalar invariant after peeling up to five steps. The lower bound calculation keeps only the information needed up to eight. A count with j steps peeled is used only if it still has at least one step. A repeated state proves a fixed point or a two-cycle by determinism. For two-cycles the interpreter retries each parity of n and computes the count parity by arithmetic, declining unknown parities. If no invariant is found it can leave the application suspended until an argument is supplied, then attempt the observation rule. Fuel exhaustion gives no claim.

Of the 332 programs originally lacking an expression, **179** placed programs use the direct induction search, **58** use its parity split and **33** use the earlier lemmas below. Three more exact expressions still need comparisons. These counts refer to programs. A single computation may employ several rules.

## The 33 cases inherited from earlier inductions

The labels below refer to [notes 51](51-depth.md), [52](52-census36.md) and [53](53-ceiling.md). The table in `lift36.lemma` uses the pinned case file. These are manually supplied proofs.

* C3,8,10,13 give zero. C1,9,14–16,19,22,26,31–33,37,45 give n by the cancellations there. C17 ends with M M and C65 returns the argument M M, giving P. G178 and G247 iterate a constant map a positive number of times, hence return n.
* C4 and C6 reduce to A (A M) with A x=x (x M). On a numeral of index y this returns index n^(y²). Apply twice from n. In C20 the n² supplied arguments first discharge n constant binders. C44 uses one extra argument to make those binders. Both leave n²−n applications of y ↦ n^y from n, branch 1329.
* C28 has X₀=K M and Xᵢ₊₁ b=b (Xᵢ M). The value at M updates by y ↦ y^n from n. Supplying I at stage n reads the value at M one stage earlier. This gives n^(n^(n−1)).
* C50 precomposes M with n self-applications. The first turns K M into M. With F(y)=y^y the other n−1 give y=F^(n−1)(n). The last two applications have index n^(y^n). In C51 appending n copies of K M to M (K M) toggles between K M and M. The final M gives indices n,P on even,odd inputs. In C62 the map b ↦ b (K b) toggles M and K M before applying M to the result and supplying M again. This gives n^P,n. In C64 the value at M starts at P, then alternates K M and M beginning with K M. The final M gives P,n.
* C54–56 use constructors with bodies b (a a) b, a (b a) b and b a a b, starting with I. Consider the rank grammar of note 51 generated from I alone. It is closed under application by that proof. Every such object fixes every positive numeral M. Indeed I does, and for a lower-rank a, the expression a a stays in the grammar with rank that of a. In the three bodies at b=M, the operators acting on the final M are respectively a power of a a, the result of applying a to a power of a, and the result of applying a power of a to a. For clarity, to justify the last two without assuming anything about the rank of these results, restrict the grammar to the three indicated constructors. At positive rank all results with a given right operand are powers of its original constructor with the same captures by note 53. Thus the operators are powers of a or its underlying constructor, which fixes M by the induction hypothesis. At rank zero only I occurs. Positive powers preserve this property. Hence the answers are exactly n.

## Comparing large orbits

The [edge file](../results/records36/edges.csv) uses bare old branch numbers, expressions, and expanded keys prefixed with #. The latter are **branch keys**, distinct from record IDs. The [placement code](../place36.py) proposes order using short symbolic prefixes. It requires a proof on both sides of each insertion and each internal adjacency, or an equality. It retains unknowns when a gap contains an untested reference. The fixed cuts in notes 56–58 supplement these tests.

One particularly efficient equality test works even when neither trajectory is simply the other trajectory with a shifted clock. For Aₚ(x)=x^(x^p), p positive and fixed during the loop,

    (Aₚ(x))^p = F(x^p).

Transform both sides of a comparison. Match seeds after consuming any extra initial steps, then compare the **reciprocal** powers. In the gap between branches 609 and 610 the new program repeats Aₚ from P for n−1 steps with p=P. Branch 610 repeats Aₙ from n for n steps. Both transformed results equal F^(n+1)(n), since P^P=F²(n). Taking the Pth root gives strictly less than taking the nth root. The lower comparison against 609 is a direct change of variable in [the orbit prover](33-towers.md).

For cut 467 the adjacent relations put the four insertions in increasing order up to iteration of y ↦ n^(y³) from 1 for n steps. The first step gives n. Its opponent, branch 468, iterates y ↦ 2^y from n. After one step 2^n>n⁴ eventually. A lead z>y⁴ persists against the cubic step since z>4y³ log₂ n for y≥n sufficiently large. So the binary tower wins with precisely that spare step.

[phase36.py](../phase36.py) also finds cuts by searching on both sides of an inconclusive comparison. Each accepted phase insertion has two successful [height or prefix bounds](48-restarts.md). For consecutive fixed steps use the height sum there. For frozen blocks in these edges, count the first inner step at the actual restart seed. It either reaches x or above at height zero (a power such as x^n), or contributes its positive height. Thereafter y≥x. Substitution of n and y for the frozen x bounds the step, and the checker requires equal resulting heights. This rejects the problematic frozen exponents of note 48. A zero-height entry folds into the next step, and a final power by x folds into the preceding one. The costs are below the reserve of note 48. Separately the concatenation test adds clocks for successive identical updates, or multiplies them for repeated blocks with neither a reset nor a varying parameter.

## Restarting after a tie

[feedback36.py](../feedback36.py) covers the linear and quadratic clocks of [note 47](47-feedback.md). The first block is itself an ordinary orbit. For linear clocks a strict lead is at least a factor n since all outputs are powers of n. A block at x has between x−3 and 40x base-n tower levels up to the bounds in note 47. This upper bound allows five-leaf product and power trees, since a seed or a step fits under five more powers from the larger argument. A factor n pays for the difference. The quadratic band starts above the linear band by the first heights n²+O(1) against O(n). For clocks nx and x², if the winner uses the shorter clock, the program checks that even the **fourth power** of the loser loses. This suffices to pay for the difference on every restart.

On a first-block tie, use a common state x larger than every fixed-height power in n. Two quadratic clocks differing by the factor x/n separate at once. For the same clock, align bounded offsets before the [second reserve test](40-races.md). For example a clock x−1 contributes six steps where x contributes seven, leaving x−7 on each side. At equal inner heights a lead beyond the double reserve with D=x^12 pays for all future updates and the final decoration. In these edges the steps are bounded by one or two base-n powers of y raised to a cost at most 10x². The finishing operations are at most a power by x or one further exponentiation with base at most x. Even if the smaller prefix y still depends only on n, a lead z>y^D pays for this cost since y^D exceeds D times y^(10x²) for y≥n. For two powers apply the same inequality again. Equality by identical updates or direct comparison of final powers needs no such estimate.

A trap is counting loop iterations when one body performs two powers. G63 uses x−1 double frozen powers from x^x. This is exactly 2x−1 powers from x, branch 2135. G38 uses a block of x powers from n followed by x−1 more, all with base n. Their first outputs agree. On restart the larger base and seed of G63 win. The test suite checks the identity and the distinction.

Run `python3 -m unittest test_records36` on goblin to reconstruct the edges and placements. The cost arguments above concern the checked inventory. The syntax and short trial evaluations by themselves would not justify extrapolating to arbitrary recurrences.
