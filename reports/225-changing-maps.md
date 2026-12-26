# Finding a clock in a changing function

The surprising case at 38 bits was **G629**, `00010101011010000111000010110110101010`. Count how many times a new function composition gets repeated. A factor of n inside that count puts it strictly between the programs in seventh and eighth place in the [37-bit atlas](75-atlas37.md). Its position is proved relative to the old programs. Some new ones still lack comparisons.

We use the [strict census at 38 bits](83-census38.md). For every input M = Cₙ starting at zero, take the full β-normal form without η. A Church output Cₓ costs 5x+6 bits unshared. We compare maxima through budget n for all sufficiently large n. G and C labels below refer to [38-bit reducts](../results/38/bounds.csv) unless marked otherwise. Mathematical proofs and checked computations here have no proof-assistant verification.

Of the [5,849 growth holdouts](../results/38/frontier.csv), 1,270 had neither an ordinary expression nor a profile. This note addresses those 1,270.

| What we extracted | Programs |
|---|---:|
| Previous induction, cycle, observation, identity or transport rule | 717 |
| Same interpreter after η-contraction | 27 |
| Hand reductions from [note 83](83-census38.md) | 121 |
| Composition counters | 217 |
| Counters behind a binder or a reversal, or using a parity invariant | 24 |
| Self-application invariant | 7 |
| Additional hand reductions below | 30 |
| Recursive map equation, primitive recursive | 34 |
| Recursive map equation, exceeds every primitive recursive function | 26 |
| Outside these rules | 67 |

The first seven lines give **1,143** first-order expressions or bounded peaks. For the next 60 we have exact equations of higher type. Among them twelve programs get nine placements by the arguments below. Extracting a recurrence and comparing it to every neighbor are separate problems. See the [full ledger](../results/38/higher.csv) and [map equations](../results/38/higher-maps.csv).

## The repeated diagonal

Put E(x)=n^x, F(x)=x^x, P=n^n, s=n². Bracketed powers count iterations. Use x≥n and sufficiently large n throughout the comparisons. The [map compiler](../higher38maps.py) obtains the following for G629.

    h₀(x) = x^n
    hᵢ₊₁ = (x ↦ hᵢ^[x](x))^[n]
    output = h_P(n)

Indeed the program is M M applied to the update a ↦ M (λb.b a b), the initial map M and the final argument M. An index x in the role of b repeats the preceding map x times from x. The M around that entire abstraction is the crucial multiplicity n.

Write g₀(x)=x^n, gᵢ₊₁(x)=gᵢ^\[x](x). Then

    d₁ = g₁
    dᵢ₊₁(x) = dᵢ^[nx](x)
    hᵢ = dᵢ^[n]   for i≥1.

This just multiplies counts of adjacent powers of the same map. It exposes a **middle clock**, strictly more than x and less than F(x). Compare the [old G652](71-seeds.md), whose H₀=g₀ and Hᵢ₊₁(x)=x^(u^x) with u=Hᵢ^\[F(x)](x). Induction gives gᵢ(x)<dᵢ(x)<Hᵢ(x) for i≥2. The final count n agrees on all three sides. Thus the old G375 loses and the old G652 wins. The old 33-bit winner is below G375 by [note 74](74-windows.md).

### How the compiler knows what it has

The input, numbers, maps on numbers and powers of those maps have different roles. A number Cᵤ applied to Cᵥ gives index v^u on this positive domain. Applied to a map h it gives its u-fold power. In a map body, the argument b has index x, the old map a has formal numerical action h, and M has index n. Application of a map to a numeral inserts a call to h. Unsupported combinations fail. The compiler recognizes both λa b.body and λa.N (λb.body) with a fixed numeral N. The latter adds a `copies` field. Composed outer iterators multiply the `levels` field. An initial numeral Cᵤ acts by x^u, while a one-argument abstraction is interpreted on index x. Finally the consumer is interpreted with the entire map loop bound to the finished h. Substitution and induction on the iteration count prove the generated equations. They assert the action only on the numerical arguments used.

Here is the automatic separation of the two kinds of growth.

* **Fixed counts.** Every call to the preceding map in an update has a repetition count independent of both x and h. All such counts, the outer depth and the extra copies have fixed arithmetic definitions in n. Expand the equations as arithmetic expression trees. The number of old-map copies to substitute in a row is bounded by the fixed syntax size times the product of the counts plus a constant. Each substitution replaces a finite tree by a tree whose size is bounded by a product of the two sizes. Consequently tree construction is primitive recursive by recursion over the rows and their fixed counts. Evaluation is bounded by iterating z ↦ z^z from a sufficiently large input bound once per arithmetic node. The fixed final consumer can include loops with computed repetition counts since the finished map is now uniformly primitive recursive.
* **A half diagonal suffices.** Put B₀(x)=x² and Bᵢ₊₁(x)=Bᵢ^\[floor(x/2)](x). Suppose the old map is at least Bᵢ on all x≥n. A call to it at least x times starting anywhere at least n reaches x in the first ceil(x/2) steps, then has floor(x/2) steps remaining. This proves a lower bound Bᵢ₊₁(x), even for updates which reset to n. Products and powers of positive indices preserve the lower bound. On this domain a power with one argument ≥x and both ≥n is at least x². The function `growth` checks these inequalities structurally. It requires the initial row or the first update of an identity or constant seed to clear x², and each next update to clear the half diagonal. Copies preserve the bound. Final consumers include at least one call to h from an argument ≥n.
* Two B levels give at least a full diagonal over the old level. In two consecutive applications of Bᵢ₊₁ from x there are at least floor(x/2)+floor(x²/2) calls to Bᵢ. Thus B₂ᵢ dominates Aᵢ where A₀(x)=x² and Aᵢ₊₁(x)=Aᵢ^\[x](x). Every fixed primitive recursive function is eventually bounded by a fixed A level. The initial arithmetic functions fit at level zero on large arguments, composition takes boundedly many calls to a common row, and primitive recursion from arguments bounded by x takes at most x+1 calls including initialization. Two additional levels cover that. The number of successful B upgrades tends to infinity here, proving the claimed eventual strict inequality. This is a sufficient test.

## Nine insertions among the old diagonals

These are strict cuts against the old keys in [branches.csv](../results/records37/branches.csv). The functions displayed at each cut increase on the tail, so finite prefixes eventually cease to affect the running maximum.

| Lower key | New programs, in increasing order | Upper key |
|---:|---|---:|
| 22210000000000 | G553, G823 | 22210000000001 |
| 22210000000002 | G947 | 22220000000000 |
| 22220000000000 | G1021 = G1029, G1028 = G1036 | 22220000000001 |
| 22220000000002 | G979, G1030 | 22220000110000 |
| 22220000110012 | G1023 = G1034 | 22230000000000 |
| 22260000000003 | G629 | 22260000000004 |

### Why three pairs coincide

Define the following maps, with row zero x^n except for V₀(x)=x^P. In each formula h is the preceding row of that same family.

| Family | Next row at x | Output |
|---|---|---|
| W | x^(x^h^\[x+1](x)) | E(Wₙ₊₁(n)) in G1021 and G1029 |
| V | x^h^\[x+1](F(x)) | Vₙ₊₁(n) in G1028 and G1036 |
| U | x^h^\[x²+1](x) | U at level s+1 on n in G1023 and G1034 |
| D | x^((h^\[x+1](x))^x) | Dₙ₊₁^\[n](n) in G1030 |

Read the powers as right-associated. In each pair the first program puts an entire row into the starting map. The second program puts the extra row in the consumer. For U the first seed from the ledger is

    x^((x^n)^((n^x)^x)) = x^(x^(n^(x²+1))) = U₁(x).

The other seeds follow by the same law for powers of powers. In W, (x^n)^(n^x)=x^(n^(x+1)). In V, ((x^x)^P)^(P^x)=F(x)^(P^(x+1)). In D the seed is x^(((x^n)^(n^x))^x). Each consumer follows by substituting x=n in the update. Three more exact equalities among the unplaced maps are G507=G530, G692=G769 and G951=G960. They simply move the extra h call from before a block of x copies to after it.

### A bound used at several cuts

Each of W,V,U,D lies between gᵢ and gᵢ^\[2] at i≥2. We use the same upper bound for two old families J and Y with seed x^n. Their updates are x^(z^(x²)) with z=h^\[x](x) and x^(z^x) with z=h^\[x²](x), respectively, for the old G649 and G651 in the [37-bit map table](../results/records37/maps.csv).

The lower comparisons follow from the counts and the initial rows. For the upper comparisons the first row costs fewer than 20 applications of g₁. Indeed a row-zero call to power k from y is y^(u^k) with u=n or P. Substitute in the displayed formulas. The resulting trees have depth below 20 and each sum, product or power on inputs bounded by z≥n fits below g₁(z)=z^(n^z). If a row costs at most 20 applications of gᵢ, its successor costs at most 20(x²+1)+6 applications of gᵢ from x, including its initial F and final powers. This fits below gᵢ₊₁^\[2](x) because the second block alone has gᵢ₊₁(x) calls. All estimates are uniform in i.

### Checking the remaining five gaps

1. **G553 and G823.** Their indices are E(dₙ^\[n](n)) and d′ₙ^\[n](n), with d′₁(x)=x^(P^x) and the same subsequent nx clock. By the [window lemma](39-diagonals.md), Tᵢ(x) for the old memory family is below gᵢ₋₁^\[x+4](x) for i≥3. This loses to dᵢ, so n repeated T calls lose. Also d′₁ exceeds the square of d₁ and that margin persists pointwise by induction. For i≥2, d′ᵢ(y²)>E(dᵢ(y)) since the larger count ny² pays for ny inner calls and one spare, worth at least E. Apply this at the last of n calls to cover G553's terminal E. Finally K₀(x)=x^n, Kᵢ₊₁(x)=Kᵢ^\[x²](x) is the old G355 family. K₁(x)=x^(n^(x²))≥d′₁(x), strictly for x>n. The clock x² is at least nx and after the first inner call the argument exceeds n. Thus Kₙ^\[n](n) wins.
2. **G947.** Let b₀=g₀ and bᵢ₊₁(x)=bᵢ^\[bᵢ(x)](x). The answer is bₙ^\[n](n). In old G358 the analogous clock is F(x). Its first row fits below b₁^\[2](x), since b₁(x)^n>F(x). As b₁(x)>2F(x), the next b row wins and induction preserves the advantage. Conversely bᵢ≤gᵢ^\[2] by induction. A successor costs at most 2gᵢ^\[2](x) calls to gᵢ, covered by gᵢ₊₁^\[2](x). For z≥gₙ₋₁^\[3](y), gₙ(z) exceeds gₙ₋₁^\[3](bₙ(y)), since z>2gₙ₋₁^\[2](y)+3. One initial gₙ call at n buys this margin, then n paired calls preserve it. Hence gₙ₊₁(n) already beats the new program. The old Rₙ₊₁(n), whose update is x^h^\[x+1](x), is larger still.
3. **W and V.** The extra power in W beats R pointwise. Also Vᵢ(F(y))>F^\[3](Wᵢ(y)) for i≥2. Indeed the lower comparison with gᵢ(F(y)) gives F(y) calls to gᵢ₋₁, against the bound 20(y²+1)+6 above and three extra F calls. Starting at F(x) versus x, pair the x+1 inner calls. If the W side ends at u then the V side exceeds F^\[3](u), more than x^(x^u). Hence Vᵢ₊₁(x)>E(Wᵢ₊₁(x)). Finally Vₙ₊₁(n) costs at most 2(n+1)+2 calls to gₙ, using the two-call bound on Vₙ, so loses to old G315 with n² calls.
4. **G979 and D.** G979 gives dₙ^\[s](n). For i≥3, Jᵢ(x) costs at most 2x+3 calls to gᵢ₋₁ by its linear inner count. Thus dᵢ beats it, including at the s repetitions used in old G649. On the other hand dᵢ≤gᵢ^\[2] because 2nx calls fit into two successive gᵢ blocks at a successor step. Two gₙ₊₁ calls at n beat 2s calls to gₙ, giving D's lower comparison. For the upper, Dₙ₊₁^\[n](n)≤gₙ₊₁^\[2n](n)<gₙ₊₃(n), far below the [C47 lower bound](59-multiplicity.md) at level 2n−4.
5. **U.** Old G651 takes n calls to Y at level s. At most 2n calls to g at level s suffice. At level s+1, U takes s+1 calls to its row s from n before its final power, and that row dominates g at level s. The upper bound g at level s+1 applied twice loses to [the reset L](45-reset.md) at level P. For example Lᵢ₊₁(x)=Lᵢ^\[x](n) gives the half-diagonal lower bound above with B₀ replaced by g₀, hence L_P≥g at level floor(P/2).

## A compiler for composition counts

The [earlier interpreter](../lift36.py) looks for an invariant on a changing **number**. The [new interpreter](../higher38cycle.py) also tracks a changing exponent of an arbitrary **fixed function**. For a strict program we may simplify by βη while computing the index. The β-normal answer is independently known to be a Church numeral. Distinct numerals have distinct βη-normal forms, including C₁ which contracts to I. Thus the index is unambiguous. This argument would not establish strict numericality from an η-reduced calculation.

The interpreter evaluates closures in a de Bruijn environment. It recognizes I, constant maps K a, positive numerals and composition powers. A number on a number gives a power of indices. A number on a composition power multiplies the count. Composing a positive number of copies of I or of a constant leaves that map. The extended mode also recognizes R a = λb.b a. In a requested iteration of k copies of h from a seed, it tries the following rules.

1. Unroll at most four entry steps to find a suitable state. An exact repetition permits skipping a whole cycle when the remaining count is known modulo the period. Equality includes captured environments and arithmetic expressions, ignoring unused variables.
2. Seek a state S(v) containing a numeral v or v copies of a fixed map, optionally under a fixed stack of K and R. Put a fresh symbolic index v≥8 into that slot. For p in 1,2,3 compute h^\[p](S(v)). Accept a return S(w(v)) only if **all** other data match exactly, including the code and captures of any powered function. The new index must stay ≥8. If using a known parity of v during the calculation, also require w to preserve it. Fresh variables are local to the corresponding numerical iteration.
3. Suppose j entry steps were used and the initial slot is a. Require k−j≥p. Write r=(k−j) mod p, then return

       h^[r]( S(w^[(k−j−r)/p](a)) ).

   This is ordinary induction on the number of blocks. A division sign in the CSV is exact on its branch. The residue interpreter knows products and differences, positive powers modulo two and, modulo three, the base and exponent parity. For unsupported arithmetic it declines. Branches are listed from residue zero upwards, with period dividing twelve.

As an example the four [tower-pair cases](84-ceiling38.md) now follow by automatic two-step induction. The odd state contains a function repeated a large number of times, but at the even state a single varying numerical index suffices. Another example is G904. At an outer numerical argument x, the inner loop alternates K Cₓ and Cₓ starting from the former. It applies the result to Cₓ. An even x stays x, an odd x becomes x^x and stays odd. The parity side condition is essential for the outer induction. G496 instead needs n^n modulo three, hence the sixth residue class.

The [alias table](../higher38refs.py) records exact equalities with some [previous branch keys](../results/records37/branches.csv). Write T(j)=E^\[j](n), p=floor(n/2), d=floor(n²/2), r=floor(P/2). Each ratio chosen in `halves` denotes that floor **only** on the branch where its numerator is divisible by two. Starting a T or F loop at P moves the loop count up by one. Applying E to T(j) or F to F^\[j](n) also increases the corresponding count by one. The remaining substitutions use addition of exponents under multiplication and multiplication of exponents for powers of powers. In particular T(p) followed by p more E steps gives T(n) on even inputs, with one extra E needed on odd inputs. See [note 72](72-wrappers.md) for the d and r branches and [note 80](80-tails.md) for the active third-period peak. The two disputed old cases below are excluded as sources of aliases.

## Recording only a self-application

The [self-pair checker](../higher38pair.py) introduces a fresh opaque symbol X. The sole call it can answer is X X, represented by Cᵥ for fresh v≥8. Distinct opaque symbols keep distinct identities even if their self-pairs have equal indices. For the actual update Y=H X, try evaluating Y Y with this oracle. If the result has index w(v)≥8, induction determines every later self-pair. Find the first numerical self-pair of the real orbit at j≤2 and apply w exactly k−j−1 times. Finally construct H X again with the resulting pair as the answer to X X. Continue evaluating the consumer under the same restriction. This final reconstruction matters because the end result need not itself be a self-pair.

For C283, X₀=I and Y b=(X X) b M. Then X₁ b=b M and X₁ X₁ has index P. Given the self-pair v, Y acts by Jᵥ(z)=n^(z^v). Its self-application is Cᵥ Y M, so the recurrence for the self-pair is

    v ↦ Jᵥ^[v](n).

After n−2 updates from P the answer is Jᵥ(n). Proving this identity never requires knowing how an arbitrary X acts at n. The same checker recovers C160, C225, C271, C278, C279 and C325.

## Reading the hand cases

Here are the additional index calculations behind the `note 225` rows. All clocks refer to large positive n unless otherwise stated.

* G10 and G11 under the f binder reach (M M) f. In the first the old map is ignored. In the second the intermediate constant K ((M M) f) is preserved. C31 iterates X ↦ K (M (X f)) from M. The exponent of f multiplies by n at each update. G219 and G220 each construct composition on one side by M and apply that operation n times from M. All three give n^(n+1). C2 first appends M to K C₀, passing through C₀, I and M. The last M on the resulting word multiplies T(n−3) by n.
* C196 and C197 use H a b=a (M b) and H a b=M (a b) respectively. H^\[n] H M in the first case reduces to H (M^\[n] M), giving n·n^P as a composition count. In the second it is M^\[n](H M), where H M has index n², giving n^(2P).
* G30 ignores the input, so one full spine evaluation suffices. For G398 put Z=C₀, B a b=a (b a Z), W=B B. Then W Z=B Z=Z, so B W M=W (M W Z)=Z. Both answers are zero on every input.
* In G478 and G669 the last update on M has the form M (K M) a=M. In G691, G694 and G699 the initial numerical action is constant n. Each update iterates it a positive number of times on a numerical argument, preserving that action. G650 additionally appends M, so the constant evolves by E. G780 instead takes the nth power of the constant at each update, giving n^P. C247 starts at K M with Y b=b X (X X). For d the self-pair index, Y Y=(C_d C_d) C_d is numerical, and Y on a numeral iterates the old constant action from C_d. Thus the constant remains n.
* In G512, G605, G718 and G955, Y b=X b b from K. The first map is identity. Each further step raises the argument's index to the old answer. For an input index z and clock k this gives k−1 powers of base z from z. Use (clock, argument) equal to (n,n), (P,n), (n,P), (n,z) respectively. G512 adds one last E and G955 repeats the resulting map n times from n.
* G711, G772 and G778 each compose two copies of the old map with one E starting at I. Thus the count of E starts at zero and takes c ↦ 2c+1. G826 and G831 instead compose n copies of the old map with one E **inside** each copy, giving c ↦ n(c+1). G750 starts with h₀(x)=n and updates by hᵢ₊₁(x)=hᵢ(x^n)^x. Writing hᵢ(x)=n^(x^a) gives a ↦ na+1 from zero.
* In C269 the map precomposes with b ↦ b M repeatedly, starting at M. K M consumes the first M, the next n−1 give T(n−1), then the original M takes an nth power and the last argument M applies E. In G568 the states at positive times cycle through K³ I, K² I, K I, I. The clock n² is zero or one modulo four. The last two operands M give P on even inputs and zero on odd inputs.

For the `note 83` rows the reduct identities are in [the strict census](83-census38.md), with the case-to-index table in `indices83`. A few counts are worth spelling out.

* C24–26 add two occurrences of f per update starting at I. In C27 and C28 the update repeats a word with one extra f exactly n times, so c ↦ n(c+1) from zero. C38 yields C₁ by reversal cancellation.
* In C88, C118, C119, C265 and C320 each numerical self-application after the first numeral is reached contributes one F. A self-application on a positive reversal stack over K M, or on K M itself, gives M, using one update before the numerical loop. C91, C211 and C275 precompose by self-application from identity action. C248 and C250 square the value of a constant by self-application. C245 takes the nth power of F^\[n−1](n).
* In C121 and C272 the first M appended to K M removes its binder, then every further M contributes E. C266 starts appending K M to itself. In C329 and C332 append K M to a numeral instead. Each pair of appends returns M. A final M on M gives P, a final M on K M returns M. C329 has one additional M before that final application, giving E(P) on even inputs.
* For every all-constant output tuple we compute the actual pre-threshold indices with [dag38](../dag38.py) or the [spine evaluator](../records.py). The threshold is two for the cited hand identities in these bounded cases, eight for symbolic extraction. G92, G94, G95, G326 and G684 have a single peak of one at input one despite an eventual zero. The CSV stores the **maximum** in such rows, accompanied by the prefix.

## Old claims the new calculation changed

**37-bit G506**, `0001010101100001110011000110100011010`, rank 17661356, [old frontier row 3205](../results/records37/resolutions.csv), has the same tail as the 36-bit G304. Write

    X₀=M,    Xᵢ₊₁=M (Xᵢ (K Xᵢ)),    answer = Xₙ (K M) M.

If Xᵢ is a positive numeral Cₓ, the next state is K Cₓ. One more step gives M Cₓ with index x^n. Thus X₂ₚ has index n^(n^p) and X₂ₚ₊₁ is its constant wrapper. The even answer is n, the odd answer n^(n^(n^p)). The older table in [note 72](72-wrappers.md) advanced p once too far. Replacing K M by I gives the G304 consumer with the same answers. The odd peaks dominate the intervening linear values eventually, so G506 moves from old record 259 to 258. The other six programs with these two old labels retain their records. No 38-bit source inherited either label in the original [growth stream](../results/38/growth.csv.gz).

The same audit exposed **37-bit G562**, `0001010110000110000110011101110001010`. Its operand is λb.b (a M), a reversal. The old wrapper law does not apply. If the current state is Cₓ then the next state appends x copies of the numeral indexed by n^x. On numerical input y one such append acts by Jₓ(y)=n^(xy). In two steps the numerical state therefore goes to

    Jₓ^[x−1]((Jₓ^[x](n))^(n^x)).

Indeed the outer appender receives the reversal of its own answer at M. Its first append invokes that reversal, giving the inner power displayed above. The remaining x−1 appends give the outer iteration. Starting from I the first pair gives n^(n²). See [report 226](226-records38.md) for the revised placement.

## Reproduction and limits

With the committed 37- and 38-bit files present, run

    python3 higher38.py
    python3 -m unittest test_higher38

The tests rederive both CSVs, exercise parity and self-pair side conditions, replay the two previous counterexamples and compare small word and wrapper values against direct evaluators. The nine placement arguments above are mathematical proofs, separate from the equation extraction. A failed extraction leaves an open growth question. The analysis assumes the existing strict-numeral results and says nothing about a partially numerical program.
