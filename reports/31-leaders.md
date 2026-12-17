# The ten fastest numerical programs through 32 bits

Take every closed BLC program of length at most 32 that gives a Church numeral Cₖ = λf x.fᵏ x in full β-normal form on **every** Church input, starting at zero. No η rule. Compare output indices by eventual strict inequality. Since Cₖ costs 5k+6 unshared bits, this is also the order by output size in this class. Only the program counts toward 32 bits.

**Result.** There are 283,278 such programs. Each of the first ten positions is occupied by a unique syntax tree. Each beats every program below it at all sufficiently large inputs. The [exact BLC strings and expressions](../results/32/leaders.csv) are short enough to inspect individually.

Write F(x)=x^x, G(x)=F iterated x times on x, R(x)=x^(x²), L(x)=x^(x^x). In this table superscripts on functions denote iteration. Start at n and repeat the indicated operation the stated number of times.

| Rank | Bits | Repetitions | Operation on x |
|---:|---:|---:|---|
| 1 | 32 | n^n | G(x) |
| 2 | 32 | n² | G(x) |
| 3 | 32 | n | F iterated x^x times on x |
| 4 | 32 | n | F iterated x² times on x |
| 5 | 32 | n | L iterated x times on x |
| 6 | 32 | n | F(G(x)) |
| 7 | 32 | n | x raised to G(x) |
| 8 | 32 | n | R iterated x times on x |
| 9 | 32 | n | G(x) raised to x |
| 10 | 28 | n | G(x) |

The champion is `00010101101000010110000110101010`. With D x=x x and B x=x D x, it is λn.(n n) B n. On positive input n, n n supplies n^n and B implements G. At zero the program gives B C₀ = C₀. Rank two is λn.n (n B) n. The two tie at input two. Rank ten is λn.n B n, the champion through 31 bits.

## Why the order is strict

All operators here are increasing for integer x ≥ 2. Pointwise strict separation for all sufficiently large x therefore survives n iterations from a sufficiently large seed.

* The first two compare by n^n > n². A step of rank three is less than two steps of G because G(x)>x^x and the second G starts higher. Hence n steps of rank three lose to n² steps of G. Ranks three and four compare by their counts.
* L(x)<F(F(x)), so x steps of L lose to x² steps of F. To see why two L steps beat three F steps, put u=L(x). Then F(F(x))=u^x and F applied once more gives u^(x u^x). But L(u)=u^(u^u), which wins for large x. Since L ≥ F, x steps of L beat x+1 steps of F. This separates ranks five and six.
* F(G(x)) > x^G(x). Put Yₖ=R iterated k times on x and Xₖ=F iterated k times on x. Inductively Yₖ ≤ Xₖ₊₁^(1/4) for x ≥ 4. The base uses x ≤ (x^x)^(1/4). The step follows from y² log y ≤ sqrt(z) log(z)/4 when y ≤ z^(1/4). Applying the same inequality to Yₓ₋₁ yields log Yₓ ≤ sqrt(G(x)) log(G(x))/4 < G(x) log x eventually. This proves seven beats eight.
* With z=Xₓ₋₁ we have Yₓ ≥ z^(z²) > z^(xz) = G(x)^x, since R ≥ F and z>x. Rank nine plainly beats ten.

## Why nothing else can enter the top ten

[leaders.py](../leaders.py) partitions every other numerical program into four groups.

| Programs | Reason for falling below rank ten |
|---:|---|
| 280,993 | Ordered size laws strictly below 5 Gⁿ(n)+6 |
| 2,224 | A constant number of applications of G suffices as an upper bound |
| 11 | Direct comparison of a nested loop with G |
| 40 | Structural arithmetic schemas |

The first group uses [the eventual order](24-strata.md), recomputed at 32 bits. The last two laws in this ordering are 5 Gⁿ(n)+6 and 5 Gⁿ(n)+8. The first has one member. The second returns a wrapped value and fails the numerical test. Every earlier law is strictly below both, as the last two blocks are singletons.

**The constant bound.** Consider [an extracted index expression](29-indices.md) with all its free inputs bounded by X, where X ≥ n is large. An arithmetic circuit with no iteration is bounded by a constant number c of successive F applications to X. Induct on its syntax, using a single F step to absorb an addition, product or power of two arguments at most z for large z. Truncated lower estimates are unnecessary for this upper bound.

Suppose a loop has an iteration-free body and its seed and count are bounded by Y, itself obtained by applying G a constant number of times to X. All outer parameters are at most Y. The body can be run at most Y times, so the answer is bounded by F iterated cY times on Y. Two G steps suffice since G(Y) eventually exceeds cY. This works even if the count itself is the result of another loop. Arithmetic combining such results costs at most one additional G. This is the degree-zero certificate in [bounds.py](../bounds.py). Each expression has a fixed bound and there are finitely many expressions. All lose to n G steps eventually.

**The eleven loops.** Each starts at n and runs n outer steps. At current x ≥ n, the inner loop starts at x or n, runs x, n or n−1 steps and replaces y by y^y, x^y or n^y. Its result is at most G(x). For fixed base at most x, compare each step with F on the corresponding reference iterate, which is at least x. The only way to attain the full reference for x>n is to start at x, use x steps and update by F itself. That case is rank ten. Even if the first step ties, at the next reference input G(n)>n there is strict separation. Monotonicity of G preserves it.

**The forty schemas.** The [individual reductions](29-indices.md) give fixed arithmetic, at most a linear number of F or tower steps with fixed base n, or the following nested cases. At current x ≥ n, iterating F at most x−1 times from x or n loses to G(x). A tower of height x with base at most x also loses, since it uses at most x−1 power steps from the base. For the lists, H(x) is a tower of height x²+x−1, smaller than G(G(x)) for large x. Thus floor((n−1)/2) H steps followed by one step bounded by G lose to n G steps. In the other list rule, starting from 1, each tower of height m+1 at base n is bounded by G applied to max(n,m). Including the last conversion costs at most floor(n/2)+1 G steps. The remaining formulas with O(n) F steps and fixed arithmetic are covered by the constant-bound argument.

## Location and limitations

In the [Ackermann convention of note 26](26-ackermann.md), all ten eventually exceed row 5 and lie below row 6. For the upper bound, G(x) < A₄(A₄(x)) eventually. Therefore the winner is bounded by 2 n^n applications of A₄ from n, hence by A₅(3 n^n). Since A₆(n−1) eventually exceeds 3 n^n+1, A₆(n) wins with room for the output-size conversion. The programs all have fixed recursion structure.

Run `python3 leaders.py` and `python3 -m unittest test_census32` on goblin after [building the census](32-census.md). The code checks coverage and membership of the symbolic families. The inequalities above are mathematical proofs requiring review. This result does not order every pair of numerical recurrences, claim a pointwise winner at small inputs, or settle the unrestricted maximum over arbitrary normal forms.
