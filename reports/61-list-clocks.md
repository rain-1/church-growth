# When a numeral becomes a list

Rows here are one-based data rows in the [131-program ledger](../results/final36/resolutions.csv). Give each program the Church input M=Cₙ and take the full β-normal form without η. We compare indices since Cₓ costs 5x+6 bits. All formulas in this note are for large n. The [strict census](52-census36.md) covers the finite prefix. All unbounded increasing tails eventually absorb any finite prefix.

Let E(y)=n^y, F(y)=y^y, P=n^n, T(j)=E^j(n), U(x,j,z) denote j powers of base x from z. Function superscripts denote iteration. Write p=floor(n/2), K x y=x, I x=x, Z=C₀, R a b=b a.

## A compiler for two steps at a time

Consider the update on a given by applying a to a final operand l times, right nested. Here l is any fixed positive integer. The final operand is either R a or R M. The clock can be any positive power of n expressed by stacking n-iterators. [cert36.lists](../cert36.py) reads this syntax and derives the following recurrence. The emitted [formulas](../results/final36/certificates.csv) cover twelve rows including two with l=2.

From Cₓ the next state is a list W that appends k=x^l copies of a numeral X to its argument. This follows by multiplying the repetition count by x at each application. For a moving operand X=Cₓ. For a fixed operand X=M.

* In the moving case W (R W) gives X W followed by k−1 copies of X. The first of those remaining operands lets X W run W x times from X. The rest supply k−2 powers. Each of the l−1 further applications of W contributes k more. The two-step update is **U(x,(x+l)x^l−2,x)**.
* In the fixed case W applied l times to R M gives a string of lk+1 copies of M, with index **T(l x^l)**. This also works from I interpreted as the repetition count one since I (R M)=R M.
* K M and M (K M) consume one update to give M. After that, divide the remaining clock by two. The quotient counts complete rounds and the remainder selects a numeral or a list. A last argument Cᵧ returns y^x or U(index(X),k,y). With Z the respective answers are zero and U(index(X),k−2,index(X)), since Z X=I. Iterating the result n times on M gives n^(x^n) or a list of length nk applied to M. Supplying I then M gives n or E(U(index(X),k−1,index(X))). With K M then M replace that last seed by n.

For l=1 write H(x)=U(x,x²+x−2,x), for l=2 write H3(x)=U(x,x³+2x²−2,x). These are the two moving maps. Put

    u=H^(p−1)(n), v=H(u), c=H3^(p−1)(n), e=T^p(n), q=T^p(1)
    b=(x ↦ T(2x²))^p(1), h=H^(floor(n²/2)−1)(n), q2=T^floor(n²/2)(1).

Read the following table as raw indices. In particular the odd branch in row 125 is T(e), one base-n power below branch 2053 in the [earlier dictionary](../results/records36/branches.csv).

| Row | Even | Odd |
|---|---|---|
| 79 | U(u,u−2,u) | 0 |
| 80 | U(u,u,P) | P^v |
| 87 | U(u,nu,n) | n^(v^n) |
| 89 | n^(q^n) | T(nq) |
| 94 | U(u,u,n) | n^v |
| 95 | n^q | T(q) |
| 103 | U(c,c²,n) | n^H3(c) |
| 107 | U(h,h,n) | n^H(h) |
| 108 | n | n^U(v,v−1,n) |
| 116 | n^b | T(b²) |
| 121 | n^q2 | T(q2) |
| 125 | n | T(e) |

## Another list with a different action

For V(A) B=B (B A), let J=V(Cₓ). Its action on y is Zₓ(y)=x^(y²). In particular J J = J (J Cₓ) and J^s J has index Zₓ^(s+1)(x) for s≥1.

In row 114 repeatedly append V(M) to I. After the first append the state is J with x=n. A numeral y goes to J^y and then to Zₙ^(y+1)(n). Put z=(y ↦ Zₙ^(y+1)(n))^p(1). The final M gives n^z on even inputs and Zₙ^z(n) on odd ones.

In row 101 the update is A ↦ A (V(A)) from K M. One step gives M. From Cₓ one step gives W=J^x. Now set B=V(W). Then

    W B = J^(x−1) (B (B Cₓ))
    B Cₓ = Cₓ (Cₓ W) = J^(x³) = Y
    B Y = Y (Y W).

Here J W = W (W Cₓ) has index Zₓ^(2x)(x). The remaining x³−1 calls of J in Y W, then x³ in the outer Y, then x−1 in W B give D(x)=Zₓ^(2x³+3x−2)(x). Thus with d=D^(p−1)(n) the answers are Z_d^d(n) and n^D(d).

## Comparing the lists and their remembered peaks

Use the height argument of [note 55](55-shifts.md). Each ordinary list round with parameter x≥n has between x−2 and 6x³+6 base-n levels including the cost of reaching x. For the squared exponent Zₓ the same upper estimate follows by maintaining a fourth-power lead against y ↦ x^(y²), since y⁴ log n > 4 y² log x for y≥x. For an initial argument n below x, the first Zₓ step already reaches x. These estimates also allow a one-unit change of the external base by spending one extra level. A gap of many levels at the first round thus propagates, for example a lead above the tenth power pays for the other clock and the seed. Comparing a common number of rounds, start with

    P < T(2) < Zₙ²(n) < T(n) < H(n) < H3(n) < D(n) < T(P).

Each adjacent gap eventually exceeds every fixed power, also with either input n or n−1. For the H3 to D comparison use the actual heights. D has at least 2n³+2n powers of base n and H3 only n³+2n². This gives q < b < z < e < v < H3(c) < D(d) < T(q), with the same margins for large p. Use the previous round's inequalities too. For example c dominates u to every fixed power, so U(c,c²,n) beats n^(n^v), and d similarly lets Z_d^d(n) beat n^H3(c). Both lose to their own odd branches. Between n^H^p(P) and n^T(e) come T(b²), Zₙ^z(n), T(e), in that order. Here b beats H^(p−1)(P) by starting at T(2) instead of P and proceeding with at least as many levels as H for large arguments. Similarly T(nq) falls between n^T(q) and n^H^p(P). At the longer clock, the four branches of 107 and 121 in row order are between 2183 and 2183.1 by the spare rounds argument of [note 58](58-clocks.md). Within one base compare the heights and seeds directly.

For clarity about the direction of time, the preceding inequalities with mixed inputs refer to *different* families with large first-step gaps. For a single family on n versus m=n−1 use monotonicity and then the first growing height difference. Even the fixed map T starting at 1 gives n^n against m^m, a ratio asymptotic to en. At the next step the height difference exceeds any fixed constant and thereafter the larger state wins by every fixed power. This works also for T(2x²) and the squared map, using the larger base already on their first two powers.

All pairs in the table and rows 101 and 114 increase on the tail **except 79, 108 and 125**. For a transition from odd to even the half-count increases by one. The previous odd terminal list or decoration is then overtaken by the larger input's corresponding round or terminal list. In 89 even the factor m in the previous height m q' loses to the new height q at the matching preceding round. In 116 and 114 the even round uses at least the preceding odd height on a larger base. For 107 and 121 the half-count increases by many rounds on every step. In 79 retain the even branch on odd budgets. In 108 and 125 retain the odd branch on even budgets. In detail, primes below evaluate at m.

* The previous 79 still beats 2045 because u' exceeds T^(p−1)(n) by more than a fourth power at odd n. At even n current 79 beats the delayed 2055 since u dominates H^(p−1)(m) by that margin. Current 79 loses to 2046 because two extra powers from n overtake the seed u.
* The previous 108 lies between 2045 and the previous 2055 by the same height proof and the smaller seed n−1 in place of v'.
* The previous 125 gives Tₘ^p(m) at even n. It beats n^z by the first-round gap Tₘ(m) over Zₙ²(n), and loses to e by monotonicity.

## Counters without alternating states

Let J append M and let the state be J^j. In row 81 the new state is obtained by applying the state to itself and then to itself again, left associated. The first pair gives a string of 2j copies of M. This changes j to j T(2j−1). In row 83 the pair is J^j M so the update is j T(j). Starting at one and iterating n times, the last K M or I gives T(j−1). In row 82 use self-application in place of appending M. The update is j F^j(n), with finish F^(j−1)(n). [cert36.counter](../cert36.py) recognizes these forms with variable positive numeral clocks.

Row 81 equals 2181. To place 82 and 83 reuse the [second-count table](58-clocks.md#shortened-exponential-clocks). After two updates the counters are P f and P b₀ with f=F^P(n), b₀=T(P). There are n−2 further updates and one final tower. P f lies between f and f^n, giving the cut after 2167. P b₀ lies between b₀ and b₀^n, after 2162.9. Each winning count beats the losing one by an unbounded factor and can pay for the seed. Even in the comparison with 2162.9 its restart seed is T(P−1), much smaller than b₀. The next result therefore buys the eight-power reserve of note 58.

In row 91 two n-fold appenders of J give 2n copies of J in a left-associated string, starting equivalently from I. The finish is n^T^n(1). This is n−1 rounds of T from P followed by a power, between 2062 and 2063. In 120 the state after one update from I is J and the counter updates by L0(j)=T(2j−1), finishing at T(j). The second counter T(2P−1) beats the first F^P(n) of 2063 by many levels. The rest pair off, while the first round T(n−3) of 2063.1 beats P with enough margin to pair off the remaining counter steps.

Row 115 uses [note 36](36-loops.md), with a(j) iterations of y ↦ y^(n^y) from n, J₀(j)=j a(j), Y(j)=J₀^j(1). Appending the fixed function A b=b M b to A^j gives A^Y(j). From I the first step gives A and the answer is a(Y^(n−1)(1)). The third counter is J₀^a(1)(1), already the input to a in 2202. The upper neighbor 2203 instead starts every round at j and gets an extra round.

These are mathematical comparisons, with the list and counter syntax and output recurrences checked by `python3 -m unittest test_final36` on goblin. The inference rules require the stated accumulator and consumer forms. The ordering arguments use the particular seeds and clocks in this ledger.
