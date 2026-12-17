# The seed that wins once

Look at expanded branch keys **21810004** and **21810005** in [the new ledger](../results/records36/branches.csv). Let F(x)=x^x, G(x)=F iterated x times from x, and Q=n^(n^n). Write F^j for iteration. Each program does n outer rounds.

    S starts at Q and updates x ↦ G(x).
    D starts at n and updates x ↦ F iterated x^(x^x) times from x.

Both first rounds do exactly Q self-powers. S wins that round by monotonicity. **D wins every round from the second onward**, for sufficiently large n.

These are indices of Church numerals returned under full β-normalization without η. The unshared BLC score is 5 times the index plus 6. All the functions here increase eventually, so the eventual comparisons are also comparisons of running records. The family proofs in this note justify the [clock insertion table](../clocks36.py) in the [36-bit edition](56-stairs.md). Bare ranks refer to [the earlier branch file](../results/order35/branches.csv).

## Counting back one step

Set u=F^Q(n), z=F^(Q−1)(Q), v=F(z)=F^Q(Q). Then u<v. The real question is whether v is large enough to beat u^F(u), the next clock on the other side.

Since F(n)<Q and Q⁴<F²(n), monotonicity and preservation of fourth powers by F give

    u < z < F(u)^(1/4).

Consequently log v = z log z is o(F(u) log u). So v is much smaller than u^F(u). In the second round D can spend two self-powers to get past v since F²(u)>v. There is an unbounded number of extra updates left. Its new state exceeds the fourth power of S's. Thereafter it has both the greater state and the longer clock. This argument works for any common first count Q with F(n)<Q and Q⁴<F²(n) if the second clock is u^F(u) and the subsequent comparison has the same monotonicity.

## A bound that survives changes of update

Let E(y)=n^y, T(j)=E^j(n), U(b,k,s) iterate y ↦ b^y k times from s. Let P=n^n so Q=n^P. For x≥n, write

    A(x) = x^(x²)      B(x) = x^(x^x).

For fixed n, all the ordinary feedback rounds in the table, including the decorations, lie between T(x−3) and T(E^6(x)). Here E^6 takes **six updates from x**. To see the upper bound, reach x from n in at most x steps. All seeds fit within three further powers. Each inner update of these families, with both arguments at most w≥n, fits below E^4(w). There are at most B(x) updates, and the decorations cost at most three further powers. The resulting x+6+4B(x) bound on height is below E^6(x). The lower bound uses the shortest clock and base n.

This gives a useful rule independent of the particular sequence of updates. A lead y>E^8(x) persists between any two such rounds, since y−3>E^6(x)+8. One spare round from n already buys this margin for large n. We also use the rule with T, with H(x)=U(x,x²+x−2,x) and with the counter L(x)=x T(2x−1), all covered by the same estimates. A fixed number of additional powers in the output is harmless if the lead has that much slack.

For equal round counts we often need finer comparisons. Starting at x, let Y=F^k(x) for k≥2. To locate A relative to the decorations, compare logarithms of the final powers. With z=F^(k−1)(x) and w=A^(k−1)(x) we have w⁴<Y because F²(x)>A(x)⁴, and a fourth-power lead for F against A persists. Hence w² log w < Y log x. Also w≥z^x by induction from A(x)=F(x)^x for k≥2, so w² log w > x z log z. We obtain

    Y < Y^x < A^k(x) < x^Y < F^(k+1)(x) < B^k(x).

For the last comparison put w=B(x). Then F²(x)=w^x and B²(x)=w^(w^w)>w^(x w^x)=F³(x). Further steps preserve the inequality since B>F. This chain lifts through repeated rounds whenever k is the same increasing function of x. It also orders the subchains present for the different outer counts. A decoration on the entire output need not obey this rule.

## Shortened exponential clocks

Here are the cuts between ranks 2162 and 2170. As in [note 47](47-feedback.md), the argument compares actual second clocks and then proves propagation. For the first four insertions after 2162 use the preceding chain at k=x². Next B iterated x² times loses to F iterated x³ times. Indeed B(w)<F²(w), and 2x²<x³ for x>2. The cubic clock loses to x^n−1 since it starts shorter and the first update heights differ by an unbounded factor. For iteration of F from n, the one-level head start gives F^j(n)<T(j+1) by maintaining a square lead. This bounds the cubic result far below T(P−1). Even after swapping to the larger state’s x^n−1 clock, this margin only increases.

Put t=T(P−1), c=F^(P−1)(n), b=T(P)=n^t and f=F(c). We have c>t⁴, and c^(2n)<b by a one-level lead as in note 40. For use below, n logₙ c=o(t) follows by the same argument with n² in place of 2n starting after the first update. Powers dominate polynomial margins uniformly from then on.

| Clock and inner operation | First result | Second count, ignoring −1 |
|---|---|---|
| x^n−1, U(x,·,x) | t | t^n |
| x^n−1, F from x | c | c^n |
| n^x−1, U(x,·,x) | t | n^t |
| x^n, four choices of ordinary bases and seeds | b | b^n |
| x^x−1, U(n,·,n) or U(x,·,x) | t | t^t |
| n^x−1, F from x | c | n^c |
| x^x−1, F from n or x | c | c^c |
| x^n, F from n or x | f | f^n |
| n^x, U(n,·,n) or U(x,·,n) | b | n^b |

These second counts increase by unbounded factors. In particular n^t=b, while b^n=n^(nt) loses to t^t because logₙ t≫n. Also n^b beats f^n since b>c^(2n). In the third row, compared with the fourth, the winner can afford the height of either seed even though the smaller count equals b. A seed w costs at most w levels. In each adjacent comparison across rows the winning count exceeds both seed costs and the losing count by unbounded factors. This gives far more than a fourth-power lead. To see that even a change from an x^x clock to x^n is safe later, use the eight-power lead from the previous section. The differing heights give that lead already at round two. Within a row compare increasing bases or seeds directly at the common first result. The three ordinary choices in the fourth row that were already present are preceded by the new U(n,x^n,n). The two middle choices U(x,x^n,n) and U(n,x^n,x) retain the order of note 47.

## The counter between two double powers

In rank 2180 each round at x applies F exactly F(x) times starting at x. Insert the four intermediate operations from the chain above with k=F(x). They are below rank 2181, which starts a counter at 1, takes n steps of L and finishes at T(counter−1). Its first counter is P. The second is P T(2P−1), whereas the first result of even the largest of those four is F^(P+1)(n)<T(P+2). The counter has more than eight levels to spare. Match its remaining n−2 steps and its final T against the other n−1 rounds.

Immediately **above** 2181 is the iteration of x ↦ B iterated F(x) times from x. The first result is at least T(2P), greater than the square of the second counter. The next clock F(x) beats twice the counter by an unbounded factor. Thus after that step the lead exceeds eight powers and persists. Next come F iterated x F(x) times, then F iterated A(x) times. Compare at a common state using B<F² and 2F(x)<x F(x)<A(x). Then come S and D from the start of the note. The initial F count of S is Q, far above n^(n²). This gives the eight-power lead over the preceding program.

To bound D above, use [note 36](36-loops.md). Write a(j) for j iterations of w ↦ w^(n^w) from n, and J(j)=j a(j). Rank 2182 is a(J^n(1)). Now J(1)=Q and J(Q)≥T(2Q), against F^Q(n)<T(Q+1) in D. Pair the following J steps and final a with the remaining rounds of D. Both a(x) and J(x) are at least T(2x), so the lead persists.

## Reusing the proof at longer outer counts

* The new n²-round T(x−1) iteration beats 2183 by the bound of 2n+2 ordinary rounds in note 36. Ranks 2184 and 2185 have the same clock x−1 with frozen base x and self-powers respectively. F from n fits between them by the first-output lead over frozen powers and the smaller restart seed. G75 is exactly 2184. G72 absorbs one final power into its count, giving 2078.
* For cut 2191 use the chain with k=x, then increase the F count to x², then x^x. The new n³-round G beats all these by spare rounds. It loses to rank 2192 since r=⌊P/2⌋ exceeds n³. Conversely rank 2195 fits in r+1 rounds, so P−1 rounds of U(n,x,x) win. They lose to P rounds of T, rank 2196.
* In cut 2201 use the A and B updates at k=x, then the x² count with F. The greater outer counts nP, n^(n²), Q order the remaining G programs. Even G^Q(n) loses to rank 2202, a(J^Q(1)). After its first J the latter starts at Q>n, performs Q−1 more J steps, then one a. Each beats G at the same argument by note 36.
* At the other end, C34 iterates T(x−3) n times. Its first result exceeds the seed P of the n−1 rounds in 2063 by more than eight powers. It loses to 2064 by the frozen base on restart. G73 inserts a last power of base x into T(x) in place of base n, between 2075 and 2076. G69 uses base n only on the last step of U(x,x,x), between 2077 and 2078. In both comparisons the first round agrees and the second is strict.

These proofs apply to the listed families. The program matches expression trees to the corresponding intervals and records the edges. It does not infer a universal ordering from first or second rounds. Replay with `python3 records36.py` and `python3 -m unittest test_records36` on goblin.
