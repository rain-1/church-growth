# One fewer iteration can win the race

Take the 35-bit program H57, `00010110000101011010000110110001010`. On Church input n its index is obtained by starting at n and making n updates

    x ↦ U(x, x^x − 1, x).

Here U(b,k,s) starts at s and performs k steps y ↦ b^y. Write F(x)=x^x, P=n^n, T(k)=U(n,k,n). We compare output sizes, 5 times the index plus 6 unshared bits, on all sufficiently large inputs. Evaluation is full β-normalization without η. The [index derivations](46-order35.md) apply from n=8. H numbers identify distinct formulas in first appearance order in the [old frontier](../results/35/frontier.csv). Bare numbers are [previous branch ranks](../results/35/branches.csv).

Compare H57 with 2067, which uses U(x,x^n,x) and has a **longer first loop**. The two first outputs are

    a = T(P−1)             b = T(P) = n^a.

At the next step H57 has a^a−1 iterations, against b^n=n^(na). Take logs. The first clock wins by an unbounded factor since logₙ a far exceeds n. The slower start has turned into an overwhelming lead.

Now give the opponent the same x^n clock but iterate F from n. That's 2068. Its first result is F iterated P times on n, larger than F(a). It wins. In fact we can insert a second new program in the same gap.

    2067 < H57 < H53 < 2068

H53 uses F iterated x^x−1 times from x. On the first step it yields c=F^(P−1)(n). It beats H57 already then. Against 2068 its next clock is F(c)−1, while the opponent has F(c)^n iterations. These inequalities persist by the estimates below. One entry of the clock formula cannot determine the winner independently of the inner map.

## The automatic comparison

[restart.feedback](../restart.py) compares 126 expressions including 75 earlier reference branches. The [125 edges](../results/order35/feedback.csv) certify an ordering with nine equalities. It extends the [two-step method](40-races.md). The following are sufficient tests, with the clock classes restricted to this inventory.

1. **Move a step.** If the seed is g(s) and the clock is k−1, start at s and run k times. Thus H44, U(x,x−1,F(x)), is exactly U(x,x,x), old branch 2012. Conversely a final copy of g can move to the seed. H46 and H81 agree by this rule. Multiplication order in the step is immaterial.
2. **Compare the first outputs.** Set x=n and send each resulting single loop to [the ordinary prover](33-towers.md). It proves equality or strict ordering by comparing heights, power bounds and changes of variable. A trial order alone certifies nothing. Group the clocks as below before using this first-output order.
3. **Resolve ties at a common x.** This x exceeds every fixed-height expression in n. Different clocks in the tied groups differ by an unbounded factor whenever the clock test is used. With the same clock and step height, compute seven inner updates symbolically. Treat n and x as independent parameters with x dominating every fixed-height expression in n. Compare the resulting powers allowing a reserve exponent x^10 and any final power. This is the [second reserve test](40-races.md#how-a-first-step-tie-breaks). If the orbit agrees, compare its last power directly. For example H80 ends by raising n to U(x,x,n), whereas 2032 raises x to that same value, since its seed x^n already includes the first step.
4. **Propagate.** The first differing value has to survive every subsequent outer step. This is the part where the clock classes matter.

## Proof of propagation

States in this comparison are powers of n. Distinct ordered states therefore differ by at least a factor n. This holds also for the final powers in the tied groups. The estimates below are uniform for states above every fixed-height expression arising at the first update. All clocks increase with the state.

For the linear class x−3, x−1, x and 2x−1, the next result from x lies between T(x−3) and T(20x). The seeds are at most F(x). Starting from n we reach x within x tower steps. Each inner update costs at most four base-n powers from the larger of its arguments by the product and power trees in the ledger. The decorations fit in two more. Thus a factor n pays for the entire difference in heights and leaves at least a factor n again. The bounded offsets do not affect this argument. Within this class the initial heights range from n−3 to 2n plus bounded shifts.

For nx, x²−1 and x² the first heights are n² or n²−1. Write t=T(n²−1) and f=F^(n²−1)(n). The possible first values are t, f, T(n²), F^(n²)(n). Each exceeds the fourth power of the previous one. Indeed F²(n)=T(2)^n and the fourth-power advantage persists against base-n powers. In the opposite direction T(j+1)>F^j(n)^4 follows from a one-step head start, using n^z>F(y)^4 for z>y⁴ and y large. If the first results tie, the step-two inequalities used here give a fourth-power gap either by the different clocks or by the reserve test. Once the lead exceeds a fourth power, even the shorter n times the winning state beats the square of the losing state with room for the seeds. Thus it persists. The boundary with the linear class follows by the same height bounds.

For exponential clocks write t=T(P), f=F^P(n). The four classes in increasing order are

| Class | Clock | First values |
|---|---|---|
| 2 | x^n with base-n or frozen-base powers | t |
| 3 | x^x−1 | T(P−1), F^(P−1)(n) |
| 4 | x^n with self-powers | f |
| 5 | n^x and x^x | t or f |

The boundary from quadratic clocks follows from P≫n². The first two inter-class cuts here were proved at the start of the note. For the last cut n^t>f^(2n) by [the one-step tower lead](40-races.md#how-a-first-step-tie-breaks). This covers even the best start in class 4 against the worse start in class 5. Within a class at equal first results use the step-two tests. If the first results differ in class 5, f>t⁴ so n^f beats t^t. A fourth-power lead at any later step pays even for racing n^x against x^x, by the same calculation. All the strict cross-class clock gaps just used leave at least a fourth-power lead after the inner loops. In fact each such clock beats the other by an unbounded factor and also dominates the height cost of reaching either seed. The resulting spare tower levels absorb a fourth power. This proves the order for all n outer steps.

The five band transitions use these mathematical inequalities. The program checks the inventory and runs the symbolic tests within each band. Arbitrary clock expressions outside this family require a new propagation check. In particular sorting all cases by their first outputs would give a wrong order for H57.

For a replay on goblin run `python3 finish35.py` and `python3 -m unittest test_finish35`. The next note treats [loops whose clocks are independent of x](48-restarts.md).
