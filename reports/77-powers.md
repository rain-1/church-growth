# Two ways to apply three identical blocks

On Church input M=Cₙ, compare running maxima of unshared full β-normal forms without η. All the programs below normalize to numerals by [note 65](65-census37.md), and all displayed indices increase on the tail. Therefore their strict comparisons give strict comparisons of records by the score 5x+6. Labels denote [these reducts](../results/37/bounds.csv). Let E(x)=n^x, F(x)=x^x, P=n^n, Q=n^P, T(j)=E^\[j](n). Superscripts in brackets count iterations.

## A compiler for application trees

Take A b=b M b or X b=b (b M) b. On numeral indices their actions are

    A(x)=x^(n^x),       X(x)=x^(n^(x²)).

For either operator H, write Hₖ for k copies in composition, and h(k)=H^\[k](n). A single H on the block Hₖ gives a block of length

    J(k)=k h(k) for A,       J(k)=k h(2k) for X.

Indeed Hₖ M or Hₖ(Hₖ M) is a numeral, and applying it to Hₖ multiplies the repetition count by its index. Thus Hⱼ Hₖ has count J^\[j](k). In particular write L(k)=J^\[k](k). Applied to a block b of length k, three lambda bodies transform its length as follows.

| Body | Update |
|---|---|
| b b | L(k) |
| (b b) b | B(k)=J^\[L(k)](k) |
| b (b b) | C(k)=J^\[2k](k) |

The second body uses a loop bound that has itself just been computed by a loop. The third merely repeats the old loop twice. The compiler [powers37.py](../powers37.py) reads trees of these operators, numbers, repeated updates and final consumers. The suffix A or X in the [output](../results/records37/powers.csv) chooses the corresponding arithmetic operation.

G403 and G404 look different in the table. With J for A, the former has count J(J^\[Q](1)). The latter has J^\[Q](Q). These are **equal** since J(1)=Q. The last update moved into the start. G321 has just n J^\[Q](1), strictly smaller. All three receive the final A block on n.

## Checking the order

Here is the comparison argument behind the insertions. Key numbers refer to [the old branches](../results/final36/branches.csv) divided by a million. For a single tower use [the shift bounds](55-shifts.md). Uniformly in k≥n, h(k) lies between T(2k) and T(2k+2) for either H. For the upper estimate start two levels ahead. If the larger argument exceeds the fourth power of the smaller, two E steps beat the fourth power of x^(n^(x²)), since n^(x⁴) exceeds 4 logₙ(x) n^(x²). Thus J costs between 2k and 4k+3 tower levels. More generally an eighth-power start pays for a constant multiple of the smaller clock, the larger base and a final scalar factor. Once the counts differ by such a margin we can pair all remaining updates and retain the reserve. The same argument works for the final h as soon as the counts have separated. A whole extra J step suffices to obtain this margin when starting at comparable large counts.

* Above 2183, G320 multiplies J^\[n](n) by n. G391 changes to X and h(2k) in the count update. Its first count wins by many levels. G396 performs 2n ordinary J updates, winning by spare rounds. G392 and G393 change both the number of updates and initial count to n² and P respectively. Each beats the old loops with as many rounds and elementary starts from n. Each has one more tower round because of the final h. Spend the first update to reach T(2n²) or more. Even the largest old first height F(n)=P is now smaller by every fixed power. Pair the remaining updates including the final h.
* At 2202 first come G321, then G403=G404. G397 changes to X and a fixed tower expression for the number of updates. That expression exceeds Q by many powers but is below J(Q) since its tower height is bounded. This gives the upper cut G405. C105 instead uses J^\[n](n) as count, and C114 uses J^\[Q](1), in increasing order. G482 from K M reaches M after one update and Aₙ after two. Each further append of A sends k to Y(k)=J^\[k](1), giving h(Y^\[n−2](n)). This beats the fixed nests above by spare Y rounds and loses to 2202.00005 with Y^\[n−1](1) since Y(1)=Q.
* Immediately above 2203 C91 gains an extra factor n in the final count. C108 uses X, gaining a large first-step advantage. C116 with A starts at C(1)=J(Q), above the fixed-height X count at 1. C109 uses L(n)=J^\[n](n) first. C117 starts at J^\[Q](1), bigger still. In every comparison the first advantage exceeds an eighth power, so pairing the loops preserves it even if one side resets to the smaller base. C118 takes n² L steps, beating C117 since B(k)<L(L(k)). C119 takes P steps. All these are fixed primitive recursive definitions in n, hence below the first diagonal branch by [note 39](39-diagonals.md).

## Other counters with the same idea

For D b=b b, R b=b M and D₃ b=b b b use f=F,E or x ↦ x^F(x) respectively. Then A applied to k copies changes their count by K_f(k)=k f^\[k](n). The triple left application of R blocks changes it by U(k)=k T(2k−1). This follows from the 2k operands in their self-pair. Use the comparison table of [note 58](58-clocks.md) and [the neighboring counters](61-list-clocks.md).

* C68 applies K_E n times from 1 and finishes with T(k−1), exactly 2162.00095. G285 uses b I b instead, giving k T(k−1) from 1 then T(k−1). Its second count n T(n−1) is between the first restarted tower at 2068 and its nth power in row 897. That ratio n in the heights suffices to separate the next steps.
* C36 performs the C68 count but appends the resulting k operands to the result of n ordinary updates b R b on M. On a numeral x this is x base-n powers from x, branch 2077. Its height is negligible beside k, so this is just above C68 and below 2162.001. G363 reaches D to power P, then replaces k by F^\[k](n) for n−1 rounds and finishes at F^\[nk](n). This beats the same counter with an E finish after 2166.0002. Branch 2167 first reaches v=F^\[P−1](n), then F^\[F(v)−1](v), ahead of F^\[F(v)](n) by P−2 levels. Its next clock extends the lead beyond the final factor n.
* G605 and G323 use k=K_F^\[n](1), finishing with E(F^\[k](n)) and F^\[nk](n). Both beat F^\[k−1](n) and lose to 2168 since the second counts compare P f against f^n for f=F^\[P](n).
* With k=U^\[n](1), G256 and G604 give T(k+1), and G322 gives T(nk). The old lower cut is T(k−1). For the upper compare the second counter P T(2P−1) against P double steps of D₃ from n. Already D₃^\[2](n)>T(4) and the reserve grows at subsequent pairs.
* G407 uses K for D₃ from 1. The first count Q agrees with J(1) but the next is larger since F(x)>E(x) for x>n. G408 uses K_F from n with larger first count n F^\[n](n). G406 takes U from n, first reaching n T(2n−1), below n h(n) at 2183. G488 is a different counter. Its first state is R to power n and the next count is T(2k−1) since the update is b b R. Its n−1 updates and final T agree with 2134.0001 through the penultimate round, then take j instead of 2j−1 steps. The lower neighbor 2134 uses n−1 double powers in its first round, below T(2n−1) by the one-level head start. This margin persists.

Run `python3 records37.py` and `python3 -m unittest test_transport37` on goblin. The compiler proves the count reductions for the indicated syntax. Ordering and tower estimates are hand arguments.
