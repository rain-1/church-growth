# Five budgets on one peak

[Save the offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/records36/index.html) and open it in a browser. The first comparison is this 36-bit program, record **#97**.

    000101010110000110000110001110101010
    λm. m (λb. b (λc. c (λd. b))) m m m

Application associates to the left. Supply the Church numeral M = Cₙ and take the full β-normal form without η. A numeral Cₖ costs 5k+6 unshared BLC bits. Record size at budget n is the maximum over inputs 0 through n, including zero.

**Claim.** For all sufficiently large n, put s = 6⌊n/6⌋. The record is exactly

    5 s^(s^s) + 6.

Thus on the tail the dates of new records are precisely the multiples of six. Even among nondecreasing records the program trades wins forever with six other known laws.

## Where six comes from

Write K b = λd.b, A(b) = λc.c (K b), g(b) = b A(b), P = n^n. Start at M, update by g exactly n times, then supply M twice. The first update gives U = M A(M). So U applied to c appends n copies of K M to c.

The next update applies U to A(U). The first copy gives A(U) (K M) = K M (K U) = M. The other n−1 copies toggle between M and K M, since M (K M) = K M for positive n. Finally g(K M) = M. The input chooses the length of its own cycle.

| Input | Cycle starting at M | State after n updates | Index after both arguments |
|---|---|---|---|
| Odd | M, U | U | n |
| 0 mod 6, positive | M, U, K M | M | n^P |
| 2 mod 6 | M, U, K M | K M | P |
| 4 mod 6 | M, U, K M | U | P |

Indeed U M appends n copies to M, giving M at even n and K M at odd n. The table now follows from the Church power law. The largest intermediate output index at the other five inputs is at most (s+5)^(s+5), far below s^(s^s). The peak sequence increases and eventually absorbs any initial exceptions. This proves the record formula.

Compare #94, whose index is 2^P. At a multiple of six, n^P wins. **One input later** the log of the stored peak divided by the log of the new 2^P is asymptotic to log n / (e n log 2), tending to zero. The opponent then increases through the rest of the wait. This proves the strip A B B B B B with #97 as A. The [pair ledger](../results/records36/incomparable.csv) writes the lower ID first, so its mask is reversed.

## What changed in this edition

| Input to the comparison | Placed | Still open |
|---|---:|---:|
| Periodic size formulas | 521 | 0 |
| Numerical recurrence expressions | 1,640 | 69 |
| Previously missing a formula | 270 | 62 |
| Total | **2,431** | **131** |

Of the last 62, three now have recurrences, leaving 59 without an exact expression in this ledger. All 131 are known to return numerals on every input. The [frontier](../results/records36/frontier.csv) records their original category and any recovered formula. The [resolutions](../results/records36/resolutions.csv) separate extraction from comparison. The earlier [2,562 rows](../results/36/frontier.csv) remain available.

The new [atlas](../results/records36/laws.csv) covers **2,946,927** programs through 36 bits, including **1,321,796** at exactly 36. It contains **3,205** distinct eventual records, up by 980, in **3,194** strata. The longest chain of strict eventual wins has length 3,167. Of 5,134,410 unordered pairs, 5,134,047 have a strict winner, 310 trade wins, and 53 have a win on some residues and equality on the rest. Old law 23, now #2942, still has exactly one crossing. The [33-bit winner](53-ceiling.md) remains #3205 by the [record argument](54-records.md), including against the open cases.

As before, the browsing order sorts the six branch positions of a law from highest to lowest and compares those lists lexicographically. The exact same-budget test compares corresponding residues. Equal sorted lists form a stratum. Two programs share a record law only if their unsorted values eventually agree. Neither a higher stratum nor a higher layer guarantees a strict win against a particular rival.

## Which past inputs matter?

Use [note 55](55-shifts.md) and its branch numbers. In [branches.csv](../results/records36/branches.csv) an old branch j has key 10000j. Intermediate integers label new insertions. A suffix @-d evaluates the entire formula at n−d. Every new nonconstant branch tends to infinity and is eventually increasing on its residue by its positive power or iteration expression. For fixed subtractions the counts grow eventually. For the algebraic differences in the finite scale use their original positive constructions. Thus the last period suffices on unbounded tails. For bounded tails we also check indices 0–7 directly. The new constant programs include three with index 256 and two with index 65,536. Four programs give 0,1,0,0,0,0,0,0 then always 0. The [426 exceptions](../results/records36/exceptions.csv) include those four.

The following cuts supplement note 55. Write m=n−1, P=n^n, p=⌊n/2⌋. Cut j means strictly between old j and j+1.

* Delayed 68 now needs ages 1 through **5**. For fixed d, (n−d)^(n−d) is asymptotic to P/(en)^d. Hence all are above n^(p+2) in the exponent and below the new n^(n−1), even at age one. They stay in cut 65 below that insertion. The new constants fit below delayed 9. All new exponents in cut 51 are O(n), below delayed 52.
* Delayed 56 gives m^(m³) in cut 55 above all new quadratic exponents. Delayed 102 also needs age two. The inner (n−2)^((n−2)²) still dominates 3^(n²) and is o(n^(n²)/log n), giving cut 99.
* Delayed 81 has index m^(m^n). Its log divided by P log n tends to 1/e. This beats every fixed base raised to P, including the new 4^P, and loses to n^P. Thus it fits in cut 67. Alternating 81 with 68 sets a fresh record every time. Alternating it with 9 keeps the peak for an extra input.
* Let Tₙ(j) start at n and apply y ↦ n^y j times. Delayed 469 is Tₘ(n−1). It beats Tₙ(n−2) by the one-step tower lead from note 55 and loses to Tₙ(n−1) by the base. It also lies below the delayed self-powers of 491 at the same m. For C42 the successive heights 2n−2 on even n and 2n−1 on odd n strictly increase, including the transition from odd to even.

All other delayed cuts retain the same neighbors. The [remapping](../results/records36/remap.csv) preserves every earlier pair verdict.

## Arithmetic between the old branches

[place36.py](../place36.py) merges finite formulas using the [finite scale](24-strata.md). For a loop x ↦ nx² from n, writing x=n^u gives u+1 doubling. A loop x ↦ nx just adds one to u. The following cuts cover missing reference expressions and successor bases. These assertions are eventual.

* In cut 62, 4^n lies between 3^n and n^p. In cut 65 the new n^(n−1) exponent exceeds n^(p+2) and is o(P/log n).
* In cut 72 the extra terms n+1 and n² above P are smaller than P logₙ(1+1/n). In cut 76 the extra 1 above 2P is smaller than the correction in branch 77. Its exponent follows u ↦ n(u+1) from 1 and ends at 2P+(P−n)/(n−1). The new (2n²)^P therefore wins against 77 since logₙ 2 ≫ 1/n. It loses to 78 since (n+1)^n/P tends to e.
* Put Q=n^(n²). In cut 103, (n+1)^Q beats n^(Q+n²) and loses to (2n)^Q. In cut 110, (n+1)^(n²)/Q grows as exp(n−1/2+o(1)), between 2^n and n^n. In cut 147, (n+1)^P beats n^(P+n)+P and loses to 2^(nP), by logarithms.

The remaining methods and the proof for cut 467 are in [note 57](57-probes.md) and [note 58](58-clocks.md). These are mathematical proofs with executable checks and family tables. They are not Lean certificates. The counts are for placed programs and may change when the frontier moves.

## Replay on goblin

From the repository root with the committed input ledgers, use Python with assertions enabled.

    python3 records36.py
    python3 browse_records.py --36
    python3 -m unittest test_records36 test_records test_tier36 test_finish35

The [membership file](../results/records36/members.csv.gz) lists every placed bit string. The record IDs in this note refer only to this edition.
