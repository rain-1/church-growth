# 614. Forty-four challengers remain at 37 bits

> **Update.** [The next round](620-frontier.md) resolves both towers and leaves 25 challengers to Clock. The counts below describe the earlier frontier.

**Clock still leads among the programs compared so far.** Of the 103 programs lacking even a computable ceiling we have bounded 59. We also resolved all 27 comparisons where a computable ceiling was known but its growth could have exceeded Clock. Every one of these 86 programs eventually loses even to the total program P.

[44 Clock comparisons](../results/round614/open37.csv) · [81 possible total rivals to P](../results/round614/total37.csv) · [Full ledger](../results/round614/ledger.csv) · [Methods](../results/round614/summary.csv) · [Larger sizes](../results/round614/transfer.csv) · [Replay](614-replay.txt)

## Two questions now have the same shortlist

Give a closed BLC program X the Church numeral $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal numeral up to renaming earns an index. Compare the records at the same cutoff N.

$$R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big).$$

A divergent run or a normal form of the wrong shape leaves the record alone. Total means a full normal form at every input from zero, allowing misses.

| Question at 37 bits | [Before](606-census.md#the-next-bit) | Removed | Remaining |
|---|---:|---:|---:|
| Could the record beat every total computable function? | 103 | 59 | **44** |
| Could the record beat Clock? | 130 | 86 | **44** |
| Could a total program beat P? | 146 | 65 | **81** |

The first two lists now coincide. A computable ceiling bounds every successful score, even if we cannot compute the record itself. Any eventual bound can absorb finitely many earlier scores into one constant. A sufficiently large computable ceiling could still beat Clock. We found quantitative bounds in every successful case here. Closing the 44 for the first question alone would raise the minimum possible program length for such domination from 37 to 38. The [90-bit upper bound](551-wire.md) would remain.

The third list overlaps the first two in **38** programs. Its other 43 have broader bounds that already exclude a win over Clock. The [ledger](../results/round614/ledger.csv) has one line per source in the union of the two incoming queues. The clock and total columns mark membership in those queues, with no assertion of actual totality. Of 173 distinct sources, 87 remain open in at least one race. The classifications are sufficient upper bounds. They need not be sharp.

## How far above the new bounds is Clock?

~~~text
37.17419800  Clock = λm.m m (λx.x (λa b.b a x)) m
37.17253322  P     = λm.m (λx.x x (λa b.b a x)) m
~~~

Both programs use the same four extra bits compared with [D](278-reset.md). One puts the self-application in the count and the other in the update. In [our hierarchy](167-landmarks.md) write $L=F_{\omega\cdot2}$ and $T=F_{\omega^2+\omega}$. At sufficiently large cutoffs let $u=6\lfloor N/6\rfloor$. The [Clock window](490-raised.md) and [P window](596-pairs.md) are

$$ T^{[u^u/3-1]}(N)<R_{\rm Clock}(N)<T^{[u^u/3]}(N), $$
$$ L^{[\lfloor N/2\rfloor]}(N)<R_P(N)<L^{[\lfloor N/2\rfloor+1]}(N). $$

The comparison we use is $L<R_B<R_P<R_D<R_{\rm Clock}$ eventually, by [the depth table](606-census.md), [P's comparison](596-pairs.md) and [the clock theorem](306-reset.md). Of this round's 86 decisions, 80 have a bound below L, five further records are below B, and one needs a direct comparison with P.

That last one, **15746927**, is a total program. Start with a constant function returning the input, then feed the same operator to the state n times. It scores on $n\equiv4\bmod6$ or $n\equiv1\bmod4$, including infinitely many odd inputs. At cutoffs $6j+4$ and $6j+5$ its record eventually beats B. The [proof](608-demand.md#a-delayed-reset-pays-for-the-next-step-in-advance) charges an unfinished state for the result of its next step. This single potential handles both the three-step and the four-step cycles. Its record stays below P.

## What the proof search learned

Counts assign each source to its strongest conclusion, breaking ties in table order. The ledger also gives every match. Rank 15245527 matches two methods.

| Argument | New ceilings | Sharpened bounds | Removed from total queue |
|---|---:|---:|---:|
| [Return through a fixed point](607-fixed.md) | 11 | 0 | 5 |
| [Demand paths, swaps and delayed costs](608-demand.md) | 20 | 9 | 23 |
| [Tracking the level of the argument](609-arguments.md) | 15 | 1 | 12 |
| [Counting surviving copies](610-copies.md) | 3 | 0 | 3 |
| [Counting and erasing unused binders](611-wrappers.md) | 8 | 0 | 8 |
| [Guarded powers](612-guards.md) | 1 | 0 | 1 |
| [Projection clocks](613-powers.md) | 0 | 7 | 2 |
| [Composition words and a delayed operation](613-words.md) | 0 | 5 | 5 |
| [Five readouts](613-budgets.md) | 0 | 5 | 5 |
| [Nested periods](613-counter.md) | 1 | 0 | 1 |
| **Distinct decisions** | **59** | **27** | **65** |

Four results are especially worth reading.

* **An Ackermann diagonal.** [13248630](608-demand.md#a-hidden-ackermann-diagonal) starts with self-application. Each level eventually gets enough copies to simulate one more finite hierarchy row. Its numerical record lies strictly between $F_\omega(N)$ and $F_\omega(F_\omega(N))$ on a tail.
* **A large invisible number.** [17240026](612-guards.md) scores zero once and misses forever. Add one argument at a cost of four bits and the program returns $n^{p_n}$ on positive inputs, where $p_0=n$ and $p_{i+1}=p_i^{p_i}$. Both programs normalize everywhere.
* **A reason to care about erasure.** In [17238991](611-wrappers.md#why-the-right-program-also-fails-by-a-different-path) one potentially divergent operand disappears. Following it would invalidate the proof. A different call is forced and returns to itself with an argument. In [the copy grammar](610-copies.md) all binders are used, so even an infinite reduction inside a subtree suffices.
* **A late surprise.** For [17239405](613-counter.md), a second internal cycle changes the number of moves needed to return to a numeral. Two numerical progressions start at three and six. A third first appears at 35. Multiples of four from four onward diverge before weak head.

## Which arguments transferred?

Run the same syntax tests on the [5,089 earlier candidates](521-erasure.md) at 38–41 bits. Separate the 239 previously successful projection clocks from the [3,823 survivors after the strictness join](529-state.md#what-the-eleven-billion-program-search-actually-bought). The old clock matches all receive primitive recursive bounds.

| Bits | Tested | Matches | Prior projection clocks | Matches among survivors | Survivors left |
|---:|---:|---:|---:|---:|---:|
| 38 | 236 | 15 | 15 | 0 | 178 |
| 39 | 467 | 24 | 24 | 0 | 346 |
| 40 | 1,232 | 53 | 53 | 0 | 930 |
| 41 | 3,154 | 277 | 147 | **129** | 2,240 |
| **Total** | **5,089** | **369** | **239** | **129** | **3,694** |

One further match at 41 was previously excluded by another test. See the [transfer ledger](../results/round614/transfer.csv) and [remaining subset](../results/round614/remaining.csv). These are counts within the archived screens. No larger bit size is exhausted by this transfer. Some rules are specific to one term. The successful transfers use structural rules, with 53 of the 129 from the argument-level test alone. Four bits suffice to add a numerical probe or repeat a clock. Both changes occur among the transferred examples.

## The next test

The first four remaining ranks are 13762644, 13772261, 13772493 and 13774143. The first and fourth use $T a b=b M a$ and $U=M T$. They ask for $U U U$ and n successive squarings of U. Compare the two already bounded cases with $b\,a\,M$ in [608](608-demand.md#two-related-self-applications).

For the open order set $E_i=T^{[i]} M$, $V_i=T^{[i]}U$, $q=n^n$. For either tower X and either tower Y, positive i,j give

$$X_i Y_j=Y_j M X_{i-1}=Y_{j-1}^{[q]}X_{i-1}.$$

This is the [pair rule](268-record-divergence.md#76-a-normalization-lemma-exposes-a-loop) with a different seed. At the boundary, $U V_i=V_{i+n}$. Thus decreasing the two heights works until the calculation reaches the bottom and **adds n levels back**. The first source reduces to $E_n V_{n-1}$ for positive n, since $U U=V_n$ and $U M=E_n$. The second square in the fourth source is $V_{n-1}^{[q]} V_{n-1}$. These identities suggest tracking the difference of heights when a pair next reaches the boundary. They give no verdict yet.

## Reproduction and limits

From the repository root with assertions enabled, run

~~~sh
for s in fixed607 demand608 arguments609 copies610 guard612 power613 word613 budget613 counter613
do
    python3 -B "$s.py" --transfer
done
python3 -B -m unittest test_demand608 test_arguments609 test_copies610 test_square526 test_word613
python3 -B frontier614.py
~~~

The [census script](../frontier614.py) reconstructs the [606 queues](606-census.md#the-next-bit) from earlier archives, checks source ranks and displayed terms, records overlapping matches and compares all six new tables byte for byte. Use **python3 -B frontier614.py --write** to regenerate them. Only power613 uses the extra transfer flag. [Saved output](614-replay.txt)

This is computer-assisted mathematics. The checks test syntax, reductions, arithmetic and coverage. The infinite inductions and asymptotic comparisons are handwritten. This round reuses the saved census and does not re-enumerate the entire source space. A failed match or exhausted budget gives no verdict. Both championships at 37 remain open.
