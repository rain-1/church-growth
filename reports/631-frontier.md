# 631. Clock loses at 37 bits

> **Update.** [The next round](636-frontier.md) leaves five comparisons against Cascade and 18 possible total rivals to P.

**One of the fourteen beat it.** At every sufficiently large cutoff the 37-bit program Cascade beats the 37-bit Clock. Six other programs eventually lose even to the total program P. Seven comparisons remain open.

[The seven](../results/round631/open37.csv) · [Total race](../results/round631/total37.csv) · [Proof ledger](../results/round631/ledger.csv) · [Larger sizes](../results/round631/transfer.csv) · [Saved replay](631-replay.txt)

~~~text
37.17237920   0001011000011000000101100110110111010
Cascade       λm.m (λx.x (λb c.c (c b) x)) m

37.17419800   0001010110100001100000010110110111010
Clock         λm.m m (λx.x (λb c.c b x)) m
~~~

Give each program X the free Church numeral $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Use full normal-order β reduction including under binders without η. Only a literal Church numeral up to renaming earns an index. A divergence and a wrong-shaped normal form each leave the record alone.

$$ R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big). $$

## What the extra copy of c buys

Clock spends four bits turning its input m into the larger initial clock $m\,m$. Cascade spends those four bits inside the update. It replaces $c\,b\,x$ with $c\,(c\,b)\,x$. The second c changes what happens when a numeral arrives. Instead of iterating b exactly t times on x, $C_t(C_t b)x$ iterates it **$t^2$ times**. The square changes both the parity calculations and the number of copies of an operator available in the next round.

Let $T=F_{\omega^2+\omega}$ and $G(x)=T^{[x]}(x)=F_{\omega^2+\omega+1}(x)$ in [our convention](167-landmarks.md). Compare at the same cutoff N.

| Program | Numerical hits on the tail | Strict lower bound | Strict upper bound |
|---|---|---|---|
| [Clock](306-reset.md) | Multiples of six | $G(N)$ | $G^{[2]}(N)$ |
| [Cascade](628b-depth.md) | Multiples of four | $G^{[\lfloor N/4\rfloor]}(N)$ | $G^{[\lfloor N/4\rfloor+1]}(N)$ |

The [four-step return](628-updates.md) explains the gap. From an even numeral of index s at least eight, four updates return a new even numeral. That round pays for at least $s^2/4$ iterations of T. **The new index sets the budget for the next round.** Even Clock's entire budget of roughly $N^N/3$ iterations of T is exceeded in the second round. On odd inputs from nine, a subcalculation reproduces itself indefinitely. There is no full normal form. All even inputs from eight normalize.

The [upper bound](628b-depth.md) shows that the cost in T iterations of a whole round is at most quadratic in s, even though its final loop is much longer. That loop keeps one operator fixed. This pins down the exact interval in the table and proves a minimum independent of the seven open comparisons. **37 bits are necessary and sufficient for one unrestricted record to beat every fixed iterate of G eventually.** [Every program through 36](606-census.md#minimum-lengths) eventually falls below G itself.

## What happened to the fourteen?

| Rank | New result | Argument |
|---:|---|---|
| 13772261 | Open. An internal return period grows with the input. | [Affine descent](627-periods.md) |
| 17237758 | No full normal form from input four | [Align two towers](630b-aligned.md) |
| 17237920 | Beats Clock, partial, with a computable record | [Cascade](628-updates.md) and [its depth](628b-depth.md) |
| 17237989 | Open | Swapping x and b inside Cascade changes the recurrence |
| 17238117 | Record exactly zero at every cutoff | [Three grades](630c-degree.md) |
| 17785342 | No literal numeral from input two | [A surviving application](630-more.md) |
| 18670511 | Eventually below $F_{\omega\cdot2}$ | [Two height increments](629-fixed.md) |
| 18672415 | Open | |
| 18673168 | No full normal form from input twelve | [Odd cycles and an even product table](629-fixed.md) |
| 18673733 | Open | |
| 18675781 | Open | |
| 18675853 | Open | |
| 18677956 | No full normal form from input ten | [Automatic period refinement](630-more.md#18677956-let-the-orbit-choose-the-modulus) |
| 18890751 | Open | |

### Where period discovery works and where it has to change

At 18677956 the [prover](../more630.py) starts with four residues. Only the odd branches request a period of five. Exactly one branch, 17 modulo 20, then asks for three. Fourteen final classes cover all inputs and each forces a repeated pending call. This solves the entire tail.

At 13772261 the [new prover](../periods627.py) discovers the count modulus 60 and then 420. The seventh row yields different answers on the actual iteration counts of two classes of inputs. At row twelve the prover detects a repeated pattern with a loss of five levels every three calls. On $n\equiv385\bmod420$ a subcomputation has **least numerical return period**

$$ \frac{3n^{n+1}}5-6 . $$

The step from finite cycles to an unbounded counter is forced if we want the shape at every iteration of this row. [The proof](627-periods.md) also finds the resulting height at the count chosen by the program. The remaining problem is to propagate that answer through the higher layers and the subsequent self-applications. The [old divergence progression](621-strip.md) still excludes this program from the total race.

## Standings and transfer

| Question at 37 bits | [606](606-census.md) | [614](614-frontier.md) | [620](620-frontier.md) | [626](626-frontier.md) | Now |
|---|---:|---:|---:|---:|---:|
| Unrestricted comparisons still open against the current leader | 130 | 44 | 25 | 14 | **7** |
| Without a proved computable ceiling | 103 | 44 | 25 | 14 | **7** |
| Possible total rivals to P | 146 | 81 | 61 | 28 | **22** |

The leader in the first four columns was Clock. Now it is Cascade. Earlier eliminations carry over by transitivity. The seven remaining comparisons also lack computable ceilings. Six are candidates in the total race, where a full normal form is required on every input starting at zero. The other sixteen total candidates have ceilings sufficient to eliminate them against Clock. Thus **23 distinct programs** remain across the two races. No optimality claim follows at 37 bits. The minimum length for a record dominating every total computable function remains [37](606-census.md#minimum-lengths) to [90](551-wire.md) bits.

[The driver](../frontier631.py) reconstructs the sources by rank, checks the saved BLC and display terms, and applies the recognizers to the source and [bounded forward reductions](620-frontier.md#how-the-proofs-transfer). The clock and total flags in the ledger refer to the **incoming** queues. All seven new decisions matched the original sources. The internal period calculation alone excludes nothing. The driver requires a unique source above Clock before registering the new leader.

The [38–41 transfer screen](../results/round626/remaining.csv) asks for computable ceilings. Eleven additional programs qualify, all at 41. Eight receive low bounds. Three are relatives of Cascade whose [exact G depths](628b-depth.md#three-41-bit-tests-of-the-formula) order them strictly above it. The selected pool now has 178, 346, 888 and 2,174 cases respectively, or [3,586 in all](../results/round631/remaining.csv). This is a replay on saved candidates, with no new exhaustive census above 37.

## Reproduction

Run from the repository root with assertions enabled.

~~~sh
set -e
for s in updates622 fixed623 more624
do
  echo "== $s =="
  python3 -B "$s.py"
done
python3 -B -m unittest test_periods627 test_updates628 test_depth628 test_fixed629 test_more630 test_frontier631 test_strip621 test_updates622 test_more624 test_classes625 test_frontier626 test_towers615 test_odd37 test_nested617 test_probes618 test_frontier620 test_demand608 test_arguments609 test_copies610 test_square526 test_word613
python3 -B frontier620.py
python3 -B frontier626.py
python3 -B frontier631.py
~~~

[Saved output](631-replay.txt) includes 83 passing tests and byte-for-byte reproduction of rounds 620, 626 and 631. Use **python3 -B frontier631.py --write** to regenerate this round. The scripts check finite certificates, β identities, symbolic products, source matching and bookkeeping. The unbounded inductions and asymptotic comparisons are handwritten. This work does not give a Lean certificate or a first cutoff for the ordering.
