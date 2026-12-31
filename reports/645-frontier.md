# 645. Two challengers to Cascade

**Two of the four have lost to Cascade.** One constructs an enormous answer that cannot be a Church numeral. The other turns a moving sequence of arguments into self-application. Of the [two remaining programs](../results/round645/open37.csv), only the argument swap 17237989 could still be total.

[Proof ledger](../results/round645/ledger.csv) · [Total race](../results/round645/total37.csv) · [Saved replay](645-replay.txt) · [Previous round](640-frontier.md)

Supply $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration. Use full normal-order β including under binders without η, scoring only a literal numeral up to renaming. We want strict inequality at every sufficiently large cutoff between records

$$ R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big). $$

Failures and other normal forms leave the record alone. A separate total race requires a normal form on every input starting at zero. Claims of full failure below leave weak-head behavior open.

## Does the tiny permutation beat Cascade?

~~~text
37.17237920   0001011000011000000101100110110111010
Cascade       λm.m (λx.x (λb c.c (c b) x)) m

37.17237989   0001011000011000000101100110111011010
Challenger    λm.m (λx.x (λb c.c (c x) b)) m
~~~

**Still open.** For $c=C_t$ the old body repeats b exactly $t^2$ times on x. The new one repeats the saved state x exactly $t^2$ times on b. [Cascade](628b-depth.md) has a proved four-update return on sufficiently large even numerical states. With $G=F_{\omega^2+\omega+1}$ and $q=\lfloor N/4\rfloor$, its record eventually satisfies

$$G^{[q]}(N)<R_{\rm Cascade}(N)<G^{[q+1]}(N).$$

For the swap put $D_x b c=c(c x)b$, $A=D_M$, $U=M A$ and $W_j=(D_U)^{[j]}M$. Here are three things we can now say about its [third update](632-mixed.md#descent-from-the-actual-source).

1. **The first operator has an exact rule at every height.** On pure A towers over M it either returns a numeral immediately, or counts down by two levels per call, with an exception at height three. From a numeral it returns to a numeral every two calls. A separate orbit from U actually hits the suspicious height-one state on its nth call for odd n. The next call clears it.
2. **Two tests suffice at any level on odd inputs from five.** After verifying earlier levels, the sole unresolved case is a bare return $Q(W_k)=A x$ where $Q(y)=y(y M)$. Start twice from that same x. Iterate $A^{[2n-2]}U$ in one run and $A^{[2n-6]}U$ in the other. The [stopping rule](641-survivor.md#two-probes-can-certify-any-next-level) gives a sufficient certificate whenever both reach a numeral or an exceptional power early enough. We can sometimes decide this in a single step.
3. **Every extra loss of two levels requires a whole power to wait until its final application.** For a bad return we need $n-3$ of these events, each after at least $2n^{n^2}+n-1$ positive ordinary answers. At input 101, failure at the first unproved extension requires two chains of exactly 49 events each. The [height bound](641-survivor.md#how-tall-must-the-bare-answer-be) rules out that pattern for a large interval of bare returns.

The tests are conditional. We have no proof yet that all generated parents pass. The unconditional normalization theorem remains $W_j^{[d]}M$ for every finite d through [$(n+3)/2$ on odd inputs](637-descent.md) and [four on even inputs](632b-even.md). The actual calculation reaches levels up to $2n^{n^2}-2$. Even reaching them would still leave the enclosing applications and the size of any numerical return to analyze.

## A second pair that undoes the first

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

In the notation of [644](644-square.md), local to this program, write $G a b=b(b M a)$ and $W_i=G^{[i]} G$. On even inputs from ten onward, the second operator returns to a numeral **exactly every third call**. Its height can jump many times inside one call. The last jump dominates the preceding jumps, because its size is controlled by a strictly increasing sequence of powers of n.

When n is zero or four modulo six, **every** $W_i$ for $i\ge3$ iterated from M returns a numeral precisely at even steps. At two modulo six a different phenomenon appears. The third operator counts down from an enormous height before beginning its alternating orbit. Two applications of $W_4$ produce a numeral using the part before this boundary. That numeral forces the next pair to look beyond the boundary and reproduce the starting computation. This [proves failure of the full source](644b-boundary.md#crossing-the-boundary) for $n\equiv2\pmod6$ from 14 onward.

Combined with the [odd multiples of three](621-strip.md), two progressions now fail. **The source remains open on the other four.** In particular normalization of the internal towers does not guarantee normalization of their enclosing arguments.

## Two complete eliminations

| Rank | New result | Effect on the record |
|---:|---|---|
| [18672415](642-even.md) | Every even input from eight gives a one-binder normal form. Its exact height is $z-(12n^2-41n+41)$, where z is the index of a numerical square and $z\ge n^n$. | The [odd scores](638-fixed.md#the-other-permutation-on-odd-inputs) alone matter on the tail. The record eventually lies below $F_{\omega\cdot2}$. |
| [18675853](643-gap.md) | No full normal form for any input from 40. | The record freezes by cutoff 39. The constant itself has not been computed. |

At 18672415 a large intermediate value pays for all future descents. It makes the calculation easier to prove because the remaining changes in height have a quadratic total. At 18675853 the distance above a power inside a tower is as important as total height. The [checker](../gap643.py) closes 4,092 rules using relative heights and 14,656 using absolute heights. The resulting calculation exposes self-application at an index that moves with the input.

## Standings and replay

| 37-bit question | [Before](640-frontier.md) | Now |
|---|---:|---:|
| Unrestricted comparisons open against Cascade | 4 | **2** |
| Without a proved computable ceiling | 4 | **2** |
| Possible total rivals to [P](596-pairs.md) | 17 | **17** |
| In both lists | 1 | **1** |
| Distinct sources in either list | 20 | **18** |

Both eliminations had already failed totality. The other 16 possible total rivals have lost to Clock, which [loses to Cascade](631-frontier.md). The [37–90 bit interval](606-census.md#minimum-lengths) for beating every total computable function is unchanged.

The [driver](../frontier645.py) checks ranks and tests the source recognizers on each incoming program and [bounded forward reductions](620-frontier.md#how-the-proofs-transfer). Both 37-bit eliminations match their original source. The ledger records incoming membership and new whole-record results. Neither recognizer matched any of the [3,583 previously selected 38–41-bit programs](../results/round636/remaining.csv).

~~~sh
set -e
python3 -B -m unittest test_survivor641 test_even642 test_gap643 test_square644 test_boundary644b test_frontier645 test_descent637 test_fixed638 test_gap639 test_square639b test_frontier640 test_mixed632 test_fixed633 test_more634 test_square635 test_gap635 test_frontier636 test_periods627 test_updates628 test_depth628 test_fixed629 test_more630 test_frontier631 test_strip621
python3 -B frontier636.py
python3 -B frontier640.py
python3 -B frontier645.py
~~~

[Saved output](645-replay.txt) includes 92 passing tests and byte-for-byte reproduction of all three rounds. Use **python3 -B frontier645.py --write** to regenerate this round. The calculations cover finite products, symbolic equations, selected β identities, arithmetic and bookkeeping. The unbounded inductions are handwritten. These results have no Lean certificates.
