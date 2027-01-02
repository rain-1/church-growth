# 606. Two races change leaders together at 36 bits

> **Update.** The [40-bit reversed mixed program](686-reverse.md) lowers the total upper bound from 41 to 40 for the interval $\omega\cdot4<\alpha\le\omega^2+\omega$. The original table is preserved below.

**We can name the first four programs at every sufficiently large cutoff among all 24,325,850 closed sources through 36 bits.** Neither the unrestricted race nor the race among programs that always normalize has one eventual winner. Both change leaders on the same step, forever.

| Cutoff modulo six | First | Second | Third | Fourth | First among total programs |
|---|---|---|---|---|---|
| 0, 1, 2, 3 | D | Delay | B | A | B |
| 4, 5 | Delay | D | A | B | A |

The interesting new source is **A**, rank 8761854 at 36 bits. Give B the identity as its starting value instead of the input numeral. It spends four moves obtaining a new numerical seed. The seed pays for one whole round of fast growth, just enough for A to pass B on the fourth move of each six. B takes the lead back two inputs later.

[Last 71 contenders](../results/round606/ledger36.csv) · [Leaders by cutoff](../results/round606/leaders.csv) · [Updated thresholds](#minimum-lengths) · [Next candidates](#the-next-bit) · [Replay](606-replay.txt)

## The four programs

Give a closed BLC program P the Church numeral $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under lambdas, without η. Only a literal numeral up to renaming earns its index. We compare

$$R_P(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ P C_n\longrightarrow_\beta^* C_k\}\big).$$

A divergent computation or a normal form of the wrong shape leaves the record alone. Totality means a normal form on **every** input, starting at zero. Strict numericality additionally requires a numeral every time. Neither of the two total leaders here is strict.

~~~text
33.1481327  D       000101100001100000010110110111010
34.2755771  B       0001011000011000000101101101111010
36.8556106  Delay   000101100001100000010110110111000110
36.8761854  A       000101100001100000010110110111100010

D       = λm.m (λa.a (λb c.c b a)) m
Delay   = λm.m (λa.a (λb c.c b a)) (λx.m)
B       = λm.m (λa.a (λb c.c b m)) m
A       = λm.m (λa.a (λb c.c b m)) (λx.x)
~~~

Ranks start at zero within the size. In the first pair the inner operation remembers the **current state** a. In the second it remembers the **original input** m. This single choice separates the two scales. D and Delay both diverge before weak head on every sufficiently large odd input. B and A always normalize.

## Why the two changes coincide

Use the [project's fast-growing hierarchy](167-landmarks.md), with $F_0(x)=x+1$ and $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$. Set

$$L=F_{\omega\cdot2},\qquad T=F_{\omega^2+\omega},\qquad G=F_{\omega^2+\omega+1}.$$

On scale f, depth d means the record falls strictly between $f^{[d]}(N)$ and $f^{[d+1]}(N)$ at the **same cutoff N**. For $N=6j+r$ with $0\le r<6$ the eventual depths are

| Scale | Program | $0\le r\le3$ | $4\le r\le5$ |
|---|---|---:|---:|
| T | D | $2j-1$ | $2j-1$ |
| T | Delay | $2j-2$ | $2j$ |
| L | B | $2j-1$ | $2j-1$ |
| L | A | $2j-2$ | $2j$ |

Here is the arithmetic behind the agreement.

* **D and B.** The latest numerical input is $u=6j$. Each spends three moves per round. The first round absorbs the distance from u to N and leaves a margin. The [margin lemma](479-rounds.md) propagates it at every subsequent round. This gives depth $u/3-1$ on each program's own scale.
* **Delay.** The latest hit t is $6j-2$ or $6j+4$. One move discards the unused binder. Starting from the input, the program has $(t-1)/3$ rounds and the first again pays for the margin. The depth is $(t-1)/3-1$ by [the delayed calculation](479-rounds.md#the-seven-moving-programs).
* **A.** Its latest hit is the same t. Four moves from the identity already produce a numeral of index p with $2N+5\le p<L(N)$ on a tail. This is the entire margin required by the lemma. Every remaining round counts, giving depth $(t-4)/3$ by [the four opening moves](600-wide.md#the-four-opening-moves).

The last two expressions are identical. Delay spends **one move plus a round**. A spends **four moves**. This explains the synchronization despite their different initial terms and very different growth rates.

Within a scale the strict intervals for consecutive depths give the order immediately. Both records on L are eventually below $F_{\omega\cdot2+1}(N)$ since even their upper depths are less than N. This row is below T eventually. Both records on T exceed T eventually and stay below G by the same upper-depth argument. It remains to exclude every fifth program from the table.

## Accounting for every other source

[The census through 35](597-frontier.md) puts every source except D and B below L eventually. At **exactly 36**, the [original screens](302-census.md#the-new-search) and [round 488](../results/round488/summary.csv) partition the 11,148,652 sources as follows.

| Status after round 488 | Sources | Where they go |
|---|---:|---|
| Below L | 11,148,410 | Already excluded |
| Wide bound | 27 | Revisit all 27 |
| Known reset | 1 | Delay |
| Unrestricted comparisons | 214 | [Round 597](../results/round597/matrix.csv) put 170 below L, leaving 44 |

A wide bound already lost to D. It could still matter against B. The [63 possible total rivals](../results/round597/total36.csv) comprised all 27 wide bounds and 36 of the 44 remaining unrestricted cases. We take the union, retaining even the eight programs already known to fail totality. This gives **71 distinct sources**.

| Previous information | Count | Now below L | Fixed number of L iterations suffices | Crosses B |
|---|---:|---:|---:|---:|
| No computable ceiling yet | 34 | 33 | 1 | 0 |
| Computable ceiling only | 10 | 9 | 0 | 1 |
| Wide | 27 | 24 | 3 | 0 |
| **Total** | **71** | **66** | **4** | **1** |

The columns give exclusive proof outcomes. The four weaker estimates are still enough. For 9680144, 10179538 and 10182659 the [argument-controlled recursion](600-wide.md#when-the-operand-controls-the-number-of-calls) costs at most three applications of L eventually. For 9493113 the [history calculation](605-history.md) needs only two. Thus every record other than the four leaders lies eventually below **both** A and B, whose lower depths tend to infinity. Taking a maximum of finitely many starting cutoffs gives one common tail. This proves the first table.

### What the last 71 taught us

| Proof | Count | Useful idea |
|---|---:|---|
| [Unused binders](599-fixed.md) | 12 | Rank 10179720 scores only at 0, 4 and 11. It normalizes through 15, then diverges before weak head forever. The loop can be found by solving a linear equation for the number of wrappers. |
| [Applications with enough arguments](600-wide.md) | 35 | Count requests to the previous map. A fixed number of syntactic calls and a number controlled by the argument give different upper bounds. The former rule alone recognizes 17 programs. |
| [Twelve feedback updates](601-applications.md) | 12 | Rank 9375368 erases a self-call on even inputs and forces it on odd inputs from three. The successful rounds iterate $t\mapsto t^t$ exactly $(s^2+s-2)/2$ times from s. |
| [Returns and probes](602-returns.md) | 9 | A calculation on fresh variables can exclude a numerical result without determining whether every subterm terminates. |
| [One extra binder](603-padded.md) | 1 | A protected argument saves every sufficiently large even input. The odd branch regenerates the same gap between two tower heights. |
| [Reversed argument](604-reversed.md) | 1 | A parity table discovers a loop at level four. A separate induction handles arbitrary odd heights. |
| [Suspended histories](605-history.md) | 1 | Two unfinished histories collide. Every other calculation can be ordered by history index and the descent through its data. |

The [ledger](../results/round606/ledger36.csv) distinguishes a source admitted by a grammar from an exact source with its own mathematical lemma. The total-candidate flag describes the **incoming** list. We have not determined every domain or compared every pair of records.

## Minimum lengths

**37 bits are necessary and sufficient** for each of the following three goals.

1. A total program eventually beats B. The [two-step program P](596-pairs.md) has L-depth $\lfloor N/2\rfloor$ and hence beats both A and B.
2. An unrestricted program eventually beats D. The [37-bit Clock](306-reset.md) beats both D and Delay.
3. An unrestricted record eventually exceeds G at the same cutoff. Clock does this too. Every source through 36 is below G eventually.

In the first two claims merely overtaking infinitely often already happens at 36. The word “eventually” requires a win at **all** sufficiently large cutoffs.

Here is the updated [polynomial table](488-jump.md). Each row asks for the least bit length of a single source beating $F_\alpha$ eventually, for each fixed target separately. An interval brackets an unknown minimum. The last line adds the diagonal itself.

| Target $\alpha$ | Unrestricted | Total | Strict |
|---|---:|---:|---:|
| $\omega$ | 29 | 29 | 33 |
| $\omega+1$ | 33 | 33 | 37 |
| $\omega+k$, finite $k\ge2$ | 33 | 33–34 | 39 |
| $\omega\cdot2$ | 33 | 34 | 41 |
| $\omega\cdot2<\alpha\le\omega\cdot4$ | 33 | **37–39** | 41 |
| $\omega\cdot4<\alpha\le\omega^2+\omega$ | 33 | **37–41** | 41 |
| $\omega^2+\omega+1$ | **37** | **37–41** | 41 |
| $\omega^2+\omega+1<\alpha<\omega^\omega$ | **37–41** | **37–41** | 41 |
| $\omega^\omega$ | **37–45** | **37–45** | 42–45 |

Use the [fixed-row comparisons](483-polynomials.md), the [39-bit total witness](486-constructions.md), [strict championship](267-record-race.md) and [45-bit witness](173-quadratic.md) for the other endpoints. For nonconstant polynomials strictly below $\omega^\omega$ there are **3–7 distinct minimum lengths** unrestricted, **4–8** total and **exactly four** strict. The only possible unrestricted lengths are 29, 33 and 37 through 41. The total list also allows 34.

Finally G is total computable. So even with infinitely many failures permitted, beating **every** total computable function takes **37–90 bits** by the [90-bit construction](551-wire.md). A computable ceiling on a record alone does not make the record computable. The stronger requirement of selecting every closed term directly still has the separate [42–90 bit bounds](530-enumerators.md).

## The next bit

> **Update.** [The next round](614-frontier.md) reduced these queues to 44 against Clock and 81 against P. The counts below are the starting point for that round.

The new recognizers found **no direct matches** among the [130 open unrestricted comparisons at 37](../results/round606/open37.csv). Of these, 27 already have computable ceilings, leaving 103 relevant to the computability question. This is a useful test of whether the methods generalize.

They did [improve three of the 46 wide bounds](../results/round606/transfers37.csv). At 15744976 and 17231290 a single data argument suffices to expose a fully supplied previous map. At 18677940 the step is $S a b=b\,a\,(R I)\,b$ for $R u v=v u$. The source is $S S$, so the argument-controlled rule applies. All three eventually lose to B and hence to P.

Among the [307 candidates entering from round 488](../results/round488/summary.csv), 156 already have below-L bounds, [17240150](490-raised.md) diverges on large odd inputs, and 17253322 is P itself. After the three improvements that leaves [146 possible total rivals to P](../results/round606/total37.csv), comprising 103 from the unrestricted queue and 43 wide bounds. The 103 in this intersection include 21 with computable ceilings. They differ from the 103 without ceilings above. Neither race at 37 is settled.

## Reproduction and limits

Run from the repository root with Python assertions enabled.

~~~sh
for s in fixed599 wide600 applications601 returns602
do
    python3 -B "$s.py"
done
python3 -B -m unittest test_returns602 test_wide600 test_frontier597 test_omega_trace test_records482 test_polynomial_round
python3 -B frontier597.py
python3 -B census606.py
python3 -B omega_trace.py 6 --row 1,1,1
~~~

[Saved replay](606-replay.txt) · [Census checker](../census606.py) · [Growth calculator](../omega_trace.py) · [Interactive map](../growth-map.html)

The replay checks the earlier archive joins, regenerates the previous 699-row comparison matrix, reconstructs the remaining sources from their ranks, applies the new recognizers and compares the five new CSVs byte for byte. To regenerate those files use **census606.py --write**. In the leader CSV add $2j$ to each offset. The cutoff used to check offset arithmetic makes no claim about how soon the ordering holds.

This is a computer-assisted result with handwritten arguments about infinite input ranges. It reuses the archived early screens, strict ceilings and previous mathematical lemmas. We did not re-enumerate the entire 24 million this round. The tests check finite reductions, source identities, counts and proof selection. They do not certify the growth inequalities in Lean or give the first common cutoff.
