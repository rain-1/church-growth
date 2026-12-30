# 597. The first two places through 35 bits, and a faster total program at 37

> **Update.** [The completed comparison through 36](606-census.md) puts the minimum cost of a total program eventually beating B at **37 bits**. The earlier bounds below record what was known at this stage.

**D wins through 35 bits. B is second and wins among programs that always normalize.** This compares all 13,177,198 closed sources in that budget on their eventual running maxima. None of the last 21 candidates at 35 bits ever returns a numeral larger than one.

Two bits further on, a change to D restores totality. [Rank 17253322](596-pairs.md) normalizes on every input. It spends **two** updates per numerical round where B spends three. That is enough to beat B even though the two programs grow on the same ordinal scale. The smallest total program that beats B now costs **36 or 37 bits**.

[Last 21 profiles](../results/round597/profiles35.csv) · [All 699 comparisons](../results/round597/matrix.csv) · [174 still open](../results/round597/open.csv) · [63 possible total rivals at 36](../results/round597/total36.csv) · [Reproduction](#reproduction)

## What is being compared?

Supply a closed BLC program P with $C_n=\lambda f x.f^{[n]}x$ for free, starting at zero. Brackets mean iteration. Use full normal-order β reduction including under lambdas, without η. Only a literal numeral earns its index. Write

$$R_P(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ P C_n\to_\beta^* C_k\}\big).$$

A divergent computation and a wrong-shaped normal form both leave the record alone. The total race requires a normal form on every input. The strict race requires a numeral every time. Neither restriction applies to the main comparison.

~~~text
33   000101100001100000010110110111010     D m = m (λx.x (λa b.b a x)) m
34   0001011000011000000101101101111010    B m = m (λx.x (λa b.b a m)) m
37   0001011000010110100000010110110111010 P m = m (λx.x x (λa b.b a x)) m
~~~

Put $L=F_{\omega\cdot2}$, $T=F_{\omega^2+\omega}$, $G=F_{\omega^2+\omega+1}$ in [the project's hierarchy](167-landmarks.md). For every source Q through 35 bits other than D and B, eventually at the **same cutoff**,

$$R_Q<L<R_B<R_P<F_{\omega\cdot2+1}<T<R_D<G.$$

The outer comparisons through 34 come from the [previous census](302-census.md). For the new middle comparison, [B](479-rounds.md) has a record below $L^{[2\lfloor N/6\rfloor]}(N)$ while [P](596-pairs.md) lies between $\lfloor N/2\rfloor$ and $\lfloor N/2\rfloor+1$ iterations of L on N. P always finishes. It scores on every even input. D diverges on every odd input from three and scores on multiples of six. Inserting a single extra x into D changes both the round length and the behavior of the entire odd branch.

It remains to put **all** exactly 35-bit Q below L. This is a finite census with handwritten mathematical arguments about infinitely many inputs. It does not decide the domain of every source or determine a first common cutoff.

## Closing the 35-bit census

The census through 34 has 7,199,335 sources. We replayed the 5,977,863 rank and BLC pairs at exactly 35, retaining the archived strict verdicts and earlier lookup lemmas. The 713,337 strict successes are covered by the [strict ceiling](84-ceiling38.md). The [first pass](../screen37.py) agrees on all 19 method counts and on every remaining source and simplified expression. The subsequent passes agree on every program and bound.

| Step | Rows passed to the next step |
|---|---:|
| [Initial screen](../results/partial37/counts35.csv) | 17,197 |
| [Conditional bounds](../partial37.py) | 208 |
| [Further comparisons](../frontier37.py) | 150 |
| [Additional methods](../close37.py) | 128 |
| [Actions and probes](../results/partial37/summary.csv) | 107 unknown and 5 wide |
| [Round 482](../results/round482/summary.csv) | 92 unknown and 3 wide |
| [Round 488](../results/round488/summary.csv) | 21 unknown |
| This round | **0** |

A wide bound here sufficed to lose to D but left the comparison with L open. All earlier exits at 35 have the stronger below-L bound by the [screening arguments](302-census.md) and [round 488](488-jump.md). The last 21 split as follows.

| Proof | Programs | No score ever | Only zero at zero | Only one at one |
|---|---:|---:|---:|---:|
| [Forced copies](593-self.md) | 7 | 7 | 0 | 0 |
| [Returns with growing exponents](594-fix.md) | 8 | 7 | 1 | 0 |
| [Iterated diagonals and stacks](595-iterate.md) | 6 | 1 | 4 | 1 |
| Total | **21** | **15** | **5** | **1** |

This proves the remaining inequalities. Each source has an eventual bound, so the finite set of sources shares an eventual bound. The [profile file](../results/round597/profiles35.csv) gives every BLC string and ordinary term. A blank score field there means no scores. Outside 35 the matrix leaves that field unused.

The sixteen later methods, originally aimed at larger sizes, covered 17 of these 21. Four sources needed more work. **5199322** builds a binary tree with $2^{2^{2^{2059}}}$ leaves on input two, with only one initial binder. On input three the extra argument forces the duplicator to call itself. The [diagonal rule](595-iterate.md) handles an infinite family. **5466604, 5468343 and 5534381** needed hand arguments. At the last two we had to prove that a long numerical computation finishes before we could prove that the program diverges.

### Consequences for minimum lengths

* A record eventually beating **every total computable function** now needs **36–90 bits**. G bounds all the small records eventually. The [90-bit enumerator](551-wire.md) gives the upper endpoint. The lower bound for returning every closed term directly remains [42 bits](574-choices.md).
* Beating G itself costs **36–37 bits**, by the [37-bit clocks](306-reset.md). For each fixed $\omega^2+\omega+1<\alpha<\omega^\omega$, beating $F_\alpha$ costs **36–41 bits** by [R](167-landmarks.md). The possible distinct unrestricted minimum lengths in the [polynomial table](488-jump.md) are now 29, 33 and a subset of 36 through 41, hence **3–8** distinct lengths. The 33-bit witness already handles the entire interval from $\omega+1$ through $\omega^2+\omega$.
* A [36-bit delayed reset](306-reset.md) already beats D on some residues and loses on others. It remains possible that neither has the largest eventual record at 36. A source must win at **all** sufficiently large cutoffs to take that title.

## What transferred to 36 and 37?

We used the [frozen 699](../results/round488/open.csv) to test all sixteen methods from [507](507-counter.md), [514](514-operators.md) and [521](521-erasure.md) independently. The [matrix](../results/round597/matrix.csv) retains overlapping successes. Of 551 sources with some computable ceiling from these methods, 475 already have the stronger below-L bound by the rules below. A computable ceiling alone can be much larger than D.

| Bits | Entering | Below L | Between B and D | Between D and Clock | Computable ceiling only | No ceiling here | Open comparisons |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 35 | 21 | 21 | 0 | 0 | 0 | 0 | **0** |
| 36 | 214 | 170 | 0 | 0 | 10 | 34 | **44** |
| 37 | 464 | 332 | 1 | 1 | 27 | 103 | **130** |

This places 525 of the 699, **including** [17240150](490-raised.md), which was already solved separately. The other exceptional source is [P](596-pairs.md). Neither beats Clock. The [two residue-dependent tower programs](598-wheel.md) contribute one below-L comparison at each of 36 and 37. The 174 open comparisons concern the unrestricted benchmarks. Some of these programs may never return a numeral.

For the total race at 36, intersect this queue with the earlier [total candidates](../results/round488/total.csv). Eight of the 44 already have a witness against totality. Add back 27 sources known to lose to D whose bounds still allow them to beat B and for which we have no failure witness. Thus [63 candidates](../results/round597/total36.csv) remain to check against B. Inclusion does not establish totality. For the separate question of beating all computable functions at 36, start with the **34** question marks instead. A computable ceiling suffices to exclude a source there.

## Which certificates give quantitative information?

The [replay](../frontier597.py) records all sixteen verdicts. The following eight columns give a below-L bound on the indicated subset of verdicts. The exclusive column counts sole successes **among these eight quantitative tests**, before the extra rules. The 475 figure is their union.

| Test | Admitted verdict | Hits | Exclusive |
|---|---|---:|---:|
| [Captured arguments](522-capture.md) | Both branches without fallback A | 279 | 70 |
| [Lazy flow](524-algebra.md) | Any success | 272 | 9 |
| [Flow](518-flow.md) | Any success | 254 | 11 |
| [Demand](517-demand.md) | Any success | 215 | 0 |
| [Phases](509-residue.md) | Checked grammar | 123 | 9 |
| [Forced calls](523-force.md) | Neither branch uses bound | 105 | 0 |
| [Alternation](516-alternate.md) | cycle, lift or probe | 79 | 11 |
| [Survival](525-survive.md) | Any success | 1 | 0 |

All except the capture row above already give a **constant** ceiling on successful tail scores. A test can forbid a positive numeral, force a contradiction on fresh variables, or bound the number of copies of the successor variable. These conclusions are enough even if most inputs diverge. Overlapping coverage here gives no global subsumption theorem.

**Restoring the counts in a capture proof.** Fix a successful residue branch of [capture522](../capture522.py). The B0–B2 fallbacks are demand proofs. Ignore any result using the alternate fallback A. For the remaining branches, retain the actual index in each numeral and power slot, alongside its residue. A closure carries just its designated fields. The abstract tags in a completed proof are finite acyclic descriptions, so the resulting numerical fields can be encoded by finite tuples. An opaque field needs no data. A proved divergent target needs none either. The validated demand cycle justifies that tag regardless of the integer representatives. An ignored expression need never be normalized.

Order the completed, noncyclic judgments by completion time **in the last validated pass**. Arithmetic on indices uses multiplication and exponentiation. Constructing a closure or reading a field uses earlier recipes. An orbit that repeats an abstract class need not repeat the concrete indices. Execute the finite prefix, then iterate the already checked transitions for the actual stored count, carrying the updated tuples. This is primitive recursion, including when a transition contains a previously certified loop. Forgetting the middle of an orbit and retaining the last three transitions starts that suffix from opaque data. No unbounded search is needed to reconstruct a required numerical field. A cyclic assumption is used solely as a divergent target, never to obtain a numerical value. This proves by induction that the numerical outputs have primitive recursive bounds. In a probe readout the supplied numeral takes any positive k to $n^k\ge k$. A constant, identity, forced divergence or impossible head after probing excludes a large hit. Taking a finite maximum over residues and earlier hits preserves a primitive recursive bound and thus gives an eventual bound below L.

**Words with computed instructions.** In [factory515](../factory515.py) the new `data_only=True` mode requires an output word after at most four numerical probes. Unbounded iterations may carry only a numeral, a proper word or a wrapped word. This restriction matters because it lets us charge a single fixed recipe for a loop step, even when the value is itself a program.

Use the [expanded word budget](294-words.md) with unary integers. An ordinary letter takes elementary work and at most one call at a smaller sorted pair of heights. The [factory letter](515-factory.md) concatenates copies of a proper argument and a stored template. If the argument is wrapped, the outermost copy erases the rest, leaving at most one application of the static prefix to the payload, again at a smaller pair. Expanded template size pays for the copying. With maximum height d, charging a fixed number of successor rows per pair gives a bound $F_{a(d+2)^2}$ for a fixed a. Height is bounded by representation size x, and $F_\omega(x)>a(x+2)^2$ eventually. Thus application fits under $F_{\omega+1}$. In the finite proof, a loop over the restored count using an earlier bound $F_{\omega+j}$ costs at most two more successors after paying for its initial data. Word readout probes decrease height until a wrapper or height zero. The [same readout argument](294-words.md#recognizing-functions-and-reading-numbers) bounds any original literal index despite internal βη equivalences. The entire recipe therefore fits under $F_{\omega+c}$ for a **fixed** c, eventually below L. This mode adds 32 rows outside the eight-column union, including one also covered by parity.

**Three transfers from the coupled reset.** With $S x=x(\lambda a b.b\,x\,a)$, [note 305](305-coupled.md) proves that the third step from M diverges at weak head whenever $n\ge4$. For 36.8556114 the seed $\lambda a.M$ spends one step becoming M. For 37.12039633 the result $M S M$ is itself iterated by M, so normalization under the remaining binder demands the divergent operator. For 37.17285830 the operation S is simply repeated $n^2$ times. All three have only a finite prefix to consider. The remaining transfer proofs are the [parity and projection laws](593-self.md).

## Reproduction

Run from the repository root with Python assertions enabled. [Saved output](597-replay.txt) includes the stage matches, unit tests and final counts.

~~~sh
python3 -B replay35_597.py
python3 -B fix594.py
python3 -B iterate595.py
python3 -B pair596.py
python3 -B wheel598.py
python3 -B -m unittest test_self593 test_factory515 test_omega_trace test_polynomial_round test_records482 test_frontier597
python3 -B frontier597.py
~~~

[The first command](../replay35_597.py) rebuilds the slow exactly-35 passes in temporary space. It uses the archived strict column and earlier subprogram information. Time limits can leave extra unknowns on a slower machine, in which case comparison fails. The last command checks the 35–37 archive joins, replays rounds 482 and 488, reconstructs all 699 source ranks and displayed terms, checks the phase certificates, runs the portfolio and compares all five new CSVs byte for byte. Use `--write` only to regenerate the new tables. The summary counts are exclusive by final comparison, while the method columns can overlap.

This round reused the earlier proofs, including strict ceilings, and the initial 36–37 screens. The programs check finite identities, recognizers and ledger coverage. The domain proofs, growth estimates and hand placements above have no Lean verification.
