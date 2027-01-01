# 529. The state of Church Growth

[Download the interactive growth chart](https://github.com/rain-1/church-growth/raw/refs/heads/main/growth-map.html) · Open [growth-map.html](../growth-map.html) in a browser to change the source budget from 28 to 45 bits. Try 33 with all three scoring rules.

**How much mathematics fits in a short lambda program?** We can now answer that question in three ways. At small sizes we can sometimes prove exactly how many bits a jump in growth costs. Far beyond the census we can explain individual programs by proving that they run entire systems of recursion. And when we keep the largest successful answer despite divergence, one very short program can encode a Busy Beaver problem.

| If you read only one result about… | Read this | What we learned |
|---|---|---|
| **The size of every answer** | [Champions through 29 bits](660-champions.md) and [the first crossing at 30](666-champions.md) | The first six above Ackermann cost 29 bits. At 30 the winner depends on parity. The even winner rebuilds its hierarchy every two calls. |
| **The price of growth** | [The four thresholds](488-jump.md) | The minimum strict source lengths for beating the infinitely many fixed ordinal rows from $\omega$ up to but excluding $\omega^\omega$ take just four values, **33, 37, 39, 41**. |
| **The price of requiring an answer** | [Divergence first pays at 33 bits](283-minimum.md) | A program can miss five inputs in every six and beat every competitor of the same or smaller size that normalizes everywhere. |
| **A genuinely large computable function** | [The 61-bit hydra](533-branch.md) | At five the output and even the shortest normalization exceed [the Bachmann–Howard row evaluated at six](550-crossover.md). At six the length exceeds 46,656 iterations of that row from 46,656. The [same-input question](537-gap.md) is open. |
| **The frontier of computability** | [Two 90-bit enumerators](587-extension.md) | Each can return any closed term. [One](586-shortfold.md) reproduces a whole program on an arithmetic progression. Both running maxima have the Turing degree of the halting problem. |
| **The value of two projects** | [The fourth call](../paper/README.md) | The machine hidden in several Church functions also compares two closed Busy Beaver candidates. Lean verifies a separation between 87 and 90 bits. |

**The full-size census now reaches 32 bits.** [The comparison with the quadratic ordinal diagonal](670-square.md) leaves no undecided sources through that length. For the size championship [P](666-champions.md) leads [J](655-witnesses.md) on large even inputs and J leads P on large odd inputs. [79 other sources](../results/size670/rivals.csv) still need comparison with the larger of these two.

[Winners](#which-programs-win) · [Growth landmarks](#a-map-of-fast-growth) · [Universal programs](#where-computability-ends) · [Coverage](#how-much-of-the-space-do-we-understand) · [Research priorities](#research-priorities)

## One experiment, three races

For **eventually total programs scored by the unshared size of every full normal form**, see the [current champions](660-champions.md), [original size order](24-strata.md) and [the complexity of finite exceptions](651-holes.md). The three numerical races below use a different observable. Their championships do not establish the corresponding size championships.

A program is a closed term P in binary lambda calculus (BLC). Give it the Church numeral $C_n=\lambda f x.f^{[n]}x$ for free. This numeral means “apply f to x, n times.” Begin at zero and fully normalize by normal-order β reduction, including under lambdas, without η. Only a literal $C_j$ up to renaming earns a score. Its index is $j$ and its unshared size is $5j+6$ bits. We keep

$$
R_P(N)=\max\big(\{-1\}\cup\{j:\exists n\le N,\ P C_n\to_\beta^* C_j\}\big).
$$

| Race | Must normalize everywhere? | Must return a numeral everywhere? | Furthest budget with the eventual leaders identified here |
|---|---|---|---|
| **Strict** | Yes | Yes | **41** · [R](267-record-race.md) |
| **Total** | Yes | No | **36** · [B and A alternate](606-census.md) |
| **Unrestricted** | No | No | **36** · [D and Delay alternate](606-census.md) |

Here “through” means all sources up to the stated budget. A winner beats every competitor at **every sufficiently large cutoff**, allowing ties between equivalent winning spellings. A term can finish with the identity, which misses the literal numeral test, or it can diverge. These events have the same effect on a score and very different implications for a proof. Early work also measured arbitrary normal forms. Those older scores and reduction lengths are separate observables.

**Evidence.** Whole-budget results combine exhaustive finite archives with mathematical arguments about infinite input ranges. Treat these as computer-assisted research results. A Lean link identifies a machine-checked statement about a specific construction. None of the large census totals below is a Lean theorem. The baseline for this review is [the archive through note 528](https://github.com/rain-1/church-growth/tree/e55f9de0855126b7bd5c4c0627a42b69ab917e17).

## Which programs win?

Write $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$ at limits. Brackets mean iteration. For example $F_\omega(n)=F_n(n)$ runs a different finite row at each input. We call this the Ackermann diagonal. Higher comparisons use the [specified fundamental sequences](167-landmarks.md), so even a one-input shift matters.

| Budget | Strict winner | What its answer does eventually |
|---|---|---|
| 33–36 | [33-bit self-application](53-ceiling.md) | Between one and two applications of $F_\omega$ to n. |
| 37–38 | [37-bit feedback](84-ceiling38.md) | Between one and two applications of $F_{\omega+1}$ to n. |
| 39–40 | [39-bit shared iterator](484-strict.md) | Between $F_{\omega+n-1}(n)$ and $F_{\omega+n}(n)$. A 40-bit spelling has identical answers. |
| 41 | [41-bit transformer R](267-record-race.md) | Between $H(n-1)$ and $H(n)$ from six, where $H=F_{\omega^\omega}$. |

The first two inequalities are in [the landmark comparisons](167-landmarks.md). The last source is particularly easy to remember.

~~~text
R n     = n H₀ n n n
H₀ h f y = y h f y
~~~

One use of the numeral repeats a calculation. Here the repeated calculation can transform the **operation** that the next stage will use. At 39 bits the row index adds an input-dependent finite offset to $\omega$. At 41 it already beats every fixed polynomial in $\omega$. In the strict race the first budgets to beat $F_\omega$, $F_{\omega+1}$, every individual $F_{\omega+k}$ for fixed finite $k\ge2$, and every individual $F_\alpha$ with $\omega\cdot2\le\alpha<\omega^\omega$ are respectively **33, 37, 39, 41**. There is no separate champion budget for quadratic, cubic or quartic rows.

**A useful distinction.** Beating every fixed row below $\omega^\omega$ is easier than beating $H(n)$ at n. The [41-bit comparison](267-record-race.md) and [45-bit quadratic construction](173-quadratic.md) put the latter minimum at **42–45 bits** for strict programs. The [audit](../results/record-race.csv) establishes R's strict championship through 41, resolving a conflicting sentence in [488](488-jump.md). The unrestricted champion at 41 remains open.

### What changes when we allow missed inputs?

| Bits | Discovery | What the growth comparison says |
|---:|---|---|
| ≤28 | [Primitive recursive ceilings](276-budget.md) | Every numerical record has such a bound, even allowing arbitrary partial programs. |
| 29 | [Two leaders](275-partial.md) | Both normalize everywhere. A record first beats the Ackermann diagonal here. The winner depends on the cutoff modulo twelve. |
| 32 | [J](478-diagonal.md) | The [unique unrestricted winner through 32](https://github.com/rain-1/lambweh/blob/ff068f95563ef36fb92cae45ece2788f7d494a36/reports/278-champion.md). It normalizes everywhere and scores on multiples of six and at three. |
| 33 | [D](283-minimum.md) | First genuine advantage from divergence. It [wins unrestricted through 35](597-frontier.md), beats $F_{\omega^2+\omega}$ eventually and diverges before weak head at every odd input from three. |
| 34 | [B](297-fixed.md) | Normalizes everywhere and wins the total race [through 35](488-jump.md). It beats $F_{\omega\cdot2}$ eventually. D and B both score exactly on multiples of six. |
| 36 | [Two simultaneous changes of leader](606-census.md) | D and B win unrestricted and total respectively at large cutoffs 0–3 modulo six. Delay and A take over at 4 and 5. All other programs eventually trail all four. |
| 37 | [Two-step reset P](596-pairs.md) | Normalizes everywhere and scores on even inputs. Its record eventually beats both B and A and loses to D. The [first eventual total improvement on B](606-census.md#minimum-lengths) costs **37** bits. |
| 37 | [Cascade](628-updates.md) | At cutoff N its record lies [strictly between consecutive iterates](628b-depth.md) of $G=F_{\omega^2+\omega+1}$ starting from N, with lower iteration count $\lfloor N/4\rfloor$. This is the least possible size to beat every fixed iterate of G in the unrestricted race. |
| 37 and 40 | [Clock and its delay](490-raised.md) | The running maxima exchange the lead twice every six inputs. The larger record exceeds N iterations of $F_{\omega^2+\omega}$ applied to the smaller record at all sufficiently large cutoffs N. |

The most instructive comparison is [three tiny variations](479-rounds.md). J feeds a result back as the next hierarchy level. At six it produces a number between $A(A(6))$ and $A(A(7))$, with $A=F_\omega$. At each positive multiple of six it fits between $A^{[n/3]}(n)$ and $A^{[n/3]}(n+1)$. B moves the original input inside an argument. D uses the current value there instead. The last change both strengthens the successful rounds and makes an infinite set of runs diverge.

**A running maximum still gives a partial order.** Among 7,362 distinct eventual record laws in the [strict atlas](226-records38.md), 27,093,848 pairs have an eventual strict winner, 1,871 trade wins forever and 122 alternate between ties and wins by just one side. [The pair table](../results/records38/incomparable.csv) preserves these distinctions. A sorted list is useful for browsing, but a position on it cannot prove that one function eventually wins.

## A map of fast growth

The next table is organized by **what changes during evaluation**. These are witnesses, with no global minimality claim. A shorter source can beat a longer one. In particular there are two very different ways to reach large ordinal scales. One builds a hierarchy explicitly. The other copies pieces of an application tree and requires an ordinal analysis to explain why it finishes.

### Programs that build stronger operations

| Bits | Mechanism | Quantitative result for the literal output index |
|---:|---|---|
| 44–46 | [Reset](491-reset.md), [swap](493-swap.md) or [feed back an answer](494-feedback.md) | From six, the strict records satisfy $H(n-1)<\mathrm{Reset}_{44}<R_{41}<\mathrm{Live}_{45}<\mathrm{Readout}_{46}<\mathrm{Feedback}_{46}<H(n)$. The [45-bit quadratic clock](173-quadratic.md) already lies between $H(n)$ and $H(H(n))$. |
| 47 | [Two copies of the previous operation](314-cut.md) | For $G=F_{\omega^{n-1}\cdot2}$, the index is strictly between $G(2n-1)$ and $G(2n)$ from 16. The same row is used at both endpoints. |
| 58 | [A third layer of operators](174-third.md) | Two strict sources bracket $T(n)$ for $T=F_{\omega^{\omega^\omega}}$. One lies between $T(n-1)$ and $T(n)$, the other between $T(n)$ and $T(T(n))$, from six. |
| 77, 81, 117 | [A tower whose height is an input](183-copy.md) | The first eventually beats each fixed row below $\varepsilon_0$ and stays below its diagonal. The second beats that diagonal from six. The [117-bit implementation](182-epsilon.md) computes it **exactly**, even at zero. |
| 87, 91 | [Restart the entire 77-bit program](318-restart.md) | From six, the 87-bit version lies between $n-1$ and n calls of $F_{\varepsilon_0}$ starting at n. The 91-bit variants beat $F_{\varepsilon_0+1}(n)$ from six. |
| 198, 238 | [Veblen indices](220-gamma.md) and [variable arity](221-arity.md) | Direct strict programs above $F_{\Gamma_0}(n)$ and the small Veblen diagonal respectively from two. Lower bounds, with exact rates open. |

All these examples are strict. For the $\varepsilon_0$ comparison let $\tau_0=1$, $\tau_{i+1}=\omega^{\tau_i}$ and $\varepsilon_0[n]=\tau_n$. In plain terms, the 117-bit program computes $F_{\tau_n}(n)$, increasing the height of the ordinal tower by one for every extra unit of input.

[Four more strict 45-bit programs](553-clock.md) beat R and lose to the quadratic clock. The comparison between two of the underlying operations can realize every primitive recursive pattern of winners with a suitable shared seed. [The complexity of the comparison](555-complexity.md) depends on which program is guaranteed to return numerals.

**What did exhaustive search teach us here?** At consecutive 45-bit ranks, `y h (y f) y` and `y h (f y) y` have the same outer loop. In the first, the argument rebuilds a function. In the second, a function produces a value. One eventually beats every fixed polynomial row in $\omega$ while the other has a primitive recursive bound. This [controlled comparison](493-swap.md) is a better test for a new automatic prover than simply recognizing a large output.

### The much shorter tree construction

The [61-bit program](355-lean.md) fits on two lines. [The 61-bit hydra](../output/pdf/hydra-61.pdf) develops the proof with diagrams and worked examples.

~~~text
P m       = m G m m m m
G g a b y = y g g a b y
~~~

The argument y regains control with two copies of g and another copy of itself. On the [tree representation](319-phase.md) an update can copy an ancestor along with unfinished work. Counting nodes will not explain termination. The [reserve argument](356-reserves.md) records how much future copying each part can support.

This program returns the identity at zero and a literal numeral $C_{p(n)}$ at every positive input. For the [project's Buchholz branch rule](352-branches.md), let $B_i=\psi_0(\Omega_i)$ for positive i and $E(i)=F^B_{B_i}(i)$. The rows ascend to $\psi_0(\Omega_\omega)$, with $B_2$ equal to Bachmann–Howard. These **numerical** comparisons depend on the chosen fundamental sequences. Matching ordinal names alone would be insufficient.

| Result | Evidence and scope |
|---|---|
| $p(2)>F_{16}(239)$ and $p(n)>F_N(N)$ for $N=n^{n^n}$ and $n\ge2$ | [Two fan applications](532-hydra.md) turn a block of operators into an iterator of the previous level. [Lean](../Church/HydraIteration.lean) |
| For $n\ge5$, every full normalization takes more than $F^B_{B_{n-4}+1}(n^n)$ ordinary β-contractions | [Generating the requested branch](533-branch.md) gives this bound and a larger one. At five it reaches $\varepsilon_0$, at six Bachmann–Howard, at seven $B_3$. [Lean](../OrdinalBridge/Bridge/Branch.lean) |
| $p(n)>F^B_{\mathrm{BH}}(n)$ for $n\ge6$, and eventually above every fixed row below $\psi_0(\Omega_\omega)$ | [New lower bound](533-branch.md), [Lean reduction](../Church/Two.lean), [ordinal interpretation](357-buchholz.md), [uniform comparison](358-uniform.md) and [endpoint theorem](../OrdinalBridge/Bridge/Endpoint.lean). |
| $E(n-4)<p(n)\le R_P(n)<E(4n-2)$ for $n\ge6$ | [The lower bound](533-branch.md) is checked in Lean. [The upper bound](538-first.md) combines a handwritten tree simulation and ordinal rank with checked local updates and arithmetic. Comparing $p(n)$ directly with $E(n)$ remains open. |
| For $5\le n\le9$ the output and shortest normalization length both exceed $E(n-3)$. At five both also beat $F^B_{\mathrm{BH}}(5)$ and $F^B_{\mathrm{BH}}(6)$. | [Seven nested constructors](549-seventh.md) via [two low frames](../Church/LowEntry.lean) and a [double restart](../Church/Seventh.lean). The compiler proof is partly handwritten. [Lean checks the exact numerical crossover](550-crossover.md) at ten for this expression. |
| For $i=n-4$ and $n\ge5$, the lower-bound program can iterate the row $D_0D_i^{[5]}0$ | [Five nested constructors](544-restart.md) via [waiting siblings](539-siblings.md) and [a stock of copies](543-fourth.md). The [restart and numerical separations](../Church/Restart.lean) are checked. The entire compiler argument is handwritten. A [different nested family](542-waiting.md) is verified from the literal source. |
| In a bounded model of adaptive calls, the least branch ceiling allowing a win at input $n\ge6$ is $B_n[n]$ | [Two calls suffice there](537-gap.md). Even the enlarged budget fails at $B_n[n-1]$. The theorem applies to numerical expressions. It leaves open how much the hydra can generate. [Lean](../OrdinalBridge/Bridge/Reset.lean) · [Two further exact cutoffs for siblings and copied contexts](541-compress.md) |
| Even with nested loops, a winning primitive needs at least $n$ consecutive leading $D_{n-1}$ inside $D_0$ when the leading indices are capped at $n-1$. | [Joint threshold and budget](548-width.md). [Combining exact folds](546-folds.md) breaks the old physical label bound. [Periodic copying](547-skip.md) regenerates long paths. Their interpretation as reusable ordinal operations is open. |
| Every fixed input has a finite normalization proof in Peano arithmetic, yet PA cannot prove there are arbitrarily large successful inputs | [The independence argument](360-pa.md) combines the growth bounds with an external proof-theoretic theorem. The entire independence claim has no Lean certificate here. |
| Spending four more bits can fix zero **or** raise the initial height from n to $n^n$ | [Two different 65-bit functions](359a-race.md). The first is strict. The second returns the identity at zero and wins against the 61-bit function, the strict 65-bit function and the strict 69-bit quadratic version [from four](538-first.md#two-consequences-for-shorter-clocks). The [strict 69-bit quadratic](355-lean.md) itself beats $E(n)$ from three. |
| There is an infinite chain of larger and larger functions inside a narrow interval | [The balanced hydras](364-family.md) at 68, 92, 119 bits and beyond are pairwise ordered from two. Any fixed finite initial stretch eventually lies between $E(n-4)$ and $E(n)$. |

The hydras make the distinction between **size**, **growth** and **difficulty of proof** especially stark. A direct 117-bit construction gives a clean exact diagonal. Explaining a much shorter copying program needed a tree machine, a termination invariant and a separate proof relating the machine to ordinal notation. We should preserve all three kinds of result.

## Where computability ends

**What can we fit below 80 bits?** A [76-bit program](560-supply.md) produces a combinatory basis. A [79-bit source](564-synthesis.md) supplies all the leaves in order and lets a compiler choose the parentheses. The [75-bit and 77-bit trees](573-vertex.md) go further. The source supplies the parentheses too. On input n, vertex n can represent any closed program, even when [the root has no full normal form](570-tree.md). Choosing an internal vertex still requires an external readout. We now know [every weak head case](575-root.md) and [the full domain](579-stream.md) of the 75-bit tree. Its only strict numerical answer occurs at two. A [79-bit variation](578-branch.md) actually selects a distant subtree but fully normalizes only at zero through three. The [unrestricted census](574-choices.md) puts the minimum for a source that returns every program at the root in **42–90**. For records beating every total computable function, the [new interval](597-frontier.md) is **36–90**.

**Can the choice repeat?** Two other 79-bit programs make [two long jumps](580-reverse.md) or follow [the same six edges arbitrarily many times](582-search.md). Both fully normalize only at 0, 1 and 2. A [127-bit selector](581-binary.md) can follow independent binary choices, with exact cost $8+12n-3\,\mathrm{popcount}(n)$ β contractions to the payload.

**Can we use the surviving arguments?** The [reverse jump](584-reverse-stack.md) can read a sequence of instructions from a specially prepared seed. Generating that seed within the bit budget remains open. On the other route [every fixed leaf controller](585-fibonacci-stack.md) admits only logarithmically many numeral answers through X.

**Can a single source reproduce an entire function?** Yes, in [90 bits](586-shortfold.md). For any closed P the [compiler](../short586.py) chooses positive a and b so that input $a+bj$ returns $P\,C_j$ for every $j\ge0$. This even preserves the distinction between divergence at the head and divergence under a lambda. We got the new program W from the old U by exchanging two arguments. The [difference is provable](587-extension.md). If U returns even one numeral at an input of at least nine in a progression, it returns every closed term somewhere on that progression. In particular it cannot return zero throughout. [One compiler](591-duet.md) can set the two programs’ full-normalization domains independently on the very same progression.

**How did we get there?** The [98-bit construction](583-relay.md) counts the pairs of unused leaves and recovers n from the binary length of the count. Given any closed P, the [compiler](../relay583.py) finds positive a and b so that on input $a+bj$ the source returns $P\,C_j$ for every $j\ge0$. At the same inputs the 90-bit enumerator always reaches a weak head, and fully normalizes exactly when $P\,C_j$ does. So its full-normalization domain contains a copy of every computably enumerable set along an arithmetic progression.

The [direct push method](559-budget.md) for a particular binary fold needs at least 80 bits even if the instructions can use the numeral. Earlier examples include a [77-bit attempt](556-seed.md) that diverges on every input from twenty, the [actual application order of the 79-bit source](567-direct.md) and a [local bit reader](563-neighbours.md).

Here are the short universal constructions, with their jobs separated. [The universality survey](530-enumerators.md) compares eight constructions, their address costs and their proofs.

| Bits | What we can prove |
|---:|---|
| [90](586-shortfold.md) | The swapped source W simulates every Church-input program on a progression. [Direct compiler](../short586.py) |
| [90](551-wire.md) | Every closed P is selected in every sufficiently large interval $(N,N+6N^{13/24}]$. [Interval proof](554-density.md) · [Selector](552-fold.md) · [Address compiler](../wire551.py) · [Reading code from neighbouring leaves](590-dictionary.md) |
| [93](499-shorter.md) | For any closed term P we can compute an n such that $U C_n=_\beta P$. The number of binary digits of n is at most linear in the size of an SK expression for P. |
| [94](496-fold.md) | Same guarantee with a different continuation. The compiler expands a Jot one into six digits instead of thirteen. |
| [98](583-relay.md) | Counting unused pairs gives a second direct simulator on progressions. [Joint compiler with W](591-duet.md) |
| [127](581-binary.md) | Every program occurs on a fixed binary suffix. Selection uses $8+12n-3\,\mathrm{popcount}(n)$ β contractions before running the payload. |
| [157](492-universal.md) | Direct Jot enumeration except at address one. The largest numeral index is still **two at input 2,097,150**. It eventually exceeds every computable bound. |
| [161](530-enumerators.md#a-161-bit-exact-jottary-evaluator) | The exact Jottary address convention on **every** input, obtained in this review by changing one seed. Checked against all 511 Jot words through length eight. |

The most important word is **record**. A total program cannot return a value larger than every computable function eventually. Its own output plus one would refute that. Here a finite set of computations contains some that never finish. We can keep improving a lower estimate by running them in parallel, but there is no general test for when the last improvement has arrived. For an enumerator the exact record is as hard to compute as the halting problem. This is a different phenomenon from climbing to a larger computable ordinal.

**How much of this was known?** [Classical λ-enumerators](https://doi.org/10.1017/S0956796800000356) already use a single Church numeral. [Borner's Jottary](https://text.marvinborner.de/2023-10-05-15.html) already uses the direct numbering of the 157-bit construction. The result worth presenting is the small decoder, the synthesized instruction and the quantitative bound on addresses. [The 162-bit BLC interpreter](https://github.com/a9lim/blam#readme) has to parse a specified stream. Comparing 90 with 162 as competing records would change the problem. Historical priority for the single-numeral size is open.

There is an unexpected limit on what the charts can say. [A 99-bit variant](530-enumerators.md#a-separation-invisible-even-to-full-normalization) agrees with the 90-bit W on **every full normal form and every failure to normalize**. It reaches a lambda immediately on every input, so it cannot enumerate a term with no weak head. Even perfect full-normalization data would fail to separate them. This is a reason to keep Lambweh's weak-head techniques alongside Church Growth's numerical ones.

## How much of the space do we understand?

| Question | Strongest complete range here | Next boundary |
|---|---|---|
| Exactly which inputs normalize? | [Through 29 bits](23-census.md). Of 353,623 programs, 352,805 normalize everywhere, 663 nowhere and 155 on a nonempty proper initial segment. | Examples with [recovery after failure](08-gaps.md) and [arbitrarily many isolated failures](527-slot.md) show how domains become more complicated. |
| Does every input produce a numeral? | [Through 41](213-finish41.md). **58,559,034** yes and **467,480,935** no among **526,039,969** sources. | [25, 485 and 1,169 open](274-demand-race.md) at exactly 42, 43 and 44 bits respectively. A single wrong-shaped normal form suffices for no. |
| Compare every pair of strict records | [Through 37](226-records38.md), all 5,305,195 sources placed. | Through 38, 9,688,096 of 9,688,712 placed. [616](../results/records38/frontier.csv) still need comparisons. The winner is known independently. |
| Could a strict 42-bit program beat R? | Every established strict 42-bit source is eventually below R in [the audit](267-record-race.md). | **[Eight](../results/demand-pending.csv)** of the 25 unresolved sources lack a sufficient conditional ceiling. The others cannot change this championship. |
| Which unrestricted records are largest? | [Through 36](606-census.md). D and Delay alternate in first place among 24,325,850 sources. B and A trade third and fourth. | At 37 [Cascade beats Clock](631-frontier.md). The [latest replay](645-frontier.md) leaves [two open comparisons](../results/round645/open37.csv) against Cascade and [17 possible total rivals](../results/round645/total37.csv) to P. |
| Can a single numeral select every closed term? | No [through 41](574-choices.md) by exhaustive exclusion. Yes at [90](552-fold.md). | **42–90**. [All seven exclusions](574-choices.md#every-remaining-source-at-41) |
| Can one progression simulate a whole program? | No through 41, since this would imply enumeration. Yes at [90](586-shortfold.md). | **42–90**. [The other 90-bit enumerator cannot do this](587-extension.md). |
| Can a record beat every total computable function? | No [through 36](606-census.md), by a common computable upper bound. Yes at [90](551-wire.md) by construction. | **37–90** is the interval for the minimum. The exhaustive screen at 38–46 does not close any intervening size. |

### What the eleven-billion-program search actually bought

The [screen](489-wild.md) visited all **11,777,147,297** closed sources at 38–46 bits. It retained 300,660,589. Of these, 234,454,715 already had a shorter β reduct. Two follow-up lists answer different questions.

* A higher-order test selected **33,270** sources for studying iteration over functions. [2,543](../results/wild/review.csv) await review. The strict 42-bit challengers have **zero** overlap with this list.
* **65,055,964** retained sources had neither a shorter reduct nor a recognized numerical route. This is the **unrouted pool**. The [last prover round](521-erasure.md) left 18,536,163 without an exclusion from universal record growth.

**A result of this review.** Joining that second list with the strict census removes **164,475 more**. For a strict program, run it to completion at each input through N and take the maximum. That algorithm always terminates, giving a computable record whatever the actual rate of growth. We need no estimate of the runtime or the size of the answers.

| Exact bits | Entering this comparison | Already proved strict | Left by this test |
|---:|---:|---:|---:|
| 38 | 179 | 1 | [178](../results/overview529/after529-38.csv) |
| 39 | 349 | 3 | [346](../results/overview529/after529-39.csv) |
| 40 | 941 | 11 | [930](../results/overview529/after529-40.csv) |
| 41 | 2,408 | 39 | [2,369](../results/overview529/after529-41.csv) |
| 42 | 747,664 | 26,153 | 721,511 |
| 43 | 1,383,912 | 47,627 | 1,336,285 |
| 44 | 2,585,221 | 90,641 | 2,494,580 |
| 45–46 | 13,815,489 | No strict census applied | 13,815,489 |
| **Total** | **18,536,163** | **164,475** | **18,371,688** |

[Counts by strict verdict](../results/overview529/summary.csv) · [Excluded ranks](../results/overview529/strict.csv.gz) · [Reconciliation and list generator](../overview529.py)

The **616** missing strict comparisons and the **179** earlier 38-bit candidates shared exactly **one** source, rank 32819659. Proving its record computable leaves its precise place in the growth order open. It stays in the atlas queue. The 178 others all have a counterexample to strictness. None is thereby proved to have an undecidable domain.

All **25** open 42-bit strict questions are in the unrouted pool, including all eight possible challengers. A search restricted to the separate higher-order selection would have missed every one. Only strict positives were removed here. The survivors can include programs with other known computable bounds. For instance, [row 38 at 42 bits](239-feedback.md) has a separate all-input normalization proof despite its open strict status. At 38–41 bits the [37-bit methods](614-frontier.md#which-arguments-transferred) subsequently removed 129 of the 3,823 survivors above, leaving [3,694](../results/round614/remaining.csv) in this subset. The [next round](620-frontier.md#how-the-proofs-transfer) removed 79 more, leaving [3,615](../results/round620/remaining.csv). A [further 18 bounds](626-frontier.md#transfer-and-replay) left [3,597](../results/round626/remaining.csv). [Eleven more](631-frontier.md#standings-and-transfer) left [3,586](../results/round631/remaining.csv). [Three new transfers](636-frontier.md#standings-and-transfer) leave [3,583](../results/round636/remaining.csv). Neither [round 640](640-frontier.md#standings-and-replay) nor [round 645](645-frontier.md#standings-and-replay) found additional matches. At 42–46 the deeper rounds have yet to run across the whole pool. These counts measure the state of specific tests. They cannot be treated as counts of genuinely universal programs.

### Which proof techniques earned their keep?

The [prover guide](provers/README.md) organizes the early algorithms. The main lesson of the [independent comparison](521-erasure.md) on 5,089 particularly hard survivors is that a clearance count in a fixed sequence can hide a useful method. Here “exclusive” means the other five methods all abstained on that source.

| What the prover tracks | Successes | Exclusive |
|---|---:|---:|
| [Remainders of generated counts and captured constants](522-capture.md) | 675 | 645 |
| [Projection clocks](526-square.md) | 239 | 108 |
| [Lazy recursive grammars](524-algebra.md) | 222 | 185 |
| [Which argument slot survives](527-slot.md) | 168 | 37 |
| [The stack of pending arguments](523-force.md) | 89 | 41 |
| [All possible survivors](525-survive.md) | 9 | 7 |

Their union covered 1,208. [A seventh argument](528-triangle.md) added four. This is a selected population. The rates do not estimate success on a random BLC program. The two highest exclusive counts suggest a specific combination to try next. Track how a count changes modulo small integers, and follow a recursive argument only on the residue classes where some later application actually uses it.

## What connects the two projects?

[Lambweh's closed census](https://github.com/rain-1/lambweh/blob/ff068f95563ef36fb92cae45ece2788f7d494a36/paper/frontier.md) charges for the whole source and measures the unshared bit length of **any** full normal form. It lists 5,255 unresolved normalization questions through 50 bits, ten through 47. Church Growth charges for an operator, supplies infinitely many inputs for free and asks a uniform question. Three connections have proved especially useful.

1. **Proof reuse.** Closed-term divergence can settle a Church counterexample. An all-input invariant can explain many closed instances at once. The [transfer experiments](166-through50.md) and the [32-bit proof](478-diagonal.md) go in opposite directions.
2. **The same machine with different parameters.** The [hydra family](364-family.md) explains five [Patcail terms](365-patcail.md). Our 87-bit closed source starts a two-copy machine at height 16 and base two. Patcail's 90-bit source starts a three-copy machine at height four and base two. [Lean proves the first wins](../OrdinalBridge/Bridge/Gap.lean). The 87-bit **function** in the table above is a separate program.
3. **A common growth scale.** Let $B(t)$ be closed BBλ with at most t source bits, and $D_W(k)=R_W(2^k-1)$ for the swapped 90-bit enumerator. The [progression argument](592-overhead.md) gives $B(t)\le D_W(t+c)$ for a fixed c. Once a normalizer is encoded, every additional source bit costs at most one more address bit in this budget. The [reverse construction](530-enumerators.md#a-quantitative-bridge-to-lambweh) gives $5D_W(k)+6\le B(5k+171)$. The constants leave the same-budget comparison open.

## Research priorities

| Priority | Research question | What would count as progress? |
|---|---|---|
| **1. Shorten the universal source** | Can we go below [90 bits](552-fold.md)? | Generate the [grouping rule](563-neighbours.md#a-universal-schedule-made-of-local-bit-reads) internally, or find a way for the leaves themselves to delay application. The [80-bit obstruction](559-budget.md) gives a reason to try an encoded continuation instead of direct pushes. Check how the initial leaves select an address. Track the cost of addressing the identity alongside source length, using the [direct receiver](551-wire.md) as a baseline. |
| **2. Raise the lower bound** | Can a 37-bit record beat every total computable function? | The [two without ceilings](../results/round645/open37.csv) are exactly the remaining challengers to Cascade. At 13772261 the [even record loses](650-frontier.md), leaving inputs one and five modulo six. At 17237989 can we extend the [two alternating seeds](646-offsets.md) to arbitrary levels? |
| **3. Finish the next strict championship** | Does 42 bits change the winner? | For [each of the eight](../results/demand-pending.csv), find one failure, a conditional growth ceiling or an explicit competing recurrence. This could settle the winner while other strict verdicts remain open. |
| **4. Explain the copying law** | Why does one more ancestor change the difficulty so sharply? | Try to generate [the specific branch required at input n](537-gap.md), tighten the 61-bit upper bound, compare the 61- and 68-bit programs at equal input, and attack the [76-bit open case](361-j.md) with its base fixed at two. A theorem in the arity and copy count would apply beyond all three. |
| **5. Measure discovery, not just coverage** | Which mathematical ideas carry over to unfamiliar programs? | Freeze the current proof portfolio before testing it on the 42–44-bit survivors. Record CPU time, exclusive successes, size of certificates and checking time. Keep a test set of related programs grouped by family so small rewrites cannot leak into both sides. |

The most promising split is to **search for a smaller record program without requiring it to interpret everything**, while using exact enumerators as a source of positive controls and proofs. The 102-bit example shows why. Alongside that search, the 61-bit theorem is the result I would lead with for readers interested in computable fast growth and proof theory.

### Reproduce this review

Run the following from the repository root with Python 3.10 or later and the tracked archives. The full demand audit also uses C++17.

~~~sh
python3 -B overview529.py
python3 -B overview529.py --remaining 42 --limit 10
python3 -B record_race.py --csv | cmp - results/record-race.csv
python3 -B demand_race.py --pending | cmp - results/demand-pending.csv
python3 -B demand_race.py
python3 -B enumerators530.py
~~~

[The reconciliation](../overview529.py) uses literal BLC at 38 and the common zero-based closed-source rank at 39–44. It checks the later decisions overriding the packed archive's original open entries. It reconstructs the [atlas](../results/records38/laws.csv) totals and [method overlaps](../results/round521/summary.csv), checks the saved exclusions and small surviving lists, and leaves the historical archives unchanged. Use `--save` to rebuild only the derived files. The two comparison outputs reproduced byte for byte. This reuses the archived proofs and does not repeat the eleven-billion-source enumeration or rebuild Lean. See [the companion note](530-enumerators.md#replay-and-limits) for the universal program checks.
