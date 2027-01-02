# Church Growth

**[40 bits for a total program above $F_{\omega^2+\omega}$](reports/686-reverse.md)** · [228 more classifications](reports/687-blocks.md) · [Updated queues](results/size687)

Reversing the last two operands of the 40-bit mixed program produces MX. It eventually beats every fixed number of calls to that row even on the two progressions where it returns a function.

**[35–40 bits · 1,810,881 feedback programs](reports/683-search.md)** · [A total 40-bit program at the third diagonal](reports/684-mixed.md) · [Eight programs compared](reports/685-bands.md)

Changing the last occurrence of the growing seed to the original input costs a bit and loses a diagonal. The full answer still beats every fixed iterate of $F_{\omega\cdot3}$ eventually, including when it returns a function.

**[Exactly 33 bits for a full round of Ackermann calls](reports/681-ladder.md)** · [33-bit census](reports/678-census.md) · [14 possible rivals](results/size678/rivals.csv)

H₁ beats every shorter eventually total program on both parities. Its whole output fits strictly between $F_{\omega+1}(n)$ and $F_{\omega+1}(n+1)$ on a tail. The minimum for beating $F_{\omega\cdot2}$ remains 33 or 34 bits.

**[Full normal-form size champions through 32 bits](reports/677-podium.md)** · [The 31-bit quadratic program](reports/672-short.md) · [The perpetual runner-up](reports/676-swap.md) · [All 79 challengers](results/size677/rivals.csv)

P wins on large even inputs and J wins on large odd inputs. Swapping the two operands in J gives S, which takes second place on both parities despite returning a numeral only at zero. At a 31-bit budget the new program Q wins on odd inputs.

**[Tromp’s 29 bits versus our 30](reports/671-tromp.md)** · Tromp wins on large odd inputs. The 30-bit program wins on large even inputs. Pairing levels gives the missing odd bound.

**[Every program through 32 bits compared with $F_{\omega^2}$](reports/670-square.md)** · [All 427 decisions](results/size670/ledger.csv) · [The second copy sorts an entire stack](reports/669a-stack.md) · [Original list of 79 rivals](results/size670/rivals.csv)

Of 2,148,823 closed programs through 32 bits, 2,141,844 normalize on all sufficiently large Church inputs. Every one of those has full normal-form size eventually below $F_{\omega^2}$. The shortest program beating that target now costs between 33 and 41 bits.

**[The 30-bit winner depends on parity](reports/666-champions.md)** · [The moving-base proof](reports/664-knots.md) · [All exceptional sources](results/size666/ledger.csv) · [Earlier queue](results/size666/remaining.csv)

The 29-bit champion wins on large odd inputs. A 30-bit program wins on large even inputs by rebuilding its hierarchy every two calls. Its largest answers have just one leading binder.

**[Full normal-form size champions through 29 bits](reports/660-champions.md)** · [Every winning program](results/size652/champions.csv) · [The six above Ackermann](reports/652-size.md) · [Proof of the winning growth rate](reports/653-exchange.md) · [Earlier queue](reports/657-readout.md)

With free Church inputs and finitely many failures allowed, we compare every output at the same input. The first six programs above the Ackermann diagonal all cost 29 bits. The largest of them never returns a numeral on positive inputs.

**[Eventual totality and normal-form size](reports/651-holes.md)** · [The original size atlas](reports/24-strata.md) · [Pointwise comparisons and running records](reports/651-holes.md#what-changes-with-the-scoring-rule)

**[Start here · The state of Church Growth](reports/529-state.md)** · [Interactive comparison (download HTML)](https://github.com/rain-1/church-growth/raw/refs/heads/main/growth-map.html) · [Growth tables](reports/529-state.md#a-map-of-fast-growth) · [Champions](reports/529-state.md#which-programs-win) · [What remains open](reports/529-state.md#research-priorities)

**[The two 37-bit challengers · A growing row index and two exceptional diagonals](reports/650-frontier.md)** · [Input checker](frontier650.py) · [Replay](reports/650-replay.txt)

[Two alternating seeds](reports/646-offsets.md) · [Two protected levels](reports/646b-loss.md) · [Growth on the even tail](reports/647-even.md) · [A partial evaluator for squaring](reports/648-odd.md) · [Two countdowns in the argument swap](reports/649-swap.md)

**[Previous census · Two challengers to Cascade at 37 bits](reports/645-frontier.md)** · [The two](results/round645/open37.csv) · [17 possible total rivals to P](results/round645/total37.csv) · [Proof ledger](results/round645/ledger.csv) · [Replay](reports/645-replay.txt)

[The last copy in the permutation of Cascade](reports/641-survivor.md) · [A square pays for every descent](reports/642-even.md) · [Self-application at a moving index](reports/643-gap.md) · [A gap between powers](reports/644-square.md) · [The fourth call crosses the boundary](reports/644b-boundary.md)

**[Earlier round · Four challengers to Cascade at 37 bits](reports/640-frontier.md)** · [The four](results/round640/open37.csv) · [17 possible total rivals to P](results/round640/total37.csv) · [Proof ledger](results/round640/ledger.csv) · [Replay](reports/640-replay.txt) · [103 closed-term decisions in Lambweh](https://github.com/rain-1/lambweh/blob/master/reports/280-guards.md)

[Descent through a growing number of levels](reports/637-descent.md) · [A moving boundary in a table of reversals](reports/638-fixed.md) · [Two independently varying heights](reports/639-gap.md) · [A third call turns the jump into a numeral](reports/639b-return.md)

**[Earlier round · Five challengers to Cascade at 37 bits](reports/636-frontier.md)** · [The five](results/round636/open37.csv) · [18 possible total rivals to P](results/round636/total37.csv) · [Proof ledger](results/round636/ledger.csv) · [Three more ceilings at 39–41](results/round636/transfer.csv) · [Replay](reports/636-replay.txt)

[Swapping Cascade's arguments](reports/632-mixed.md) · [Two levels per call](reports/632b-even.md) · [A numeral that forces divergence](reports/633-fixed.md) · [Two more copies of H](reports/634-more.md) · [A countdown that jumps at two](reports/635-square.md) · [When one tower is two levels taller](reports/635b-gap.md)

**[Earlier round · Cascade beats Clock at 37 bits](reports/631-frontier.md)** · [The four-step return](reports/628-updates.md) · [Exact growth and a new 37-bit minimum](reports/628b-depth.md) · [Seven challengers then](results/round631/open37.csv) · [22 possible total rivals to P](results/round631/total37.csv) · [Proof ledger](results/round631/ledger.csv) · [Replay](reports/631-replay.txt)

[A period that grows with the input](reports/627-periods.md) · [Exchanging two factors](reports/629-fixed.md) · [A surviving application and automatic period refinement](reports/630-more.md) · [Aligning two towers](reports/630b-aligned.md) · [A three-element algebra](reports/630c-degree.md)

**[Earlier round with 14 challengers at 37 bits](reports/626-frontier.md)** · [Clock's shortlist](results/round626/open37.csv) · [28 possible total rivals to P](results/round626/total37.csv) · [Proof ledger](results/round626/ledger.csv) · [18 more ceilings at 41](results/round626/transfer.csv) · [Replay](reports/626-replay.txt)

[A square fails on odd multiples of three](reports/621-strip.md) · [Four updates and a period that survives growing operators](reports/622-updates.md) · [Two wrappers on the stack](reports/623-fixed.md) · [A power-of-two domain](reports/624-more.md) · [An operator acting on its own constructor](reports/625-classes.md)

**[Earlier round with 25 challengers at 37 bits](reports/620-frontier.md)** · Both regenerating towers lose to Clock. [The 25](results/round620/open37.csv) · [61 possible total rivals to P](results/round620/total37.csv) · [Proof ledger](results/round620/ledger.csv) · [79 more ceilings at 40–41 bits](results/round620/transfer.csv) · [Replay](reports/620-replay.txt)

[Two towers that grow back at the bottom](reports/615-towers.md) · [The diagonal erased three times](reports/616-fixed.md) · [Three ways back to a numeral](reports/617-nested.md) · [What a second probe can see](reports/618-probes.md) · [A diagonal with a growing base](reports/619-diagonal.md)

**[Earlier round with 44 challengers at 37 bits](reports/614-frontier.md)** · 59 new computable ceilings and 27 sharper bounds. [Clock's shortlist](results/round614/open37.csv) · [81 possible total rivals to P](results/round614/total37.csv) · [All proofs by source](results/round614/ledger.csv) · [129 more ceilings at 41](reports/614-frontier.md#which-arguments-transferred) · [Replay](reports/614-replay.txt)

[One hit in six](reports/607-fixed.md) · [An Ackermann diagonal](reports/608-demand.md#a-hidden-ackermann-diagonal) · [The level of an argument](reports/609-arguments.md) · [Counting surviving copies](reports/610-copies.md) · [Two paths into a loop](reports/611-wrappers.md) · [A four-bit probe reveals a self-power](reports/612-guards.md)

[The last hit at fourteen](reports/613-powers.md) · [Two integers for a suspended operation](reports/613-words.md) · [Five numerical bounds](reports/613-budgets.md) · [The extra hit at 35](reports/613-counter.md)

**[The first four places through 36 bits](reports/606-census.md)** · Among 24,325,850 programs, two pairs change leaders at the same cutoffs. [The 71 contenders](results/round606/ledger36.csv) · [Minimum lengths](reports/606-census.md#minimum-lengths) · [Earlier 130 unrestricted comparisons](results/round606/open37.csv) and [146 possible total rivals](results/round606/total37.csv) at 37 · [Replay](reports/606-replay.txt)

[The duplicator that waits until sixteen](reports/599-fixed.md) · [A total rival to B](reports/600-wide.md) · [Twelve feedback updates](reports/601-applications.md) · [Testing a function with fresh variables](reports/602-returns.md) · [The extra binder](reports/603-padded.md) · [A parity table finds a loop](reports/604-reversed.md) · [When two unfinished histories meet](reports/605-history.md)

**[The first two places through 35 bits](reports/597-frontier.md)** · D wins unrestricted among 13,177,198 sources. B wins among total programs. [A 37-bit total program that beats B](reports/596-pairs.md) · [A three-step cycle with divergence on one residue](reports/598-wheel.md) · [Earlier queue of 174 at 36–37 bits](results/round597/open.csv) · [Replay](reports/597-replay.txt)

**[All 21 final candidates at 35 bits](results/round597/profiles35.csv)** · [Forced copies](reports/593-self.md) · [Returns with growing exponents](reports/594-fix.md) · [The binary tree that earns nothing](reports/595-iterate.md) · [Which proofs transferred?](reports/597-frontier.md#which-certificates-give-quantitative-information)

**[Two kinds of universality in 90 bits](reports/530-enumerators.md)** · [Eight constructions compared](reports/530-enumerators.md#which-construction-to-use) · [One address bit per program bit, after a fixed cost](reports/592-overhead.md) · [Checks](enumerators530.py) · [Replay](reports/530-replay.txt)

**[Swap two arguments to simulate every Church program in 90 bits](reports/586-shortfold.md)** · [Why the original 90 bits cannot do this](reports/587-extension.md) · [Two independent normalization domains on the same inputs](reports/591-duet.md) · [Compiler](short586.py) · [Joint compiler](duet591.py) · [Replay](reports/587-replay.txt)

**[A programmable stack after the 79-bit jump](reports/584-reverse-stack.md)** · [A sparse-answer theorem for the other jump](reports/585-fibonacci-stack.md) · [Self-reading instructions](reports/590-dictionary.md) · [Divergence in residues two and three](reports/588-first.md) · [Divergence in residues zero and one](reports/589-first.md) · [Corrected odd-input proof](reports/582-search.md#the-first-choice)

**[Every Church-input program on an arithmetic progression](reports/583-relay.md)** · A 98-bit source returns the chosen computation directly. The original 90 bits reproduce its full-normalization domain. [Address compiler](relay583.py) · [Two long jumps in 79 bits](reports/580-reverse.md) · [A repeating six-edge route](reports/582-search.md) · [A 127-bit selector with exact β cost](reports/581-binary.md) · [Tests](test_relay583.py) · [Replay](reports/583-replay.txt)

**[Every input of the 75-bit tree](reports/579-stream.md)** · Internal vertices cover all closed programs, yet the root returns a Church numeral only at input two. [Weak heads](reports/575-root.md) · [A 79-bit jump and a tower at three](reports/578-branch.md) · [The sharp 204-leaf cutoff](reports/576-selector.md) · [A test for short generators](reports/577-shrink.md) · [Replay](reports/579-replay.txt)

**[A full enumerator needs at least 42 bits](reports/574-choices.md)** · All 526,039,969 closed sources through 41 bits are excluded. [The seven final cases](reports/574-choices.md#every-remaining-source-at-41) · [Two probes](reports/568-tail.md) · [A 2,650-digit size, then divergence](reports/569-middle.md) · [Two counters](reports/571-counters.md) · [Proof ledger](results/choice574/decisions.csv) · [Replay](reports/574-replay.txt)

**[A 75-bit tree can hide any program under a normalizing root](reports/573-vertex.md)** · Two programs build their own application trees. Vertex n on input n can represent every closed term. The root gives a different answer. [The 77-bit tree and its five root cases](reports/570-tree.md) · [Address compiler](vertex573.py)

**[The exclusions through 40 bits](reports/565-observe.md)** · [When a program cannot inspect its argument](reports/562-front.md) · [How quickly an argument must be exposed](reports/566-exposure.md) · [Replay](reports/562-replay.txt)

**[Five neighbouring leaves can spell S or K](reports/564-synthesis.md)** · A 79-bit program produces a row of arguments that can express every closed term if we supply the parentheses. With its own grouping it [jumps to 131,081 bits at input four and diverges from six](reports/567-direct.md). [A second construction reads an address bit in 48 leaves](reports/563-neighbours.md).

**[A 76-bit program that produces a complete basis](reports/560-supply.md)** · Apply its answers at zero and two to one another and you can express every closed term. Swapping two arguments breaks the construction. [The compiler](supply560.py) · [Why the direct fold needs 80 bits](reports/559-budget.md) · [A 77-bit divergence proof](reports/556-seed.md)

**[The original enumeration sieve](reports/561-census.md)** · The first search excluded 152,937,208 closed programs through 39 bits. [The 501 candidates before the next round](results/choice561/remaining.csv) · [What the input supplies](reports/557-fold.md) · [The two-capture lemma](reports/558-basis.md) · [Replay](reports/556-replay.txt)

**[A 90-bit universal lambda program](reports/551-wire.md)** · Our shortest enumerator. One Church numeral can select any closed term, including a diverger. A [new interval bound](reports/554-density.md) puts every fixed target within $6N^{13/24}$ inputs after every sufficiently large N. [How the decoder works](reports/552-fold.md) · [Compiler](wire551.py) · [Replay](reports/551-replay.txt)

**[Four strict 45-bit programs](reports/553-clock.md)** · Self-application and feedback can trade the lead in any prescribed primitive recursive pattern, even on running maxima. [Which record eventually wins?](reports/555-complexity.md) · [Automatic comparison](clock553.py)

**[Two low positions can store two high constructors](reports/549-seventh.md)** · At input five, both the 61-bit hydra’s output and the shortest normalization length exceed $F_{\mathrm{BH}}(6)$ under our branch convention. The new lower bound beats $E(n-3)$ for $5\le n\le9$. [Lean checks the exact crossover](reports/550-crossover.md). The [compiler](hydra_seventh.py) argument combines checked lemmas with a handwritten proof. The same-input Buchholz diagonal remains open. [Reversible folds](reports/546-folds.md) · [Repeated crossings](reports/547-skip.md) · [Limits of iteration](reports/548-width.md) · [Replay](reports/546-replay.txt)

**[A copied parent can restart a whole collapse](reports/544-restart.md)** · For $i=n-4$, a five-node operator reaches the row $D_0D_i^{[5]}0$ with the full iteration budget. [Lean checks the restart and numerical gains](Church/Restart.lean). The full compiler argument is handwritten. [A separate nested family proved from the literal term](reports/542-waiting.md) · [Two exact cutoffs](reports/541-compress.md) · [Independent replay](reports/539-replay.txt)

**[What would it take to beat the Buchholz diagonal?](reports/537-gap.md)** · The 61-bit hydra now satisfies $E(n-4)<p(n)<E(4n-2)$ for $n\ge6$. At six, even the shortest full normalization exceeds 46,656 iterations of the Bachmann–Howard row from 46,656. [Lean lower bound](reports/533-branch.md) · [Partly formalized upper bound](reports/538-first.md) · [Limits of two methods](reports/535-obstruction.md) · [Five moves](reports/536-five.md) · [Exact threshold for adaptive calls](OrdinalBridge/Bridge/Reset.lean) · [Replay](reports/533-replay.txt). The same-input comparison for the program remains open.

**[The 61-bit hydra](output/pdf/hydra-61.pdf)** · Working paper 03. How two copies build a hierarchy at input two and force every full normalization past repeated Bachmann–Howard calls at seven. [New results and proofs](reports/532-hydra.md) · [Lean replay](paper/61/README.md) · [Download the source package](https://github.com/rain-1/church-growth/raw/refs/heads/main/output/pdf/hydra-61-source.zip)

**[A 93-bit lambda enumerator](output/pdf/enumerator-93.pdf)** · Working paper 02. Every fixed closed program occurs within a sublinear interval after every sufficiently large input. [The proof in Markdown](reports/531-enumerator.md) · [Two address compilers and replay](paper/93/README.md) · [Download the source package](https://github.com/rain-1/church-growth/raw/refs/heads/main/output/pdf/enumerator-93-source.zip)

**[Matching the archives](reports/529-state.md#what-the-eleven-billion-program-search-actually-bought)** · 164,475 more exclusions from universal record growth. [178 left at 38](results/overview529/after529-38.csv) · [346 at 39](results/overview529/after529-39.csv) · [930 at 40](results/overview529/after529-40.csv) · [2,369 at 41](results/overview529/after529-41.csv) · [Counts through 44](results/overview529/summary.csv) · [Reproduce](overview529.py)

**[Which arguments survive erasure?](reports/521-erasure.md)** · 1,212 earlier exclusions from the 38–41-bit unrouted pool. [Previous counts](results/round521/frontier.csv) · [Six-way comparison](results/round521/summary.csv) · [Feature controls](results/round521/controls.csv)

[Towers on odd inputs, divergence on even ones](reports/522-capture.md) · [Exactly three failures](reports/527-slot.md) · [Five ordered running maxima](reports/528-triangle.md) · [Square times](reports/526-square.md) · [Passing the stack](reports/523-force.md) · [Lazy grammars](reports/524-algebra.md) · [Protected arguments](reports/525-survive.md)

[What if the transition builds a new operator?](reports/514-operators.md) · 5,215 earlier exclusions. [38-bit starting list](results/round514/after520-38.csv) · [39](results/round514/after520-39.csv) · [40](results/round514/after520-40.csv) · [41](results/round514/after520-41.csv) · [Previous counts](results/round514/frontier.csv) · [Five-way comparison](results/round514/summary.csv) · [Feature controls](results/round514/controls.csv)

[A tower of 28 threes on exactly one input](reports/519-maps.md) · [A triangular clock](reports/515-factory.md) · [Induction on new operators](reports/516-alternate.md) · [Demanded calls](reports/517-demand.md) · [Synthesizing closure grammars](reports/518-flow.md) · [Protecting an argument](reports/520-seal.md)

[Earlier counter experiments](reports/507-counter.md) · 2,601 exclusions including [a three-cycle inside a four-cycle](reports/513-repeat.md). [Previous comparison](results/round507/summary.csv) · [38-bit starting list](results/round507/after513-38.csv) · [39](results/round507/open39.csv) · [40](results/round507/open40.csv) · [41](results/round507/after513-41.csv)

[Compiling new operators](reports/508-peel.md) · [Two grammars for one loop](reports/509-residue.md) · [A self-refilling counter](reports/510-orbit.md) · [Three strictly ordered 38-bit records](reports/511-clearing.md) · [Divergence after an argument swap](reports/512-strip.md)

[Previous round with 719,488 exclusions](reports/501-round.md) · [Earlier 38-bit proof matrix](results/round501/matrix38.csv)

[Three programs that agree at 65,536](reports/502-frames.md) · [Synthesizing application tables](reports/503-guarded-tables.md) · [Two clocks in one iterator](reports/504-transport.md) · [Counting through unbounded stacks](reports/505-blocks.md) · [Triangular self-application](reports/506-triangular.md)

**[A 93-bit program whose record beats every computable function](reports/499-shorter.md)** · [Why the selected program must know its own address](reports/496-fold.md) · [Compiler checks](fold499.py)

**[Searching the 65,055,964 previously unclassified programs](reports/495-unrouted.md)** · [Earlier 955 at 38 bits](results/unrouted/remaining38.csv) · [Original open lists through 46 bits](residual495.py) · [A 38-bit program with period 60](reports/498-period.md) · [How eight enormous outputs simplify](reports/500-eight.md)

**[11,777,147,297 closed programs screened at 38–46 bits](reports/489-wild.md)** · [Counts](results/wild/summary.csv) · [2,543 open cases in the higher-order selection](results/wild/review.csv) · [Exchanging two operands changes the growth class at 45 bits](reports/493-swap.md) · [A 46-bit program uses the answer to strengthen the next function](reports/494-feedback.md)

**[A 157-bit program whose running record beats every computable function](reports/492-universal.md)** · Its record is still two after two million inputs. [Two records that overtake each other forever](reports/490-raised.md) · [Resetting to the original input at every level](reports/491-reset.md)

**[Do the champions pass through a cubic before ω^ω?](reports/488-jump.md)** · The [strict champion through 40](reports/484-strict.md) fits in 39 bits. Two bits later a single program beats every fixed polynomial row. [The total winner through 35](reports/488b-pack.md) · [A total 39-bit program above four copies of ω](reports/486-constructions.md) · [597 improved bounds](results/round488/changes.csv) · [699 open comparisons at 35–37](results/round488/open.csv)

**[How many polynomials in ω do we see before ω^ω?](reports/483-polynomials.md)** · The 33-bit jump, the minimum costs under three scoring rules and [a way to skip a billion steps](omega_trace.py) inside the 41-bit program.

**[What does the 32-bit champion actually compute?](reports/478-diagonal.md)** · A worked example at six, an exact arithmetic recurrence and [the last 80 digits](reversal32.py). [The same number of rounds on three different scales](reports/479-rounds.md) gives exact depths for the 32-, 33- and 34-bit programs. [Two 36-bit programs trade the lead forever](reports/480-probes.md).

**[15 of 28 priority cases at 35 bits resolved](reports/481-shortlist.md)** · [The odd-input Ackermann program and updated frontier](reports/482-odd.md) · [30 improved comparisons at 35–37 bits](results/round482/changes.csv) · [Remaining priority list](results/round482/next35.csv) · [Counts](results/round482/summary.csv)

**[All 30 residual 57-bit candidates settled](reports/477-sweep.md)** · 28 normalize below w218. Two reach a lambda but have no full normal form. [Tracking variable occurrences backwards](reports/476-weights.md) recovered 121 exact lengths across the 57–60-bit table. [Results and 210 remaining candidates](results/review57.tsv) · [Replay](reports/477-replay.txt)

**[51 bits beat our previous 57-bit Double](reports/466-ladder.md)** · The shorter term's score exceeds the result of applying $x\mapsto 2^x$ to Double's score $2^{131066}$ times. [Nine copies beat forty at 57 bits](reports/467-trees.md). Both fall short of the published 61-bit program. [Why the exact 61-bit operation cannot work through 60](reports/463-shell.md) · [Original 352 candidates for reordered operations](reports/464-orders.md) · [Replay](reports/464-replay.txt)

**[The 43-bit mxdys program beats the 44- and 46-bit wiki entries](reports/461-shorter.md)** · [Lean verifies the arithmetic](Church/Shorter.lean) behind $2^{N_{46}}<N_{43}$ and $2^{N_{43}}<N_{48}$ for these witnesses. [A third copy diverges](reports/462-third.md). [Smaller BBλ witnesses](reports/456-ascent.md) include a Lean-checked 53 vs 55 comparison, a 65-bit improvement over our previous 69 and a 75-bit program that beats a whole family of longer clocks. [Independent replay](reports/461-replay.txt#L237-L298)

**[Four shorter BBλ witnesses](reports/455-leap.md)** · 88 beats 94 bits, 89 beats 95, 93 beats 96 and 97 beats 100. In each comparison the smaller source gives a full normal form longer than two raised to the other output's bit length. [Literal terms and Lean proofs](OrdinalBridge/Bridge/Leap.lean#L287-L316) · [Independent replay](reports/455-replay.txt#L266-L335) · [A 69-bit near miss](reports/454-feedback.md)

**[All 10,474 closed iterators through 23 bits](reports/452-iteration.md)** · For $\lambda n.n\,d$ with d at most 23 bits, 10,462 operators work for every Church numeral, nine first fail at one, and three first fail at two. [Two 28-bit operators first fail at three](reports/453-delay.md) · [Prover](iteration49.py) · [Lean induction principle](Church/ForestStage.lean) · [Three further 57-bit composition proofs](reports/451-transfer.md)

**[A counterexample that passes every actual probe](reports/449-probes.md)** · [Two recursive types together](reports/450-transport.md) allow any finite run of the partially applied $Y(A_1)\,x\,y$ followed by any finite run of $X(A_1)$ for a class of inputs. [Lean proof](Church/ForestReach.lean). Iteration of $Y(A_1)$ itself and the full answer for wrapper 136 remain open.

**[Every finite iterate inside wrapper 136](reports/446-orbit.md)** · $X(A_1)^{[j]}r$ normalizes for every rigid r and every finite j. [Lean proof](Church/ForestOrbit.lean) · [Symbolic search](reports/447-synthesis.md) · [The enclosing blocks and a counterexample](reports/448-outside.md). The case $A_2$ and full normalization of the whole 49-bit source remain open.

**[The second iterate inside wrapper 136](reports/445-gate.md)** · $X(A_1)(X(A_1)\,r)$ normalizes for every rigid r. [Two recursive types](reports/443-phase.md) handle arbitrary finite runs of Y. [Two compatibility tests](reports/444-insert.md) handle insertions. Changing two arrow results makes every required input pass. [Lean theorem](Church/ForestGate.lean) · [Search](gate49.py). The enclosing $A_2$ and full normalization of the 49-bit source remain open.

**[From five iterates to 33,554,432](reports/439-reset.md)** · A family of finite trees proves the rigid base case inside the 49-bit wrapper 136. [The first nested case](reports/440-guard.md) and arbitrary guarded chains now have [Lean proofs in a term algebra](Church/ForestAlgebra.lean). [A higher result type](reports/441-arrow.md) reaches inside $A_2$. [A 25-bit counterexample](reports/442-focused.md) shows why repeating the same rule fails. Full normalization of the whole wrapper remains open. [68 open wrappers](results/semantic-open49.tsv)

**[Wrapper 13 normalizes below Melo](reports/429-separator.md)** · The segment prover adds three normalizers to a finite-call baseline on 331 programs. [69 remaining wrappers](results/segments-open49.tsv). [Wrapper 14](reports/430-suffixes.md) reduces to nine suffixes, four of them settled. [Wrapper 136](reports/431-combs.md) leads to a fixed-point construction of types. Both are still open. [Seven-program comparison](results/permutations49.tsv) · [The seven permutations](reports/427-composition.md) · [The output gap](reports/428-affine.md) · [Research plan](RESEARCH-PLAN.md)

**[The previous 70 questions in Melo’s wrapper](reports/426-wrapper.md)** · Of the previous 150, 78 have no full normal form and two finish below Melo. [One has a 128-digit size](reports/424-price.md). [Another has at least $2^{872\,415\,232}$ variable occurrences](reports/425-wall.md). [All 150 outcomes](results/round49.tsv) · [70 open programs](results/wrapper-open49.tsv)

**[All four remaining weak-head questions answered](reports/422-padding.md)** · [Counting arguments around a recurrent call](reports/423-copies.md) strengthens two full-divergence proofs. The methods yielded [259 weak-head divergence witnesses](results/heads49.tsv) on the archived 45–50-bit panels.

**[All 326 runtime feedback programs now have answers](reports/419-portfolio.md)** · The last 23 all lack a full β-normal form. [Row 148](reports/420-queue.md) builds a 5,982,172,219-bit operator. [Thirty-four delayed copies keep it running forever](reports/421-cursor.md). Lean checks [the arithmetic invariant](Church/Cursor.lean). [All 326 verdicts](results/feedback-final49.tsv) · [325 matches across 45–50 bits](results/port49.tsv)

**[The last runtime numeral builder diverges at weak head](reports/407-relay.md)** · A two-letter word explains why the calculation keeps going. [A second route from ordinary evaluation](reports/408-aha.md) leads to [an exact boundary](reports/409-converse.md). All [43 runtime builders](results/hits49.tsv) now have full answers, with 22 smaller normal forms and 21 divergences.

**[Melo wins among 5,107 linear programs](reports/411-wrapper.md)** · Allow the clock to use the self-application variable. Among all 455,033 programs with the same outer syntax, [70 remain open](reports/426-wrapper.md). [A new probe for higher-order feedback](reports/406-feedback.md) found 326 sources including [a double-square clock](reports/412-clock.md). The [last 23 probe questions](reports/419-portfolio.md) are settled. No new 49-bit record is established.

**[Four labels suffice, and three cannot work](reports/414-roots.md)** · [Strict application tables](reports/410-tables.md) and [comparisons with Lambweh](reports/413-bridge.md) initially gave 117 full divergences and four normalizers among 2,341 archived full unknowns. [The new provers](reports/419-portfolio.md) brought that to 190 divergences and four normalizers. [Including the wrapper and head searches](reports/426-wrapper.md) gives 265 divergences and five normalizers. These are handwritten and computer-assisted results. [First 89 transfers](results/transfer49.tsv) · [32 further witnesses](results/roots49.tsv)

**[A unique 49-bit winner among 21,600,213 programs](reports/403-boundary.md)** · Melo wins over all closed 49-bit sources containing a literal Church numeral of index at least two. The [last 58 questions](results/finish49.tsv) split into 48 full divergences and ten smaller normal forms. [A three-cycle](reports/400-orbits.md) and [a joint test for powers](reports/401-powers.md) give two new automatic proofs. Outside this class, [43 programs build numerals at run time](reports/404-runtime-hits.md) in a bounded probe. [The original holdout](reports/405-demand.md) is [now resolved](reports/407-relay.md). These are handwritten and computer-assisted results. The unrestricted 49-bit question remains open here.

**[Earlier 49-bit searches](reports/396-residual.md)** · Among 20,628,158 programs containing a literal Church two, we reduced the search to [63 alternatives in 58 groups](results/residual49.tsv). [Swapping two arguments](reports/391-flip.md) beats the wiki’s 48-bit example but loses to the 47-bit one. Melo wins [the 3,276-program comparison](reports/395-linear.md). [Hiding the operator behind closed reductions](reports/394-compression.md) cannot save the extra bits. [Five programs without a literal two](reports/392-latent.md) point outside that search.

**[Below 61 bits](reports/385-melo.md)** · Two 51-bit programs beat Melo’s 49-bit answer in Lean. The smaller output already exceeds a tower as tall as the previous answer in bits. [The 94,266-program census](reports/389-census.md) proves minimality within a specified family. [The 57-bit program](reports/390-level.md) computes the level of its own next operation. [Theorem statements and independent replay](reports/audit385/core.txt#L215-L243)

**[Same-budget improvements at 61 and 82 bits](REVIEW-61-82.md)** · Lean verifies that [three rounds at 61 bits](reports/383-triple.md) beat w218 by more than three exponentiations. [Four doublings at 82 bits](reports/384-shared.md) beat the listed 82-bit program by more than two. One change of parentheses turns the latter witness into a weak-head diverger. [Printed theorems and replay](reports/audit384/core.txt#L143-L221) · [The 81-bit gap](reports/381-one.md) · [Why 76 beats 79](reports/382-interleave.md)

**[Two BBλ submissions for review](SUBMISSIONS.md)** · Lean verifies that [83 bits beats the listed 82-bit program](REVIEW-83.md) and [87 beats Patcail’s 90](REVIEW-87.md). The [joint theorem](OrdinalBridge/Bridge/Submissions.lean) gives all four completed normal forms. [Why a strict bound pays for odd clocks](reports/379-feedback.md) · [Core replay](reports/audit379/core.txt) · [Bridge replay](reports/audit379/bridge.txt)

**[How much is a third copy worth?](reports/378-cross.md)** · The two 83-bit sources tie for the maximum among 169,489 numerical sources in our hydra and feedback grammar through 86 bits. At height two, a third copy helps at every base from two up. At base two, another height level helps even more. [Lean comparison of all three finalists](Church/Cross.lean#L265-L275) · [Fixed-height theorem](Church/Third.lean) · [Census](results/short-hydras-count.csv)

**[One extra level pays for every repetition](reports/377-trade.md)** · Both 83-bit programs beat the 84-bit challenger. For either fixed copy count (two or three), direct programs at positive heights and bases from 2 through $2^{128}$ are ordered by height first and base second. [Lean proof](Church/Trade.lean) · [Quantitative gap](Church/TradeGap.lean) · [Automatic comparator](hydra_trade.py)

**[Four fewer bits](reports/375-flat.md)** · Lean verifies an [83-bit lower bound and strict ordering of partial applications](Church/Placement.lean). A [search below 87 bits](reports/376-short.md) identified three candidate computations among 169,489 numerical sources in its grammar. The finalist comparisons are verified in Lean. The wider census uses handwritten bounds. [Source ledger](results/short-hydras-source.csv) · [Reproduce](short_hydras.py)

**[The fourth call](output/pdf/fourth-call.pdf)** · A 16-page working paper on the verified separation between the 87-bit term and Patcail’s 90-bit hydra, with worked diagrams, a guide to the Lean proofs and the connection to four functions on Church numerals. [Source and build instructions](paper/README.md)

**[Lean proves that 87 bits beats Patcail's 90-bit program](reports/374-fourth.md)** · If the latter normal form has N bits, the former has more than $2^{f(N)}$ bits for the [specified row](reports/352-branches.md) at $B_{11}$. [Both literal programs in one theorem](OrdinalBridge/Bridge/Ranking.lean#L92-L102) · [The gap](OrdinalBridge/Bridge/Gap.lean#L76-L91) · [Comparison through height 10](OrdinalBridge/Bridge/ForestBound.lean) · [Printed proof statements](reports/audit87/comparison.txt#L223-L270)

**[An 87-bit BBλ lower bound for independent review](REVIEW-87.md)** · [One Lean theorem](Church/Records.lean#L45-L63) ties the exact bits to the full normal form and the numerical bound. [Audit and replay logs](reports/audit87/README.md)

**[The 61-bit swap diverges on every positive even input](reports/368-swap.md)** · A forced weak-head loop explains the difference from the original 61-bit program. [The 68-bit swap](reports/369-copies.md) enters on the opposite parity and remains open. [A finite decision table](reports/370-unit.md) settles the independent base-one case. [Pairs of equal letters](reports/371-pairs.md) settle a nested computation inside the 68-bit swap. These are handwritten results. [Checker](hydra_swap.py) · [Swapped programs](results/hydra-swaps.csv)

**[Same cycle type, different growth](reports/372-tiers.md)** · Two 68-bit transpositions differ by a full exponential level in normal-form size. [The comparator](hydra_tiers.py) separates 113 one-copy programs into four elementary levels and counts the successive sweeps.

**[Permuting the arguments](reports/366-permutations.md)** · Of [197 nonidentity orders through 100 bits](results/hydra-permutations.csv), 133 provably return nonnumerals at input two. A [countdown on rotating stacks](reports/367-countdown.md) proves that 113 of these fully normalize to nonnumerals at every input from two. [Classifier](hydra_permutation.py) · [Checks](test_hydra_permutation.py)

**[A family of Church hydras](reports/364-family.md)** · Two parameters put the 47-, 61-, 68- and 76-bit programs in one table. [Stretching the edges](reports/363-dilation.md) proves a strict infinite chain. [A common upper bound](reports/362-upper.md) puts every fixed balanced arity from three onward within four input units of the same Buchholz diagonal. [Five of Patcail's closed programs](reports/365-patcail.md) also fall into strict order. These are handwritten results. [111 canonical programs through 200 bits](results/hydra-family.csv) · [Generate the table](hydra_family.py) · [Replay the comparisons](hydra_dilation.py)

**[PA cannot prove infinitely many successes](reports/360-pa.md)** · The 61-bit program has a full normal form on every Church input. PA proves each individual instance. Yet it cannot prove that successful inputs are unbounded. Even the shortest successful β-path eventually exceeds every PA-provably computable time budget. [The shift at ε₀](reports/360a-shift.md) · [Lean comparison](OrdinalBridge/Bridge/Speed.lean) · [Verification boundary](OrdinalBridge/README.md)

**[The earlier linear bound for the 61-bit program](reports/359b-linear.md)** · With our Buchholz diagonal E, $E(n-5)<p(n)<E(10n+2)$ for $n\ge7$. [The tree rank](reports/359-upper.md) and [two ways to spend four bits](reports/359a-race.md) separate running maxima at three starting heights. The tree arguments are handwritten. Lean verifies the numerical consequences given a rank chain. [Finite checks](linear_paint.py) · [Lean comparison](OrdinalBridge/Bridge/Race.lean)

**[The 76-bit mystery reduces to one binary game](reports/361-j.md)** · Fix every numeral at two and vary only the height. The same positive-totality question covers 125,971 marked sources. Input four remains open. [Replay the projections and the obstruction to ancestor priorities](hydra_universal.py)

**[Lean proves the Bachmann–Howard comparison](reports/357-buchholz.md)** · The 61-bit program beats $F_{\mathrm{BH}}(n)$ for every $n\ge7$ under our sequences. It eventually beats [every fixed row](reports/358-uniform.md) below $\psi_0(\Omega_\omega)$. The 87- and 94-bit witnesses reach $B_{11}$ and $B_{12}$, with $\mathrm{BH}=B_2<B_{11}<B_{12}$. [Why the notation has no gaps](reports/357a-rounding.md) · [Lean statements](OrdinalBridge/Bridge/Endpoint.lean) · [Numerical bounds](OrdinalBridge/Bridge/Beyond.lean) · [Independent replay](OrdinalBridge/README.md)

**[Lean proofs of all six bounds](reports/355-lean.md)** · The 61-, 65-, 68- and 69-bit functions and the 87- and 94-bit closed programs now have kernel-checked normalization and growth proofs. A [new local termination argument](reports/356-reserves.md) needs just three reserve numbers per node. [Exact BLC and BBλ witnesses](Church/Records.lean) · [Two copies](Church/Two.lean) · [Three copies](Church/Three.lean) · Run `lake build` and `lake env lean Audit.lean`. [Full replay with Nanoda](replay-lean.sh) checks the exported bounds independently.

**[Two copies reach a Buchholz diagonal](reports/354-launch.md)** · The original proof reaches the diagonal with a shift of five. [The new branch generator](reports/533-branch.md) reduces this to four and raises the 87-bit bound by one row. A strict 69-bit program reaches it at the same input. The 87-bit launch reaches $\psi_0(\Omega_{11})$ and the 94-bit launch reaches $\psi_0(\Omega_{12})$. These lower bounds use [our explicit sequences](reports/352-branches.md). [How the copy works](reports/353-stairs.md) · [Compile BLC](buchholz_blc.py) · [Branch compiler](hydra_buchholz.py) · [Independent replay](check_buchholz.py) · Run `python3 -m unittest test_buchholz`.

**[An 87-bit BBλ candidate](reports/350-audit.md)** · Two implementations replay the start of the calculation. A handwritten comparison puts the normal form above the wiki's 82-bit example. [Original bound](reports/349-closed.md) · [Independent replay](verify_87.py) · [Tests](test_hydra_87.py) · Run `python3 verify_87.py`.

**[Where the levels sit below Bachmann–Howard](reports/351-collapse.md)** · Each level corresponds to one block of ordinal addresses. Their limit is $\vartheta(\Omega^\Omega\cdot\omega)$. This identifies the earlier Veblen bounds. The new Buchholz construction goes further. [The newer bounds](reports/359b-linear.md) locate its growth up to a linear change of input.

**[The 61-bit hydra reaches the large Veblen ordinal at six](reports/347-levels.md)** · A high label turns a returned tree into a new ordinal position. Each extra input makes another level available. [Ordinal arithmetic](reports/345-klammer.md) · [Compiler proof](reports/346-trigger.md) · [Strict comparison with the previous bound](reports/348-barriers.md) · [Census](results/hydra-klammer.csv) · Run `python3 hydra_klammer.py`.

**[How fast does the 61-bit hydra grow?](reports/344-growth.md)** · From input seven it beats the exact $\varepsilon_0$ diagonal, the 81-bit quadratic-clock program and the small Veblen diagonal. [One marked root](reports/342-projection.md) supplies the repetitions. [A row of twos](reports/343-slots.md) encodes which Veblen slot is active. The lower bound covers [6,082,374 sources](results/hydra-veblen.csv) through 100 bits. [Compiler](hydra_veblen.py) · [Checks](test_hydra_veblen.py)

**[The 61-bit program terminates on every input](reports/340-paths.md)** · A path going up one edge costs 4, two edges cost 5 and three cost 6. With down steps costing 3 each, this proves termination at **every height**. The rule generalizes to arity d with d−1 copies. All five 65-bit relatives are strict Church functions. [Compiler](hydra_paths.py) · Run `python3 hydra_paths.py`.

**[Where the counterexample occurs at nine](reports/341-nine.md)** · The original depth is impossible. The same fork occurs nine levels deeper, carrying more credit. The theorem settles 6,087,049 positive domains through 100 bits in the marked grammar. Of the 126,123 still open, the first has 76 bits. [Current counts](results/hydra-programs.csv) · [Earlier counts](results/hydra-programs-317.csv) · Run `python3 hydra_nine.py` and `python3 hydra_frontier.py`.

**[Input eight terminates](reports/339-eight.md)** · A [uniform hierarchy of reserves](reports/338-bands.md) gives a second proof at seven and reaches eight. The proof covers all six cores. One lower bound on the number of waiting children has 15,151,344 digits. [Prover](hydra_bands.py) · [Tight example and limit](reports/339-eight.md#a-tight-example-and-a-limitation) · Run `python3 hydra_bands.py`. The [all-height proof](reports/340-paths.md) also handles nine.

**[Input seven terminates](reports/336-seven.md)** · The 61-bit two-copy program and its five 65-bit relatives return positive Church numerals through seven. [Two overlapping reserves](reports/335-reserves.md) protect labels three edges away. A lower bound on the number of waiting children in one frame has 695,982 digits. [Checker](hydra_seven.py) · [4,894-entry table](results/hydra-seven.csv) · Run `python3 hydra_seven.py`.

**[The exact local exception set at every height](reports/337-priorities.md)** · At height h the three-ancestor comparison problem requires exactly the labels 1 through h−4 to be eligible for a grandchild price increase. A formula matches the earlier lower bound. Run `python3 hydra_tokens.py`. Proving the increases affordable is a separate induction.

**[Input six terminates](reports/333-termination.md)** · The 61-bit two-copy program returns a positive Church numeral at six. A reserve passed between siblings lets the proof [keep arbitrarily expensive deep branches](reports/332-credit.md). All 32 repetition supports are covered. [Checker](hydra_six.py) · [2,154-row table](results/hydra-six.csv) · Run `python3 hydra_six.py`.

**[How large is the result at six?](reports/334-six.md)** · A lower bound on the number of waiting children alone has 36,311 digits. The numeral theorem also covers the five 65-bit relatives and extends the positive prefix for 2,684,605 programs in the marked grammar. Run `python3 hydra_frontier.py`.

**[Five boundaries that input six must cross](reports/331-six.md)** · At height six any four of the five phases may repeat arbitrarily. The [two-reserve proof](reports/330-guard.md) also allows restricted repetitions in the fifth. We prove that the real 61-bit calculation must cross every one of these boundaries, whether it finishes or runs forever. [2,154-row table](results/hydra-guard6.csv) · [Checker](hydra_guard.py) · Run `python3 hydra_guard.py`.

**[Input five terminates](reports/327-reserve.md)** · The 61-bit two-copy program and its five 65-bit relatives return positive Church numerals through five. The proof keeps a reserve on children that can wake up in a new context. [Output bound and consequences for 2,684,605 programs](reports/328-five.md) · [744-row table](results/hydra-reserve5.csv) · [Checker](hydra_reserve.py). Run `python3 hydra_reserve.py`. [Why the label-1 rule fails at six](reports/329-lift.md) gives a linear lower bound on the number of exceptional labels for this method.

**[A 2,189-digit sibling count on input five](reports/326-wave.md)** · The actual 61-bit calculation reaches a parent with exactly $12{,}500\cdot5^{3125}$ earlier children and then copies all of them. Run `python3 hydra_wave.py` for the two checkpoints. The [new proof](reports/327-reserve.md) shows that the run ends.

**[What a child returns to its parent](reports/324-returns.md)** · An exact recurrence and nested multiset orders handle three copying phases at all heights and [four at height five](reports/325-boundary.md). With all five phases enabled, we prove the run must eventually copy a residual containing positive labels at the remaining boundary. Run `python3 hydra_frames.py` and `python3 -m unittest test_hydra_frames`.

**[Input five and the six incompatible demands](reports/322-forcing.md)** · One tree in the 61-bit calculation must contain all six pending configurations. Even seven ancestors fail under the old comparison rules. Run `python3 hydra_forcing.py` to check the witnesses.

**[Why a short stack can beat arbitrarily long histories](reports/323-frames.md)** · With Church-one seeds, residual argument trees prove termination at every height and give an [exact step counter](hydra_unit.py). Even among these terminating trees, every fixed ancestor window has a counterexample. Run `python3 -m unittest test_hydra_forcing` for direct trace comparisons.

**[Six programs with almost the same first failure](reports/321-domains.md)** · The 61-bit two-copy program and all five 65-bit relatives return numerals at inputs 1 through 5. Their positive domains are initial segments, with first failures at most one input apart if finite. All 6,082,374 open programs with this operator in the 100-bit grammar share a positive-totality question.

**[How the fourth input falls](reports/320-window.md)** · [Depth modulo five](reports/319-phase.md) handles the first three. The ordered hydra proof allows a copied sibling to change rank. Run `python3 hydra_frontier.py` for the six terms and `python3 -m unittest test_hydra_phase` to replay the [certificate](results/hydra-window4.csv).

**[The 87-bit restart beats the 81-bit stacks](reports/318-restart.md)** · Run the entire 77-bit function n times, using the last answer as the next input. Four more bits cross $F_{\varepsilon_0+1}(n)$. The same proof gives strict 51/55-bit programs around $F_{\omega^\omega+1}$ and 64/68-bit programs around the successor of the third diagonal. Run `python3 successor_growth.py` for the BLC and comparisons.

**[The 68-bit hydra normalizes on every positive input](reports/315-hydras.md)** · A direct termination proof for a modified Buchholz game yields a [certificate compiler](hydra_stack.py) for arbitrary arity. [Keeping two layers of the tree](reports/316-projection.md) proves lower bounds for the 68-bit term and a strict 72-bit variant. Their position relative to $\varepsilon_0$ remains open here.

**[One operator through 100 bits](reports/317-census.md)** · [Counts by size](results/hydra-programs.csv) for 938,793,689 programs in the marked-tree grammar. The [updated census](reports/341-nine.md) moves the first open case from 61 to 76 bits. Use `python3 hydra_programs.py` with a BLC argument to check a program.

**[The 47-bit program between consecutive arguments](reports/314-cut.md)** · Fix $G(x)=F_{\omega^{n-1}\cdot2}(x)$ at input n. Its output index lies strictly between $G(2n-1)$ and $G(2n)$ for $n\ge16$. [An exact evaluator on words](reports/311-words.md) and [a comparison with the 41-bit winner and the 45-bit quadratic](reports/312-double.md) put it below the matching hyper-Ackermann diagonal.

**[The fourth copy does something different](reports/313-copies.md)** · Three copies raise the ordinal coefficient to three. Every further copy buys another iteration of the same row. No fixed number of copies beats one extra level. Run `python3 omega47.py` for the comparisons and `python3 word47.py --audit` for the descent checks.

[Earlier feedback bound](reports/308-feedback.md) · [Earlier projection bound](reports/309-projection.md) · [227 strict competitors proved slower](reports/310-neighbors.md) · [Neighborhood through 49 bits](results/omega47/neighbors.csv)

**[The unrestricted winner through 34 bits](reports/302-census.md)** · All five earlier mysteries are solved. They have four numerical answers between them. The 33-bit divergent reset D and 34-bit total reset B take the first two places among **7,199,335** programs. Allowing divergence saves [exactly one bit at $F_{\omega\cdot2}$ and at least two at $F_{\omega^2+\omega}$](reports/302-census.md#how-many-bits-does-divergence-buy).

[The five profiles](results/partial37/prior.csv) · [Powers miss the reset times](reports/303-odd.md) · [One numerical answer each](reports/304-period.md) · [A stack that cannot empty](reports/305-coupled.md)

**[Four extra bits, five ways to spend them](reports/306-reset.md)** · Two 37-bit clocks cross $F_{\omega^2+\omega+1}$. A 36-bit delay beats D at two cutoffs in six. Run `python3 reset37.py` to order a whole family of divergent resets. The new sweep covers **37,540,573** programs at 35–37 bits with **1,307** unresolved comparisons. The winners at these sizes remain open.

[Comparison summary](results/partial37/summary.csv) · [Open programs](results/partial37/open.csv) · [Possible total rivals](results/partial37/total.csv) · [28 cases at 35 bits](results/partial37/next35.csv) · [149 new bounds with two provers](reports/307-probes.md) · [Replay](reports/302-census.md#reproduction-and-scope)

**[The fastest total program through 34 bits](reports/293-total.md)** · [One extra bit](reports/297-fixed.md) changes the 33-bit reset into a program that normalizes everywhere. Both score exactly at multiples of six. The divergent version still beats every total competitor through 34 bits. The original comparison isolated [five partial rivals](reports/293-total.md#five-comparisons-remain), now settled in [note 302](reports/302-census.md).

[Replay the comparison](reports/293-total.md#replay) · [Proof ledgers](results/partial34) · [18 divergence cycles](reports/296-subterm.md) · [The even-input theorem](reports/298-strip.md) · [Bounds for loops that build maps](reports/300-clocks.md)

**[Divergence first pays at 33 bits](reports/283-minimum.md)** · Under the running numerical maximum, this is the smallest program budget where a genuinely divergent function can eventually beat every total competitor within budget. The [witness](reports/278-reset.md) scores every sixth input and diverges at every odd input from three. The comparison covers 3,910,730 closed programs through 33 bits. It uses mathematical proofs with executable checks.

[Why shorter programs lose](reports/284-small.md) · [Growth bounds from application rules](reports/285-word-budget.md) · [Comparison ledgers](results/partial33) · [The original six partial rivals](reports/292-rivals.md)

**[Two leaders trade places forever at 29 bits](reports/275-partial.md)** · Allow any number of gaps and keep the largest literal Church numeral returned so far. The [first Ackermann jump](reports/276-budget.md) moves from 33 to 29 bits. Of 353,623 programs through 29 bits, [two](reports/280-exchange.md) take turns in first place according to the cutoff modulo 12. Both normalize everywhere. A [33-bit program with genuine divergence](reports/278-reset.md) scores only at multiples of six and still beats the strict winner through 38 bits.

Run `python3 partial29.py --cutoff 26` for the two-way comparison from 24. [Coverage](results/partial29/coverage.csv) · [Proof ledger](results/partial29/bounds.csv) · [Numerical tails](results/partial29/tails.csv) · [Recurring hits and misses](results/partial29/masks.csv). The original strict results below keep their original scoring rules.

**[Eight possible challengers at 42 bits](reports/274-demand-race.md)** · [Two clocks compute the same partial function](reports/271-clock.md). Their [last successful output](reports/272-last-value.md) exceeds $F_6(2)$ in Church index. A related program grows at Ackermannian scale on odd inputs and diverges at every even input from six. [Automatic cycle proofs](reports/270-power-demand.md) · [A terminating tower with the wrong shape at five](reports/273-operand.md) · [All ten decisions at 42–44 bits](results/demand-race.csv).

Run `python3 demand_race.py --lookup 000101010110011000000101011011010110101010` for current strict status at 39–44 bits. Of **25 open strict questions at 42 bits**, 17 already have upper bounds if strict. [The remaining eight candidates](results/demand-pending.csv) still need a growth comparison or a counterexample.

**[The eventual winner through 41 bits](reports/267-record-race.md)** · Rank 212276627 eventually beats every other running record among **58,559,034** strict programs through 41 bits, relative to the published census and handwritten proofs. [Three weak-head divergences](reports/268-record-divergence.md) · [Two numericality proofs](reports/269-erasure.md).

Run `python3 record_race.py` to replay the original comparison. [Size change and growth](reports/264-size-change.md) · [Blocks acting on maps](reports/265-marked.md) · [Passing the history](reports/266-history-bound.md) · [Detailed ledger](results/record-race.csv) · [Transfer to longer programs](results/record-transfer.csv).

**[Round five at 42 bits](reports/263-round5.md)** · This pass settled 13 programs here and 34 at 43–44 bits. [Returning a numeral too early](reports/260-restarts.md) · [Four colours for unbounded heights](reports/259-colours.md) · [Why row 310 fails at 7, 13, 19, …](reports/262-levels.md) · [Round five ledger](results/strict42-round5.csv).

**[Round four at 42 bits](reports/258-round4.md)** · 22 decisions here and 81 at 43–44 bits. [Seven late failures followed by immediate recovery](reports/256-residue.md) · [Why row 314 fails and 316 succeeds](reports/252-pairing.md) · [An unbounded stack disappears in five levels](reports/254-collapse.md) · [Round four ledger](results/strict42-round4.csv).

**[Round three at 42 bits](reports/251-round3.md)** · 26 decisions here and 75 at 43–44 bits. [Row 64 diverges on positive multiples of three](reports/250-escape.md) · [Row 113 first fails at five](reports/249-stack.md) · [Induction on a few arguments](reports/248-probes.md) · [Round three ledger](results/strict42-round3.csv).

**[Row 38 returns numerals through input 46,656](reports/247-barriers.md)** · Any nonnumerical answer would require failed comparisons at 87 distinct distances. [The symbolic prover](reports/246-stabilize.md) discovers sufficient conditions for stabilization. [Two possible heights](reports/243-algebra.md) · [A Boolean graph and one orbit](reports/244-band.md) · [How a failure must recover](reports/245-direct.md) · [The original conjecture](reports/241-neighbours.md) · [Four related 43-bit programs](reports/242-table.md). All five normalize everywhere. Strict numericality remains open.

**[94 strict questions left at 42 bits](reports/240-census.md)** · Seven application provers settled 120 of the 214 remaining programs and 275 more at 43–44 bits. [A first failure at ten](reports/232-diagonal.md) · [An exact rank measured with identity operands](reports/234-obstruction.md) · [Why the two copies must agree](reports/235-correlated.md) · [Row 38 normalizes everywhere](reports/239-feedback.md) · [Every result and matching method](results/strict42-next.csv). Run `python3 census42_next.py --lookup 000101011000000110011001101100011000011010` to query a source.

**[The first 180 decisions at 42 bits](reports/228-census42.md)** · [Return tables with decreasing calls](reports/223-return-tables.md) · [Divergence by a two-letter invariant](reports/224-relay.md) · [Comparing construction depths](reports/229-depth.md) · [How two stacks return one](reports/231-cancel.md) · [First pass](results/strict42.csv).

**[Running records through 38 bits](reports/226-records38.md)** · 5,233 of 5,849 growth holdouts placed, [616 still open](results/records38/frontier.csv). The [7,362 laws](results/records38/laws.csv) cover 9,688,096 programs and include corrections to the 37-bit edition. [A clock between two diagonals](reports/225-changing-maps.md) · [Ordering by two inequalities](reports/227-cuts38.md) · [Fixed and changing parameters](reports/230-synchronize.md) · [Every crossing and recurring tie](results/records38/incomparable.csv). These are computer-assisted results with handwritten proofs.

**[198 bits to feed a Veblen value back into its own index](reports/220-gamma.md)** · A strict Church program with index above $F_{\Gamma_0}(n)$ from input two. [Forty more bits let the input choose the arity](reports/221-arity.md), giving a lower bound above the small Veblen ordinal diagonal. [Four nodes versus 58 at input one](reports/222-replay.md) · [128 programs](results/gamma.csv). Run `python3 gamma.py` for the sources and `python3 gamma_steps.py` for the ordinal labels. Handwritten proofs with computational checks.

**[171 bits to let the input choose a Veblen row](reports/219-rows.md)** · A strict Church program with output index above $F_{\varphi_\omega(0)}(n)$ for every $n\ge2$. Two 168-bit constructions reach beyond $F_{\varepsilon_{\varepsilon_0}}$ and $F_{\zeta_0}$. [Substitution at fixed points](reports/217-descent.md) · [Why the same operator works at every row](reports/218-lift.md) · [256 programs](results/veblen.csv). Run `python3 veblen.py` for the four examples. These are handwritten lower bounds with finite computational checks.

**[A lead that changes hands at every input](reports/216-race.md)** · Rank 157839678 wins at two against the 41-bit transformer and loses from three onward. Against the 37-bit champion its running record wins on every even input from two and loses on every odd input from three. [Even inputs climb to $F_{\omega+1}$](reports/214-even.md) · [Odd inputs stay at $F_7$](reports/215-odd.md). Run `python3 swapped_growth.py` for the comparisons.

**[Strict numericality is complete through 41 bits](reports/213-finish41.md)** · **58,559,034** of **526,039,969** closed programs always return a literal Church numeral. [The final 84 proofs](results/strict41-finish.csv) · [54 further decisions at 42–44 bits](reports/199-transfer.md) · [The demanded gap that returns forever](reports/211-gap.md). These are computer-assisted results with handwritten inductions. The [complete growth order](reports/75-atlas37.md) reaches 37 bits.

Use `python3 demand_race.py --lookup 00010001010110100110101000000101101110110` to query the combined 39–44-bit census. Run `python3 census41_finish.py` to replay the closing pass at 41. Earlier reports and packed ledgers retain their historical counts.

**[The input builds its own tower of ω](reports/182-epsilon.md)** · 117 bits for the exact $\varepsilon_0$ diagonal. [77 bits beat every fixed row below it, 81 beat the diagonal itself](reports/183-copy.md). Run `python3 epsilon.py` to generate and recognize the programs. These are upper bounds on program size.

**[How many Goodstein steps?](reports/184-goodstein.md)** · An exact length formula and [an 87-bit identity whose uniform weak-head termination escapes Peano arithmetic](reports/185-forcing.md). The [47-bit self-copying program](reports/186-polymorphic.md) now has [bounds on both sides](reports/312-double.md) far below $\varepsilon_0$.

**[A 45-bit strict program beats hyper-Ackermann at matching inputs](reports/173-quadratic.md)** · [Two 58-bit programs straddle the next diagonal](reports/174-third.md) · [One construction for every finite tower of ω](reports/175-towers.md). Generate witnesses with `python3 omega_ladder.py` or supply closed BLC terms to test.

**[Which old holdouts can still win?](reports/181-race.md)** · [New overlay](results/race41.csv) on all 3,555 previously open sources at 41–44 bits. That pass left 14 strict-numeral questions at 41 bits, [now settled](reports/213-finish41.md).

**[The first strict program above every fixed row below $\omega^\omega$ takes 41 bits](reports/172-minimum.md)** · Computer-assisted result relative to the strict census. [Word bounds](reports/169-words.md) · [Height bounds](reports/170-blocks.md) · [Six simultaneous identities and two divergers](reports/171-races.md) · [All 173 cases](results/ordinal40.csv). The smallest strict program beating $F_{\omega^\omega}(n)$ itself remains between 41 and 45 bits.

**[368 more programs have missing inputs](reports/166-through50.md)** · Round 19 transfers closed-term results from Lambweh through 50 bits. [The original 20 open sources at 41 bits](results/41/frontier.csv) and [3,297 distinct expressions across 41–44 bits](results/remaining44.csv). [Witnesses](results/round19.csv)

**[A 41-bit program above the feedback ladder](reports/162-transformers.md)** · [Tromp AIT source guide and replay](reports/165-ait.md) · [A proof of the Goodstein fold](reports/163-goodstein.md) · [Hydra’s two kinds of halt](reports/164-hydra.md)

**[Church Growth’s automatic provers](reports/provers/README.md)** · Eighteen mathematical guides to totality, exact domains, recurrence extraction and the comparison of running maxima.

What functions live in tiny binary lambda programs? For a closed program F we study

    s_F(n) = bits of the full beta-normal form of F Cₙ

where Cₙ = λf x.fⁿ x, starting at zero. Only F counts toward the program budget. We count unshared BLC bits with no eta reduction. Outputs can have any shape. If no normal form exists the value is undefined. A failed search leaves the value unknown.

[First results](reports/README.md) · [Census](results/summary.csv) · [All profiles](results/atlas.csv) · [Sample leaders](results/observed.csv) · [Example programs](results/examples.csv)

## How fast can 37 bits grow?

[What does our fastest program do with a two?](reports/159-fast-growers.md) follows the leading tiers through the proved winner at 38 bits. A [41-bit extension](reports/160-feedback-ladder.md) repeats the whole champion. It eventually beats every fixed enlargement of the seed tree at the previous feedback level. Run `python3 feedback_ladder.py` to print the programs.

## Exact lookup across both projects

[Round 18](reports/158-lookup.md) proves **665 more programs have a missing input**. That pass left 3,644 expressions including 31 from 41-bit sources. Use the [Lambweh reader](https://github.com/rain-1/lambweh/blob/master/reports/76-lookup.md) to query weak-head halting, full normalization, strict Church output and the running maximum atlas together. With the repositories side by side, run these from Church Growth.

    python3 ../lambweh/build_church.py .
    python3 ../lambweh/lookup.py --tail 000101100001101000011010
    python3 round18.py

## Round 17 · the previous 41-bit frontier

[Round 17](reports/157-round17.md) resolves 182 of the previous 213 programs. Of **242,222,714** programs originally written in 41 bits, **26,386,928** always return Church numerals, **215,835,755** fail on some input and **31 were still open after that pass**. The [359 expressions](results/cases41.csv) completed in [round 16](reports/153-round16.md) were measured *after* simplification. Simplification can make programs longer.

[Replaying weak-head proofs](reports/154-origin.md) establishes that 102 of the new 41-bit rejections diverge under full normalization on every input. Six others terminate at the witness with the wrong shape. [Doubling an argument block](reports/155-blocks.md) and [closing an algebra under powers](reports/156-staircase.md) explain the shortest positive cases.

Across sizes 41–44 the [round 17 ledger](results/round17.csv) covered 1,530 source programs, leaving 4,285 expressions at that point. Replay with `python3 round17.py`. The [running maximum ordering](reports/75-atlas37.md) is complete through 37 bits.

## Three argument orders, three outcomes

[Case 100](reports/139-odd.md) diverges on exactly the odd inputs above one. [Case 101](reports/141-loop.md) diverges at four. To show that it reaches a loop, the prover [discovers four simultaneous induction claims](reports/140-coupled.md) about levels 512 apart. [Case 102](reports/138-three.md) always returns a numeral.

[Round 15](reports/143-round15.md) also resolves [cases 252 and 253](reports/142-fixed.md), which left 15 open on the [original 41-bit list](results/cases41.csv). Across 41–44 bits, [27 new proofs](results/round15.csv) left 5,696 distinct open expressions. Replay with `python3 round15.py`.

## Cases 81, 83 and 86 always return numerals

[Case 81](reports/129-actions.md) needs just three kinds of arguments. [Case 83](reports/131-offsets.md) keeps the difference between two growing heights and proves that the output index agrees with nⁿ modulo twelve for n ≥ 8. [Case 86](reports/130-stages.md) shows how to use the same argument twice safely. [Case 181](reports/134-two-cycle.md) hides a constant zero function inside a two-dimensional recurrence.

[Round 14](reports/137-round14.md) settles **28 of the remaining 48** on the [original 41-bit list](results/cases41.csv). This left 20 open, starting with cases 100–102. Across 41–44 bits, [235 decisions](results/round14.csv) cover 246 programs. That left 5,723 open expressions. Replay with `python3 round14.py`.

## Cases 66 and 68 have sharp cutoffs

[Case 66](reports/122-guard.md) gives numerals through input two, [case 68](reports/123-diagonals.md) through three. Both diverge at weak head on every larger input. [Case 278](reports/124-domains.md) alternates forever, returning a numeral at zero and every odd input. [Case 104](reports/125-words.md) always normalizes but stops giving numerals at three.

[Round 13](reports/128-round13.md) settles **23 of the remaining 71** on the [original 41-bit list](results/cases41.csv). This left 48 open, starting with case 81. Across 41–44 bits, [712 decisions](results/round13.csv) cover 785 programs. We also proved [136 complete domains](results/domains13.csv). That left 5,958 open expressions. Replay with `python3 round13.py`.

## Cases 18 and 19 have different domains

[Case 18](reports/114-arrows.md) always returns a numeral. [Case 19](reports/115-spine.md) returns numerals through input three, then **diverges at weak head on every input from four onward**. Three identical arguments recreate themselves behind a changing numeral.

[Round 12](reports/121-round12.md) resolves **20 of 91** expressions on the [41-bit list](results/cases41.csv). This left 71 open, starting with case 66. Across 41–44 bits, [750 new proofs](results/round12.csv) cover 845 programs. That left 6,670 expressions open. Replay with `python3 round12.py`.

[Closure under application](reports/116-right.md) accounts for 254 proofs. [Two preceding levels](reports/117-parity.md) settle case 47. [Nested functions](reports/118-nested.md) supply new divergence proofs, and [moving a loop to its argument](reports/119-precompose.md) puts more examples within reach of earlier methods. One [43-bit program](reports/120-zero.md) gives the numeral nⁿ for every positive input. [Zero diverges at weak head](reports/126-zero.md).

## Case 9 always gives a numeral

[One constant argument](reports/109-case-nine.md) makes the difference between failure at five and success at **every positive tower height** for inputs at least two. The program also passes at zero and one.

[Round 11](reports/113-round11.md) resolves **53 of the last 144** expressions on the [original 41-bit list](results/cases41.csv). This left 91 open, starting with case 18. The other new proofs use [decreasing depth](reports/110-depth.md), [interacting classes of strict functions](reports/111-strict.md) and [an obstruction using η](reports/112-eta.md).

Across 41–44 bits the [628 proofs](results/round11.csv) cover 683 programs. That left 7,420 expressions open. Replay with `python3 round11.py`. These tests check whether the output is always a Church numeral. The [running maximum atlas](#how-high-has-each-program-reached) ranks all such programs through 37 bits.

## Return times and delayed divergence

[The smallest surviving 41-bit expression](reports/107-return.md) from round 9 always returns a Church numeral. A stack can pass through three nonnumerical states before returning to a numeral. Two consecutive orbit tables determine the entire sequence.

[New divergence tables](reports/106-tables.md) prove 167 weak head divergences and 29 rejections requiring a probe. Including sweep results, [round 10](reports/108-round10.md) settles **283 expressions covering 301 programs**. Of the original 359 expressions at 41 bits, 144 remained open at that point. Replay the [283 proofs](results/round10.csv) with `python3 round10.py`.

## Earlier frontier passes

[Rounds 7](results/round7.csv), [8](results/round8.csv) and [9](results/round9.csv) resolved 2,730 additional expressions using [wider moduli and mid-range scans](reports/103-wide-mod.md) alongside the earlier rules. The sweep continued in round 10.

[Round 6](results/round6.csv) decided 195 of 359 expressions at 41 bits. Its methods include [inductive observations](reports/99-observations.md), [recursive argument demands](reports/100-demands.md), [odd powers of reversal stacks](reports/101-odd-reversal.md) and [countdown towers](reports/102-countdown.md).

## Four proofs of numericality and two failures at four

[The six shortest expressions](reports/97-frontier.md) from the 41–44 bit scans are settled. The new rules resolve **10,917 of 22,173** distinct holdouts, covering 12,576 programs. That left 11,256 expressions at the time. [Replay the round 5 proofs](results/round5.csv) with `python3 round5.py`.

[Throw away the first million steps](reports/98-suffix.md) shows why the last few iterations can settle an entire computation. [Induction on pairs of levels](reports/94-pairs.md) lets two towers have unrelated heights. [Numerals inside loops](reports/95-folding.md) explains two first failures at height 256. [Forgetting an argument](reports/96-forgetting.md) finds loops where even the arguments consumed at every step keep changing.

## First failure at 122

[A 43-bit program](reports/92-122.md) always normalizes. It returns a Church numeral on **0 through 121**, then a nonnumerical result at 122. A close relative agrees on which positive inputs are numerical through 12,601. They first disagree at **12,602**, when a cycle length reaches eight.

[The 41–44 bit scans](reports/90-census44.md) cover 3,109,043,653 more programs. We have 329,284,863 proofs of numericality on every Church input and 2,779,754,867 rejections. That pass left **3,923 open** across [41](results/41/frontier.csv), [42](results/42/frontier.csv), [43](results/43/frontier.csv) and [44 bits](results/44/frontier.csv). These are strict output tests. The peak ranking covers all always-numerical programs through 37 bits.

[One lazy divergence proof](reports/93-next-input.md) handles 1,288 programs. [List parity and right ranks](reports/91-list-parity.md) settle 27 older holdouts. To check the 43-bit example run `python3 ranges.py lookup 0001010110011001011000000110110001100011010`.

## A 39-bit challenger

[Two coupled recurrences](reports/88-coupled.md) show how a 39-bit program beats the 33-bit champion with exactly the same number of levels. The 37-bit feedback program still wins this comparison. [Power observations](reports/87-powers.md) and [list cancellation](reports/89-history.md) help decide 112 more programs.

## First failure at 38

[A 39-bit program](reports/86-least-nondivisor.md) returns Church numerals on inputs 0 through 37, then gives an extra binder at 38. It always normalizes. The full success criterion depends on the smallest integer ≥2 that does not divide n−2.

[The 39- and 40-bit scans](reports/85-stacks-and-probes.md) cover 201,005,449 programs. That scan left the strict numeral question open for [29 programs at 39 bits](results/39/frontier.csv) and [144 at 40 bits](results/40/frontier.csv). Run `python3 ranges.py lookup 000101011001011000000110110001100011010` to look up the example. The full growth ranking through 37 bits remains unchanged.

## The 37-bit champion survives 38 bits

[The 38-bit census](reports/83-census38.md) finds **4,383,517** programs that always give a Church numeral among **38,071,898** closed programs of exactly 38 bits. Through 38 bits the totals are 9,688,712 out of 82,811,806. [The upper bound](reports/84-ceiling38.md) preserves the top three. [5,849 programs](results/38/frontier.csv) still need placement below them. The interactive atlas covers the completed order through 37 bits.

A new [finite table prover](reports/81-squares.md) explains why a failure at five disappears when the depth is squared. [Growing stacks](reports/82-forcing.md) give an infinite family of weak-head divergers.

**[Ten programs overtake the 33-bit champion](reports/75-atlas37.md)**. The winner is `0100011001101000000101011011001101010`, or (λb.b (b b)) (λt a.a t (a a) a). Each round uses its answer as the depth of the next hierarchy.

The [37-bit census](reports/65-census37.md) adds 2,358,137 always-numerical programs among 20,414,058. [Every verdict](results/37/strict.csv.gz) · [Proofs of divergence](reports/63-forced.md) · [Four-phase recurrence](reports/64-phases.md) · [Matches to the 36-bit atlas](results/37/growth.csv.gz) · [Original placement frontier](results/37/frontier.csv)

## How high has each program reached?

[Download the offline record atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/records37/index.html) and open the saved file. [Results and proofs](reports/75-atlas37.md) · [Record laws](results/records37/laws.csv) · [Programs by record, gzip CSV](results/records37/members.csv.gz) · [All 3,394 resolutions](results/records37/resolutions.csv)

At each budget N keep the largest output size on inputs 0 through N. We have placed all **5,305,195** always-numerical programs through 37 bits. They give **4,886 record laws in 4,873 strata**. The order prioritizes the highest recurring peaks. Check the twelve-residue winner strip for exact comparisons. Even among nondecreasing records, 884 pairs trade wins forever. Try #112 and #113, which set the same peaks every six and four inputs respectively.

[A hierarchy hidden in the number of copies](reports/78-quadratic.md) reaches sixth place. Two related programs build hierarchies of triangular depth. The atlas combines automated rules and hand comparisons. It has no independent formal verification. [The clock prover](reports/68-clocks37.md) compares recurrences without evaluating their first outputs. It also led us to [correct two comparisons](reports/69-correction.md) in the [archived 36-bit order](reports/62-complete36.md).

## Numerical programs through 36 bits

[Strict census](reports/52-census36.md) · [Every 36-bit verdict, gzip CSV](results/36/strict.csv.gz) · [The 385 follow-up cases](results/36/resolutions.csv) · [Growth matches, gzip CSV](results/36/growth.csv.gz) · [2,431 new placements](results/records36/resolutions.csv) · [Last 131 placements](results/final36/resolutions.csv)

Of **24,325,850** closed programs, **2,947,058** return a Church numeral on every Church input. At exactly 36 bits there are 1,321,927 such programs among 11,148,652. Testing inputs 0 through 8 is sufficient through this size. One program [first fails at eight](reports/51-depth.md), yet succeeds on every odd input. Eight other cases admit [short proofs of weak head divergence](reports/50-stack.md).

The [33-bit champion survives](reports/53-ceiling.md). C47 builds a hierarchy that eventually beats every primitive recursive function. We matched 1,319,365 of the new programs to laws in the 35-bit atlas, including 1,492 [by common β-reduct](results/36/equal.csv). All [2,562 remaining cases](results/36/frontier.csv) now have record placements. The [fastest new program](reports/59-multiplicity.md) ranks fifth. The last proofs count [returns to a numeral](reports/60-returns.md) and [alternating lists](reports/61-list-clocks.md). The [closing report](reports/62-complete36.md) separates automatic checks from handwritten arguments.


## Numerical programs through 35 bits

[Download the complete offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/order35/index.html) and open the saved file. [Strict census](reports/44-observations.md) · [Complete growth order](reports/49-complete35.md) · [All numerical programs, gzip CSV](results/order35/members.csv.gz) · [All 146 resolutions](results/order35/resolutions.csv)

Of **13,177,198** closed programs, **1,625,131** return a Church numeral on every Church input. All have a position in the [2,239 eventual laws](results/order35/laws.csv) spanning 2,195 layers. The 35-bit increment contributes 713,337 programs. Exactly one new program passes inputs zero through five and fails at six. It normalizes everywhere and returns an extra binder on [positive multiples of six](reports/43-six.md).

The 33-bit champion remains unique. The fastest of [seven new diagonals](reports/45-reset.md) comes fourth. The [first 35-bit edition](reports/46-order35.md) left 146 growth placements open. [Comparing feedback loops](reports/47-feedback.md) and [measuring the effect of a restart](reports/48-restarts.md) helped close the frontier.

The atlas opens on a 35-bit program that returns the input on even arguments and builds towers on odd ones. That one program changes places with **2,052 other laws** infinitely often. See [all incomparable pairs](results/order35/incomparable.csv) for their winners by input residue.

## Numerical programs through 34 bits

[Download the offline numerical atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/order34/index.html) and open the saved file. [Strict census](reports/35-carriers.md) · [Complete growth hierarchy](reports/41-finish.md) · [All 231 resolutions](results/order34/resolutions.csv) · [Every numerical program, gzip CSV](results/order34/members.csv.gz)

Among **7,199,335** programs, **911,794** always return a Church numeral. Every rejected program fails on at least one input from zero through five. All numerical programs have positions in **1,445 eventual laws** spanning **1,414 layers**. [The incomparable pairs](results/order34/incomparable.csv) include 1,084 pairs whose winner changes infinitely often.

The 33-bit `010001101000000101010110101101010` eventually beats every other always-numerical program through 34 bits. It builds a hierarchy of functions, then selects level n^n. [The proof](reports/39-diagonals.md) compares it with a rival that builds lists of lists. Seventeen programs beat [the previous leader](reports/36-loops.md). The new calculations combine [symbolic loop comparison](reports/40-races.md), automatic recurrence extraction and hand proofs of family-specific inequalities.

[Four more bits buy a faster diagonal](reports/42-tree-clocks.md). The 37-bit `0100011010000001010101100110101101010` beats the winner at every input from two onward. This gives a lower bound beyond the exhaustive census.

## Through 32 bits

[Download the offline atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/order32/index.html) and open the saved HTML file. [Read the census](reports/32-census.md) · [Top ten](reports/31-leaders.md) · [Six-input theorem](reports/30-six-inputs.md) · [Arithmetic interpreter](reports/29-indices.md) · [All programs, gzip CSV](results/order32/programs.csv.gz)

Of **2,148,823** closed programs, **283,278** always produce Church numerals. All have eventual formulas. The fastest in this class is `00010101101000010110000110101010`. With F(x) = x^x and G(x) = F repeated x times on x, it returns the numeral for G repeated n^n times on n at positive inputs. Nine new 32-bit programs outrun the previous leader.

[The complete numerical order](reports/34-order.md) places all 283,278 programs in **[633 eventual laws](results/order32/numerical.csv)** across 623 numerical layers. Of 200,028 distinct pairs of laws, 178 cross infinitely often and 31 tie infinitely often with only one side winning on the remaining tail residues. The viewer opens on two 32-bit towers that trade places with parity. See [automatic loop comparisons](reports/33-towers.md), [all incomparable numerical pairs](results/order32/incomparable.csv) and [the 2,284 integrated recurrences](results/order32/recurrences.csv).

The wider size ordering includes 2,105,799 programs and allows finitely many undefined inputs. There are [685 open domains](results/32/frontier.csv) and 3,540 open eventual numeral tests. The all-input numeral test is complete. See the [order replay](reports/34-order.md#reproduction-and-limits) and [underlying census](reports/32-census.md#replay-and-checks).

## Growth atlas through 29 bits

[Download the interactive atlas](https://raw.githubusercontent.com/rain-1/church-growth/main/results/growth/index.html) and open the saved HTML file locally. [Read the report](reports/24-strata.md) or browse [all 2,247 laws](results/growth/laws.csv). The [membership index](results/growth/members.csv) lists 348,111 programs with exact eventual comparisons. The [remaining 4,694 total programs](results/growth/unplaced.csv) have open growth classifications. The order is complete through 22 bits.

## Does the answer represent a number at 29 bits?

Growth comparisons allow finitely many undefined inputs. Through 29 bits this admits exactly the total programs. The [shape census](reports/27-numerals.md) decides the stricter question for every program. **49,459 always return a Church numeral.** Another 21,178 eventually do so after early exceptions. Just 315 eventual verdicts remain open. The [ledger](results/numerals.csv) and interactive atlas distinguish these cases. [The missing binder](reports/28-exchange.md) explains two counterexamples too large for the ordinary evaluation budget.

## Three questions

1. What is the domain? Keep partial functions. A single diverging input refutes totality. Proving mixed behaviour takes a converging input as well.
2. Among total programs of at most b bits, what is the largest output at input n? The [12-bit envelope](reports/02-growth.md) is exact for all n. The larger leaderboard uses only measured scores of proved-total programs and reports missing scores.
3. Which functions eventually dominate others? A sample maximum cannot answer this. The [iteration hierarchy](reports/02-growth.md) gives an infinite strict chain. The [one-hole construction](reports/03-domains.md) shows how far out a failure of totality can hide.

## Exact domains through 29 bits

All 353,623 closed programs through 29 bits have domain proofs. Counts include distinct syntax trees with the same behaviour and programs that ignore their input.

| Verdict | Exactly 29 bits | Through 29 bits |
|---|---:|---:|
| Total | 156,016 | 352,805 |
| Nowhere defined | 265 | 663 |
| Mixed | 79 | 155 |
| Open | 0 | 0 |

The [818 non-total programs](results/failures.csv) first fail at zero (663), one (115), two (36) or three (4). Every domain through 29 bits is an initial segment or all inputs. The smallest recovery needs 30 to 31 bits and the smallest internal gap needs 30 to 33 bits. The [33-bit example](reports/08-gaps.md) misses every odd input from three onward.

The [103 former holdouts](results/exploratory/scan29.csv) have a [rule-by-rule ledger](results/proofs29.csv). Read about [six arrangements of three leaves](reports/19-ranks.md), [a substitution calculus for divergence](reports/20-persistence.md), [cubic output laws](reports/21-layers.md) and [cycles under self-application](reports/22-returns.md). The [census report](reports/23-census.md) explains how the same rules gave [122 proofs at 30 bits](results/transfer30.csv), leaving [151 open domains](results/frontier30.csv). Earlier investigations are preserved in the [notebook](reports/README.md) and [pilot](results/pilot/summary.csv).

Columns 0–4 give exact sizes, D for proved absence of a full normal form, or ? for missing size. A total row can contain ? even when a proof guarantees a finite answer. The positive policy and judgment count describe one proof search, with zero checked separately. They do not measure shortest proofs.

## Reproduce the 29-bit edition on goblin

Python 3.13 standard library. Run from a checkout on goblin.

    python3 atlas.py --bits 29 --upto 4 --jobs 6
    python3 study.py
    python3 numerals.py
    python3 strata.py
    python3 verify_growth.py
    python3 first_failure.py
    python3 gaps.py
    python3 replay27.py results/exploratory/scan29.csv
    python3 frontier.py 29
    python3 recoveries.py
    python3 -m unittest -v
    python3 atlas.py --program 000101100001101010 --upto 5

The census overwrites results by default. Use --output with a different folder for experiments. The individual program command prints the same fields as a census row. The stack evaluator limits shared states, so a larger input can be much harder than a very large answer represented compactly.

The BLC utilities and normal-form counters come from [Lambweh at c14ede9](https://github.com/rain-1/lambweh/tree/c14ede9). The positive-input prover adapts its iterate_classes.py, free-variable calculation and numeral recognizer to a universally quantified input. This repo runs independently. The exploratory census relies on Python implementations and mathematical arguments. The [Lean library](reports/355-lean.md) and [ordinal bridge](OrdinalBridge/README.md) check the individual theorems listed there.
