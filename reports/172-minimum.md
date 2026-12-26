# The smallest program above every fixed row below hyper-Ackermann

**Our computer-assisted answer is 41 bits.** This is a result relative to the published strict census, including its negative decisions and the mathematical rules behind its positive labels. It combines new hand proofs and executable checks. There is no Lean verification of the full result.

## Exactly which minimum?

The input is $C_n=\lambda f x.f^n x$, starting at zero. Count the bits of the closed BLC program alone. For every input require the full β-normal form to exist and be a literal $C_{u(n)}$, without η. Write $U(n)=\max_{m\le n}u(m)$. Our record in unshared BLC bits is $5U(n)+6$.

Use the [hierarchy and fundamental sequences of note 167](167-landmarks.md), with x iterations in the successor rule. The property is

$$
\forall \alpha<\omega^\omega\quad \exists N_\alpha\quad
\forall n\ge N_\alpha,\quad U(n)>F_\alpha(n).
$$

It is equivalent here to beating every $F_{\omega^j}$ for **fixed finite** j. The threshold may depend on j. Calling the program hyper-Ackermann-scale refers to this property. An eventual win over $J(n)=F_{\omega^\omega}(n)$ at matching inputs is a strictly stronger target.

The witness is [41-bit case 18](114-arrows.md), zero-based rank 212276627.

```text
00010101011000000001010110111011010101010
H = λh f y. y h f y
R = λn. n H n n n
```

The input itself chooses how often to transform a rule acting on functions. The [derivation](162-transformers.md) proves the numerical recurrence and checks zero and one. For $n\ge6$ its index satisfies $J(n-1)<r(n)<J(n)$. See [the two-call proof](167-landmarks.md). It therefore wins against every fixed row in the question but loses to J itself. The [49-bit strict upper witness](167-landmarks.md) for the stronger target still leaves its minimum somewhere from 41 to 49 bits inclusive. This result also leaves the identity of the fastest 41-bit program open.

## Accounting for the lower bound

Through 38 bits use [the earlier maximum](84-ceiling38.md), whose index is below two calls of $F_{\omega+1}$ and hence eventually below $F_{\omega+2}$. At 39 and 40 bits the original question was universal numericality, and the published scans were never intended as growth rankings.

| Size | Closed programs | Archived yes | Archived no | Archived open |
|---:|---:|---:|---:|---:|
| [39](../results/39/summary.csv) | 70,125,402 | 7,893,373 | 62,232,000 | 29 |
| [40](../results/40/summary.csv) | 130,880,047 | 14,589,891 | 116,290,012 | 144 |

An archived no is excluded by the strict domain condition. The next two sections explain the upper bounds for the other columns. The last column needs no assumption that the sampled behavior continues.

### A bound from the structure of the earlier proofs

Use the [first-order budget lemma](169-words.md). For each fixed source it suffices to reconstruct its result by a fixed recipe on data and first-order routines, allowing counted loops that replace a tuple of such routines. A first-order routine can take an arbitrarily large integer, word or tuple of data. Passing in a new arbitrary function on each call is a different operation. The distinction matters because the 41-bit witness actually uses this extra freedom.

Here is the audit by proof mechanism. These are counts of programs, including all positive labels of the initial pass. The [executable groups](../ordinal40.py) reject unlisted positive labels. Names in a group describe the proof technique, with no assertion of a sharp growth class.

| Archived mechanism | 39 | 40 |
|---|---:|---:|
| Data calculations, finite cycles and structural reductions | 7,890,390 | 14,584,408 |
| First-order routines and finite test tables | 2,165 | 4,349 |
| Height and word calculations | 37 | 145 |
| Shared β-reduct with a program through 38 | 781 | 989 |
| Total | 7,893,373 | 14,589,891 |

The argument is a translation of the **derivations**, not a suggestion that passing a bounded test gives an output bound. Restore exact natural numbers where a proof retained only a lower bound, a parity or a residue. Along a successful proof an arithmetic transition is justified for all represented values. Allocate a separate integer for each occurrence, including the length of a string of applications of a rigid letter. A shared node in a proof can be unfolded for each use. Equal abstract tags need not have equal integers. An unknown subterm that will be discarded needs no numerical bound. Here is the accounting for the unbounded parts of the algorithms.

1. **Direct calculations, indices, reduction and cycles.** In [the numeral interpreter](../numerals.py) a successful proof consists of finite closure evaluation, recognition at rigid letters and positive repetition. A closure carries its fixed body and the numerical slots of its environment. A direct numeral action repeats a map, numeral on numeral is exponentiation and a power of a power multiplies lengths. The repeated shape in a loop gives a finite body on those slots. Execute the body the actual count of times, splitting off the initial steps and final partial cycle as in the proof. [Symbolic reduction](../symbolic.py), [residue arithmetic](../power35.py) and [shared evaluation](../dag38.py) also use finite compositions, branches and counted repetition on a fixed derivation. A step that drops an opaque prefix and certifies the answer from a bounded suffix needs only the suffix. An asserted equality of the resulting letter chain with an arbitrary length represents its shape. To recover the actual length, count individual letter applications and compose the associated data routines. These rules have no variable for an arbitrary transformer on maps.
2. **Structural reductions.** The [stack proofs](85-stacks-and-probes.md) peel or add a known number of wrappers, or keep an opaque payload intact and count the levels above it. Compute the exact heights and residual counts before passing them to a finite orbit. The [transport](../lift36.py), [cancellation](../balance40.py), [history](89-history.md) and [folding](95-folding.md) arguments use explicit clocks, counts of constant binders and applications, power towers and finite sequences of updates of them. A shift or cancellation yielding a literal identity, zero or constant needs only its surviving expression. A shift into a lower block uses the height calculation in item 4. In particular compression of a long stack does not make the number of copies a constant. Unroll the count or compute the resulting arithmetic exactly.
3. **Maps, pairs and observations.** [The carrier proof](../carrier.py) can replace a current map with a new one. Its abstract H has only the numerical interface $N\to N$. An implementation of an H step treats the old map as a first-order subroutine on an index and may call it in a counted loop. A repeated H step thus builds the next routine with a *fixed* recipe. A list in the carrier represents an append, a power of a list repeats the append, and the nested case supplies the list as an argument. For [observations](../observe40.py), [pairs](../proof37.py) and [power tests](87-powers.md), keep one numerical procedure per guaranteed column. Its parameters are actual indices, exponents, word lengths and the data from fixed probes. The self argument designates this row's own object, never a new arbitrary routine. A column on $X^{[q]}$ takes q as data. If a probe returns another partial table, each retained inner column just takes the outer and inner data as one tuple. A constant carrying the current object uses the same convention. Missing cells authorize no calls. The update proof describes each new column by finite calls to the old ones, arithmetic and counted iteration. Cycle detection selects the shape of the next row. Retain the exact old routines when building the new ones. [The coupled equations for case 331](88-coupled.md) are an explicit example. This translation removes the need to bound the number of map updates by a primitive recursive function, the extra restriction used for the much sharper 38-bit comparison.
4. **Levels.** For [reversal depth](51-depth.md), [right ranks](116-right.md), [level tables](81-squares.md) and the [40-bit extensions](85-stacks-and-probes.md), build an exact evaluator by the well-founded order in the corresponding application lemma. Up to height h store routines indexed by one or two integer heights. Process the maximum height in increasing order and within it the lower argument or smaller operator first as specified in the proof. The number of stages through h is bounded by a fixed polynomial in h. A stage may have to apply earlier stages a number of times given by an actual numerical input or power. That is a counted loop, with integer and block data as arguments. The stage recipes are fixed, including in the case of powers on a diagonal. A long clock for peeling K or R, or eliminating a self-pair, supplies such a count. Fixed letter grammars use explicit composition words, concatenation and repeated finite folds. This is the same accounting as in [note 170](170-blocks.md).
5. **Transfer.** Compare both forward reducts as syntax. β confluence identifies the answers after any input. The comparison program is at most 38 bits, so if the longer program is strict the earlier ceiling applies.

The finite recipe is allowed to be different for every program. Neither a uniform small value of j nor a practical algorithm for printing the outputs follows. The archive is an assumption of this computer-assisted argument. We did not independently derive a new semantic certificate for each of the 22,483,264 archived successes. As an additional check, among the 3,683 and 7,147 positive rows in the two detailed exception ledgers, the new word and block dispatchers independently supplied bounds for 3,307 and 6,160 respectively. Those are overlaps with the preceding table.

### All 173 old frontier rows

The [new ledger](../results/ordinal40.csv) is an overlay. It keeps bit length, zero-based rank, original case, full BLC source, use in this proof, rule, witness or cutoff, and replay parameters. It preserves the earlier files and case numbers.

| Bits | Replayed strict yes with a bound | Rejected | Conditional upper bound | Still competing |
|---:|---:|---:|---:|---:|
| 39 | 11 | 4 | 14 | 0 |
| 40 | 53 | 35 | 56 | 0 |

* **97 replays.** Apply the subsequent 41-bit methods to the original terms or their specified simplifications. There are 33 counterexamples and 64 positive derivations. The allowed positive rule list is separate from the negative list. [Draining](110-depth.md) and [levels](109-case-nine.md) use the height calculation. [Stages](130-stages.md) allow an initial block of copies on a lower seed and use the same two nested stage loops. [Actions](129-actions.md), [observations](99-observations.md) and [mixed orbits](127-mixed.md) give first-order columns as in item 3. Hybrid finite evaluations use item 1. [Pulling a fixed operation through an iterate](119-precompose.md) reduces to the indicated observations or levels. [Composition words](125-words.md) are built by finite concatenation and application of the letters to a word. The two special source proofs use [explicit block and box calculations](155-blocks.md). The word checker also handles both cases, 40.520 and 40.521, independently. We intentionally did not infer a bound from an unrestricted arrow proof. The 41-bit witness itself would pass such a test.
* **Three Lambweh transfers.** 40.934 and 40.946 already diverge as closed operators. For 40.895 the failing input is one. The [through-50 replay](166-through50.md) verifies a full-divergence query after η contraction of the whole call in the latter case. The ledger contains the exact queries with leading-one sentinels. Neither the Church index nor the contributed overlays are used to answer them.
* **Three additional rejections.** 40.331 exposes one binder at two. 40.481 and 40.823 share [a growing-power divergence proof](171-races.md) at three. The latter rule allows arbitrary numerical application trees in the seed and final arguments.
* **70 conditional entries.** 40 have [word bounds](169-words.md) including one η route. Six have [syntax-directed height bounds](170-blocks.md). The other 24 are exact structural matches for the separate mathematical derivations in [note 170](170-blocks.md) and [note 171](171-races.md). Conditional is a statement of what the audit uses. Some of these arguments actually give exact laws or strict numericality. We have not assigned a new full census status to all of them.

For each eligible source there is thus a fixed j whose row eventually bounds its index. The same row eventually bounds its record since the row is increasing and eventually absorbs the finite exceptional prefix. Such a source cannot beat every fixed row. Together with the witness this gives the stated minimum. It does **not** say that all 40-bit programs are below a particular small named ordinal, nor that every individual output or crossover is known.

## Replay and scope

To try just the new rules on your own closed programs, pass one or more BLC strings. No census files or Lambweh installation are needed for this query. The two examples give a conditional bound and an explicit refusal, respectively.

```sh
python3 ordinal40.py 000101011000000101101100001101100011010 00010101011000000001010110111011010101010
```

With Lambweh beside this repository, or `LAMBWEH` set to its path, build its sweep index once if needed. Use a matching [Lambweh checkout](https://github.com/rain-1/lambweh) including the through-50 code.

```sh
(cd ../lambweh && python3 build_lookup50.py)
python3 ordinal40.py
python3 -m unittest test_ordinal40 test_landmarks test_census40 test_continue40 \
  test_ait.Examples.test_boundary test_feedback_ladder.FeedbackLadder.test_levels
```

[The audit](../ordinal40.py) reads both compressed byte streams, checks the grammar totals, label frequencies and every detailed rank, and matches the frontier in order without dropping repeated simplifications. It checks every overlay entry against the indicated algorithm or exact theorem pattern. The tests include refusals on the hyper-Ackermann witnesses, small reductions of the identity laws and a separate check of all six simultaneous columns. The implementation uses assertions and refuses optimized mode. These are computational checks of the case split. The translation from proof methods to ordinal bounds and the special inductions are mathematical arguments, not mechanized proofs.

The checks ran on the user's kbld.uk host after goblin timed out. No fresh enumeration or normalization of 201 million programs is necessary for this replay.
