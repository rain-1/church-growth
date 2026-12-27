# 283. Divergence first pays at 33 bits

The smallest cost at which a program that fails to normalize can eventually beat **every** total competitor of at most the same cost is **33 bits**. A witness is

```text
000101100001100000010110110111010
D = λm. m (λx. x (λa b. b a x)) m
```

It returns a number once every six inputs. It does so well on those sixes that a total competitor cannot catch up even on the fifth missed input.

## What counts as a win?

Charge only the length of the closed program P in binary lambda calculus. Supply $C_n=\lambda f x.f^{[n]}x$ for every $n\ge0$. Use full normal-order β-normalization without η. Write $u_P(n)=k$ only if the result is literally $C_k$ up to renaming. Use [the running record](275-partial.md)

$$
R_P(N)=\max\big(\{-1\}\cup\{u_P(n):0\le n\le N,\ u_P(n)\text{ defined}\}\big).
$$

A total program needs a β-normal form at **every** input. It may return the wrong shape infinitely often. Such misses and divergence both leave the score alone. They have different consequences for totality. A search timeout establishes neither one.

We seek the least b for which there exists a non-total P of b bits such that for every total Q of at most b bits, $R_P(N)>R_Q(N)$ at every sufficiently large N. There are finitely many rivals, so a common eventual cutoff exists if each individual comparison holds. We do not compute that cutoff.

## Why the jump is so large

[The reset calculation](278-reset.md) gives these exact outcomes for D.

| Input | Outcome |
|---|---|
| Multiples of six, including zero | Literal Church numeral |
| Odd numbers from three | No weak head normal form |
| One and the remaining even numbers | Nonnumerical normal form |

Start with the input numeral and apply $X\mapsto X(\lambda a b.b\,a\,X)$ exactly n times. Three updates from an even numeral produce another even numeral. That new index determines how many times the inner operations run **in the next block**. The first block already expands the argument enough to absorb the gaps in the score. More precisely, for $N\ge6$ take $n=6\lfloor N/6\rfloor$. The first reset reaches at least $8n\ge2N+3$. The second has room for N rounds of the hierarchy construction in note 278. In [the convention of note 167](167-landmarks.md) this gives

$$
R_D(N)\ \ge\ u_D(n)\ >\ F_{\omega^2+\omega}(N)\qquad(N\ge6).
$$

Here $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and a limit uses its fundamental sequence at x. In particular $F_{\omega^2}(x)=F_{\omega\cdot x}(x)$.

The new upper bound goes in the other direction. For **every total** Q through 33 bits there is a fixed finite r such that eventually

$$
R_Q(N)<F_{\omega\cdot r}(N)<F_{\omega^2}(N).
$$

The distinction between fixed and variable r does the work. [The new application calculus](285-word-budget.md) permits a loop that repeatedly improves a map. Its generic step may itself loop on data. It cannot run another such map-improvement loop. A Boolean in the proof search enforces exactly this restriction. This supplies a quantitative argument where an unqualified normalization proof would be of little use.

## First prove the lower bound on program length

[The domain audit](284-small.md) accounts for all 2,148,823 programs through 32 bits. Of these 2,141,268 already had totality proofs and 6,858 had finite domains. Of the 697 left, 28 have totality proofs here and all 669 others have primitive recursive bounds on their records. These conclusions need not be disjoint as mathematical properties.

Up to 28 bits all non-total programs have finite domains by the [earlier audit](276-budget.md). Identity, available at four bits, beats any constant record eventually. There are no shorter programs. At 29–32 bits [the 29-bit feedback program H](277-feedback.md) is total and eventually exceeds every primitive recursive function. Thus **every smaller non-total program eventually loses to a total one within its own budget**.

## Then exclude all total rivals

Through 29 bits [H and P](280-exchange.md) suffice. Their records are eventually bounded by $H(N+1)$, itself below $F_\omega^{[2]}(N+1)$ eventually, which fits below $F_{\omega\cdot2}(N)$. The [other programs](276-budget.md) lie below H. From 30 through 33 we ran a new comparison on **all programs**, including those already known total and those missing infinitely many numerical answers.

| Bits | Closed programs | First pass below D | Passed to second stage | Further bounds | Excluded by divergence | D itself | Unresolved total rivals |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 293,840 | 292,865 | 975 | 972 | 3 | 0 | 0 |
| 31 | 522,913 | 521,354 | 1,559 | 1,552 | 7 | 0 | 0 |
| 32 | 978,447 | 974,774 | 3,673 | 3,648 | 25 | 0 | 0 |
| 33 | 1,761,907 | 1,756,302 | 5,605 | 5,521 | 83 | 1 | 0 |

Together with 353,623 programs through 29 bits this covers **3,910,730** closed sources. The divergence column counts first-use exclusions. It is not a census of all divergers. The two passes ask different questions. A program may be known to lose to H in the first audit yet be excluded by a divergence witness here.

## Proof obligations behind the counts

[screen33.py](../screen33.py) checks each bit length separately, using the [32-bit archive](../results/32/programs.csv.gz) and [33–34-bit archive](../results/34/strict.csv.gz). Every source is parsed as closed, re-encoded and checked for uniqueness. The number must equal the independent BLC counting recurrence. A complete run regenerates the first-pass counts and every row passed on to [partial33.py](../partial33.py).

* `strict` uses the earlier [comparison through 34](39-diagonals.md), including the smaller strict winners. These records are eventually below $F_\omega^{[2]}$. No negative strict verdict excludes a competitor.
* `direct` and `absent` use [numeral obstruction](28-exchange.md) on the positive inputs or on every residue of a tail. `probe` uses the two [shape and exponent tests](275-partial.md). A malformed rigid head cannot turn into a numeral by normalizing its operands. The claim is conditional on numerical success throughout.
* `data-*`, `dag` and `index` have the primitive recursive bounds of [note 276](276-budget.md). `dag-extra` uses the same argument with cap and modulus $(8,6)$ or $(12,12)$, covering every residue. Only modes 0–2 are used for these bounds. Modes 1 and 2 can fold a recognized numeral into an integer slot during an iteration or at power creation. Restore the exact index by counting the letters in the successful fresh-name readout, using previously completed calls. The readout is not allowed to launch a nested readout. Folding an identity stores the unit. This adds only a fixed number of earlier data operations per abstract transition. The size of an actual loop comes from the concrete counter. Mode 2 may remove an η expansion, covered below.
* The second stage uses unused input binders, [lazy word exclusion](284-small.md), [application algebras](285-word-budget.md) and [tail and individual failure proofs](286-reject.md). A divergence witness always refers to the source itself. The `@` suffix gives the input. This column alone makes no assertion about the record. Among 11,812 second-stage rows, 7,943 used the new delayed flow, 3,140 dropped an unused input and 421 used the word checker including its two special feed rules. These are counts in this order, not independent coverage.
* Five short rows reuse [note 284](284-small.md). The last 21 at length 33 use [stacks and shorter reductions](287-append.md), [repeated squaring](288-square.md), [three diagonals](289-period-three.md), [moving an argument](290-shift.md) and [the weighted swap](291-swap.md). The three argument rules recognize two arbitrary application trees as independent clocks. The other finite lemmas match the complete sources. The divergence witnesses from the demand table require zero probes.

### Why changing the term is safe here

If $P C_n$ reduces to $C_k$ with $k\ge2$, appending a copy of $C_n$ for $n\ge2$ gives $C_{n^k}$, with $n^k\ge k$. Repeat for any fixed number of probes. A conditional upper bound for the probed expression, or absence of numerical answers there, therefore suffices. Indices zero and one are already bounded.

Forward β steps preserve numerical successes by confluence. Forward η contractions preserve the particular successes with $k\ge2$. Here one needs a little more than βη confluence, since a wrong-shaped β-normal form can be an η expansion. A single η contraction out of a term with a competing β step can be followed by zero or one β step to meet the β result after zero or more η contractions. For disjoint positions commute the steps. Inside a substitution, contract the residual η redex in each surviving copy, renaming bound variables fresh. At the two boundaries $(\lambda x.F x)U$ contracts either way to $F U$, and $\lambda x.(\lambda z.V)x$ contracts either way to $\lambda z.V$ up to renaming when x is fresh. This proves the square. Iterate first over an η sequence against one β step, then over the normalization. The target $C_k$ has no η redex for $k\ge2$, so the simplified program still has this literal β-normal form. We never infer failure of totality just from a failed numerical probe.

## Reproduction and limits

Run from the root of the repository.

```sh
python3 partial_reset.py
python3 small_partial.py
python3 screen33.py
python3 partial33.py
python3 rivals33.py
python3 -m unittest test_partial33 test_partial29 test_finish41b test_round10.Mathematics
```

The first pass accepts lengths on the command line for a split replay. See the [domain supplement](../results/partial32.csv) and [comparison files](../results/partial33). For each size `counts` lists first-pass methods, `screen` gives the original BLC and its simplified term for the residual rows, and `proofs` gives the corresponding conclusion and method. The `open` row in `counts` is the input to the second pass. It is not a final holdout count. The two stages use the archived proofs and mathematical lemmas above. They are executable audits, not Lean certificates.

This proves a minimum against all total competitors. It does not imply D is unique, that D beats every other partial program or that it beats every program with only finitely many divergences. [A separate pass](292-rivals.md) investigates the 83 branches where a failure of totality alone sufficed for the main proof.
