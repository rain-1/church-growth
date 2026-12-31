# 620. Two regenerating towers and 25 challengers to Clock

> **Update.** [The next round](626-frontier.md) leaves 14 unrestricted challengers and proves partiality for the first remaining square. The counts below describe the earlier frontier.

**Both towers lose.** We excluded 19 of the [44 remaining 37-bit contenders](../results/round614/open37.csv). Clock still has the largest record among the programs compared so far. Its outright victory remains open.

[The 25](../results/round620/open37.csv) · [The 61 possible total rivals to P](../results/round620/total37.csv) · [Every decision by source](../results/round620/ledger.csv) · [Larger sizes](../results/round620/transfer.csv) · [Replay](620-replay.txt)

## The contest

Give a closed BLC program X the input $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal numeral up to renaming earns its index. Compare the records at the **same cutoff** N, starting at zero.

$$R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big).$$

A divergent computation and a wrong-shaped normal form each leave the record alone. Total means having a full normal form on every input, including zero. The two leaders are

~~~text
37.17419800  Clock = λm.m m (λx.x (λa b.b a x)) m
37.17253322  P     = λm.m (λx.x x (λa b.b a x)) m
~~~

| Question at 37 bits | [Before 614](606-census.md) | [After 614](614-frontier.md) | Removed here | Open |
|---|---:|---:|---:|---:|
| Could the record beat every total computable function? | 103 | 44 | 19 | **25** |
| Could the record beat Clock? | 130 | 44 | 19 | **25** |
| Could a total program beat P? | 146 | 81 | 20 | **61** |

The first two queues still coincide. The third shares 22 sources with them. Its other 39 already have ceilings sufficient to lose to Clock. Thus the number of distinct sources we still need to understand fell from 87 to 64. Membership in the total queue means totality is still *possible*. The lower and upper bounds on the shortest program whose record dominates every total computable function remain [37](606-census.md) and [90](551-wire.md) bits.

## Why these bounds suffice

Write $L=F_{\omega\cdot2}$ in [our hierarchy](167-landmarks.md). At sufficiently large N we have

$$L^{[2]}(N)<R_B(N)<R_P(N)<R_D(N)<R_{\rm Clock}(N).$$

The first inequality follows from [B's unbounded number of resets](297-fixed.md). See [614](614-frontier.md#how-far-above-the-new-bounds-is-clock) for the other comparisons and the much narrower windows for P and Clock.

Among **23 distinct decisions**, 21 have record eventually below L. The two needing a larger estimate, 13762644 and 18891179, are eventually below $L^{[2]}$. An increasing unbounded ceiling on all successful scores on a tail absorbs any finitely many earlier scores when we take maxima. Hence all 23 eventually lose even to P. This proof gives no first crossover date.

| Proof | Removed against Clock | Removed against P |
|---|---:|---:|
| [615. Regeneration at the bottom of two towers](615-towers.md) | 2 | 2 |
| [616. When does a self-call survive erasure?](616-fixed.md) | 5 | 4 |
| [617. Nested updates and numerical returns](617-nested.md) | 5 | 4 |
| [618. A second probe and a table of histories](618-probes.md) | 6 | 5 |
| [619. A diagonal with a growing base](619-diagonal.md) | 1 | 1 |
| [613. Words](613-words.md) after reduction | 0 | 1 |
| [600. A common 36-bit reduct](600-wide.md) | 0 | 3 |

## What survives a return?

The two towers start from precisely the same operation. Put $T x y=y M x$ and $U=M T$. Rank **13774143** squares U n times. Rank **13762644** forms $U U U$. Write $V_i=T^{[i]}U$, $q=n^n$. At positive heights,

$$V_i V_j=V_{j-1}^{[q]}V_{i-1},\qquad V_i V_1=V_{nq+i-1}.$$

Two heights fall together until the right height reaches one. Then the next height can exceed **both** starting heights. There is no global decrease in tower height.

The [tower proof](615-towers.md) follows the call that must actually return before evaluation can proceed. It shows the squaring program fails before weak head at **every input from five onwards**. For the triple, odd inputs from five onwards fail the same way. On even inputs a separate procedure calculates with pending powers. Its recursion only needs the preceding even level, even when the ordinary tower heights become huge. This bounds all possible scores. **The exact even hit set remains open.**

A related idea worked twice more. For [13772493](619-diagonal.md) the third square contains a mixed diagonal which regenerates with its base multiplied by $n^{n+1}$. In [17237790](617-nested.md#17237790-a-tower-pays-for-the-next-tower) an update constructs a second operator with a different captured argument. Two descents reproduce the same multiplication. Searching for syntactically identical states would overlook the useful return. The invariant is a family indexed by the base. Both proofs use nonerasure to exclude full normalization. Neither requires failure at weak head.

The distinction matters in [18673874](616-fixed.md#a-delayed-diagonal). The recursive equation contains a copy of the very call we are trying to rule out. For three levels the surrounding expression discards the copy. Only at level four does that context become strict, making the apparent loop real.

## How the proofs transfer

[The driver](../frontier620.py) verifies the archived rank, bits and displayed term. It tries the original source, then up to twelve parallel passes contracting outermost β redexes with an 80-node limit on each candidate. For a closed source X without a leading binder it also tries $\lambda m.X m$. On an actual input that wrapper contracts directly to the original call. No output η rule is used.

A forward β reduct has the same normal form if one exists, by confluence. This also transfers absence of a full normal form. It need not preserve reduction cost. We use this equivalence only for the record. The [ledger](../results/round620/ledger.csv) gives input queue flags, first matching argument, route, pass count, matched BLC and all matching method names. A blank argument leaves the case open. The scope of each rule is in the linked proof.

Rank **13263167** needs one pass to reach the word rule. Three unrelated presentations, **14337620**, **19227993** and **19230017**, take two, two and four passes respectively to reach exactly the same 36-bit program, rank **9528331**. Thus four older comparisons with P close without new asymptotics. All 19 decisions against Clock match the original programs.

We also tried the combined procedures on the [3,694 survivors of a separate screen](../results/round614/remaining.csv).

| Bits | Incoming | Earlier arguments | Arguments 615–619 | Remaining |
|---:|---:|---:|---:|---:|
| 38 | 178 | 0 | 0 | 178 |
| 39 | 346 | 0 | 0 | 346 |
| 40 | 930 | 42 | 0 | 888 |
| 41 | 2,240 | 3 | 34 | 2,203 |

Of the 34 new-rule matches, eight use the two towers, fourteen use nested updates, ten use probes and two use the growing diagonal. The [79 matches](../results/round620/transfer.csv) and [3,615 survivors](../results/round620/remaining.csv) concern this selected pool only. These are additions to the ceiling ledger. Individual sources may have been studied for other questions before. For example [41.163409175](202-strip.md) already had a small counterexample to strict numericality.

## The next square

Only **13772261** survives among the first four incoming ranks. Compare it with the solved 13772493.

~~~text
13772261  λm.m (λx.x x) (λa b.b (b m a))
13772493  λm.m (λx.x x) (λa b.b m (b a))
~~~

Let $G a b=b(b M a)$ for the first and $F a b=b M(b a)$ for the second. They agree on the very probe that drives the large exponents. With $w=n^{n+1}$ and $[x]_w=\lambda y.x^{[w]}y$,

$$G a M=M(M M a)=[a]_w=M M(M a)=F a M.$$

But the second square of G still contains its own constructor. Write $W_i=G^{[i]}G$ and $Y_i=G^{[i]}M$. Then $W_i W_j=W_j(W_{j-1}^{[w]}W_{i-1})$ for positive i and j. In particular $W_1 W_1=W_1 W_w$. For $n\ge2$ this exposes $W_{w-1}G=G(Y_1 W_{w-2})$, and inside it

$$Y_1 W_{w-2}=W_{w-2}(W_{w-3}^{[w]}M).$$

Since $W_{i+1}^{[2]}M=W_i^{[w]}((W_i^{[w]}M)W_i)$, this contains $W_2^{[2]}M$ after descent. This is a smaller obstruction to study. The [ordinary block calculus](170-blocks.md) handles towers seeded by M. Here G itself is still present at the base. The descent alone implies neither convergence nor divergence.

## Reproduction

Run from the repository root with assertions enabled.

~~~sh
set -e
for s in towers615 fixed616 nested617 probes618 diagonal619
do
  python3 -B "$s.py"
done
python3 -B -m unittest test_towers615 test_odd37 test_nested617 test_probes618 test_frontier620 test_demand608 test_arguments609 test_copies610 test_square526 test_word613
python3 -B frontier614.py
python3 -B frontier620.py
~~~

The [saved run](620-replay.txt) passed 42 tests and reproduced both rounds byte for byte. The scripts check syntax, finite identities, boundary cases and accounting. The induction arguments are handwritten. No exhausted search budget is counted as a proof.
