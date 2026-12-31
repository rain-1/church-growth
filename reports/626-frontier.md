# 626. Fourteen challengers to Clock and a power-of-two domain

> **Update.** [Cascade beats Clock](631-frontier.md). Seven unrestricted comparisons remain open. The counts below describe the previous round.

**Clock still leads among the programs compared so far.** Eleven of the [last 25](620-frontier.md) unrestricted candidates at 37 bits now lose. The first open program also fails to normalize on an entire arithmetic progression. That discovery disqualifies it from the *total* race while leaving its unrestricted growth open.

[14 comparisons with Clock](../results/round626/open37.csv) · [28 possible total rivals to P](../results/round626/total37.csv) · [Proof ledger](../results/round626/ledger.csv) · [Larger sizes](../results/round626/transfer.csv) · [Replay](626-replay.txt)

## Two separate questions

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. Compare the records at the same cutoff N.

$$R_X(N)=\max\big(\{-1\}\cup\{k:\exists n\le N,\ X C_n\longrightarrow_\beta^* C_k\}\big).$$

A divergent computation and a wrong-shaped normal form each leave the record alone. Totality means a full normal form on every input starting at zero. The two leaders are

~~~text
37.17419800  Clock = λm.m m (λx.x (λa b.b a x)) m
37.17253322  P     = λm.m (λx.x x (λa b.b a x)) m
~~~

| Question at 37 bits | [606](606-census.md) | [614](614-frontier.md) | [620](620-frontier.md) | Here |
|---|---:|---:|---:|---:|
| Could the record beat every total computable function? | 103 | 44 | 25 | **14** |
| Could the record beat Clock? | 130 | 44 | 25 | **14** |
| Could a total program beat P? | 146 | 81 | 61 | **28** |

The first two queues still coincide. The third shares 12 of these 14. Its other 16 programs already have upper bounds sufficient to lose to Clock. There are **30 distinct sources** left across the two races, down from 64. No minimum length changed. The shortest record dominating every total computable function still lies between [37](606-census.md) and [90](551-wire.md) bits.

## What closed the comparisons?

| Proof | Removed against Clock | Removed against P |
|---|---:|---:|
| [621. A square fails on odd multiples of three](621-strip.md) | 0 | 1 |
| [622. Three infinite returns and an operator rebuilt every step](622-updates.md) | 4 | 4 |
| [623. Counting wrappers in a fixed point](623-fixed.md) | 4 | 3 |
| [624. Halving, parity and a self-call](624-more.md) | 3 | 2 |
| [625. A constructor and its waiting powers](625-classes.md) | 0 | 23 |

Of the 34 new bounds on distinct sources, all are eventually below $L=F_{\omega\cdot2}$ in [our hierarchy](167-landmarks.md). The [comparison chain](620-frontier.md#why-these-bounds-suffice) puts L eventually below P and Clock at the same cutoff. A finite initial segment is absorbed into an increasing unbounded ceiling. In particular ten of the eleven new unrestricted decisions have **eventually constant** records. The exception, 18670552, earns n at multiples of six on the tail, returns a nonnumerical normal form at three modulo six and fails before weak head elsewhere.

### The program that recognizes powers of two

~~~text
37.17784984  λm.m (λa b.a (λc.b) b a) m m
~~~

For every input from nine onward, this program normalizes exactly when the input is a power of two. It never scores on this tail. The [proof](624-more.md#the-halving-test) exposes a list of operands. If the remaining length is even and at least four, a block of unused binders consumes exactly enough operands to halve the length. At length two it returns a nonnumerical power. At odd length above one it forces a collision before reaching the first lambda.

The wrapper bound in that proof applies to every **successful** call. The evaluator can therefore use it to eliminate all hypothetical finite executions of a collision, without first having to decide which arguments normalize.

### Same operator, different use of the first square

~~~text
37.13772261   λm.m (λx.x x) (λa b.b (b m a))
41.206192121  λm.m ((λx.x x) (λa b.b (b m a))) m
~~~

The 41-bit version iterates the first square on the input. [The class argument](625-classes.md#exactly-one-square-is-allowed) gives a ceiling below L. The smaller program feeds the square to itself. For every odd multiple of three the [four-step return](621-strip.md#a-four-step-return) reproduces the constructor often enough to recreate the very subcomputation that produced it. The source has no full normal form on that progression. This leaves five residue classes modulo six to understand.

A useful limit of the method is now explicit. On inputs 5 and 17 the same [internal tower calculation](621-strip.md#why-the-same-modulus-cannot-handle-all-odd-inputs) returns different shapes despite agreeing on all the residues used in the proof. The first period that breaks the calculation here is five. A next test is to let the table discover its own periods and track which heights require each one.

## Transfer and replay

[The driver](../frontier626.py) checks source ranks, BLC and displayed terms against the two saved 37-bit queues. It tries the original term and the [same bounded forward reductions as 620](620-frontier.md#how-the-proofs-transfer). These preserve normal forms and their existence by confluence. Every exclusion against Clock matched the original program. Three additional total comparisons use a reduct in the argument-list rule. The ledger records the previous bound, incoming queue membership, first applicable proof with its route and matched BLC, and all matching rule names. A partiality result alone only removes the source from the total queue.

In the [selected pool at 38–41 bits](../results/round620/remaining.csv) all new matches were at 41. There were 15 ceilings from 622, two from 624 and one from 625. Three more programs have the 621 failure progression and still need ceilings. This leaves 178, 346, 888 and 2,185 respectively, or [3,597](../results/round626/remaining.csv) across that pool. These counts describe the saved screen, without claiming an exhaustive new census at larger sizes.

~~~sh
set -e
for s in updates622 fixed623 more624
do
  python3 -B "$s.py"
done
python3 -B -m unittest test_strip621 test_updates622 test_more624 test_classes625 test_frontier626 test_towers615 test_odd37 test_nested617 test_probes618 test_frontier620 test_demand608 test_arguments609 test_copies610 test_square526 test_word613
python3 -B frontier620.py
python3 -B frontier626.py
~~~

The [saved run](626-replay.txt) passed 62 tests and reproduced both rounds byte for byte. It includes 37,188 symbolic product checks in 621. The soundness arguments and unbounded inductions are handwritten. No timeouts are counted as proofs.
