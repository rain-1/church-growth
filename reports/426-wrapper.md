# 426. Eighty answers in Melo's wrapper

**Seventy of the original 455,033 programs remain open.** This round settled 80 of the 150 questions left by [413](413-bridge.md). Two normalize below Melo and 78 have no full β-normal form. The most striking positive result is [140](425-wall.md), with at least $2^{872\,415\,232}$ variable occurrences in its answer. The other, [45](424-price.md), has an exact 128-digit size.

[All 150 results](../results/round49.tsv) · [70 open programs](../results/wrapper-open49.tsv) · [259 weak-head witnesses across 45–50 bits](../results/heads49.tsv)

## The census

As in [411](411-wrapper.md), write the 49-bit source as $(\lambda u.u\,u)(\lambda x.x\,(x\,B))$ for any 29-bit B in the scope of x. The row number counts just the wrapper lines in [the previous ledger](../results/open49.tsv), starting at one. Thus wrapper 114 and feedback 114 are different programs. The competition counts the unshared BLC syntax bits of a full β-normal form without η. A weak-head verdict asks only if call-by-name ever reaches an exposed lambda.

| Slice | Starting questions | Below Melo | Full divergence | Still open |
|---|---:|---:|---:|---:|
| B closed | 20 | 1 | 7 | 12 |
| B uses x | 130 | 1 | 71 | 58 |
| Total | 150 | 2 | 78 | 70 |

In the entire wrapper the totals are **230,044 below, 224,918 divergent, Melo itself, and 70 open**. Start at the table in 411, add the 26 smaller answers and 170 divergences of 413, then the two and 78 above. The open list shows B in named lambda notation and gives the archived head verdict. Of the 70 open full questions, 36 already reach a lambda. The other 34 also lack a head verdict here. Neither this wrapper nor the separate [326 feedback probes](419-portfolio.md) exhausts 49-bit syntax. No 49-bit improvement or optimality result follows.

## What was already in Lambweh?

The baseline is [02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7). Report 413 reconstructed the later verdicts for programs present in the post-graph sweep. Absence from that list says nothing by itself. In particular **42** wrapper questions were already processed at earlier stages. The native filter accounts for three, with the others found by checking the earlier goal lists, including head divergence where the full search was inconclusive. The [round driver](../round49.py) re-establishes the outcomes on all 42 sources. Forty-one diverge and one is the factored normalizer at 45. It never uses absence as evidence.

Of the remaining 108, **38** now have full answers. Eight of these also appear in later local Lambweh work, at rows 3, 17, 20, 31, 32, 46, 57 and 62. The four CTL search hints came from that work. All eight were checked again with the pinned code. This is coverage relative to named data, without a claim of priority.

| First successful method in this round | Outside the 2,341 archived full questions | Inside |
|---|---:|---:|
| Finite return tables | 40 | 26 |
| Delay rates | 1 | 0 |
| Demand-driven flow | 0 | 7 |
| Bounded-stack control flow | 0 | 4 |
| Exact pricing | 1 | 0 |
| Protected composition | 0 | 1 |
| Open | 0 | 70 |

## Changing what a closure remembers

The [optional returns argument](https://github.com/rain-1/lambweh/blob/02892ad/reports/127-optional.md) bounds every finite return of each operator and operand pair. [422](422-padding.md) describes the induction. An empty set can prove weak-head divergence. For full normalization, also test quotation by feeding a closure fresh rigid arguments. Where **all** binders are used, [the eager and strict variants](https://github.com/rain-1/lambweh/blob/02892ad/reports/121-returns.md) can demand more, since any normalizing λI term is strongly normalizing. In strict mode a new partial application must survive opening its missing arguments with neutrals. The driver checks relevance on both the original and the compiled rules before using these modes.

The underlying calculus stays fixed. What changes is the point at which we build a closure and which values are visible when we truncate its arguments. Consider four compilations.

| Compiler | Binder group | Capture arguments |
|---|---|---|
| lift | Maximal consecutive lambdas | Outer variables |
| hoist | One lambda | Maximal independent pieces, including closed applications |
| split | One lambda | Outer variables |
| block | Maximal consecutive lambdas | Maximal independent pieces using an outer variable |

The last two are implemented in [compile_blocks](../round49.py). For block, first recursively compile the body with distinct indices for the outer variables and the new parameters. Walk it top down. If a subtree mentions an outer variable and none of the new parameters, save the whole subtree as a capture and stop descending there. Share equal captures. Leave closed combinators alone. For split do this only at single outer variables. Put captures before the new parameters in the fresh rule. Replace the abstraction by the new combinator applied to its captures.

**Preservation.** Substitution of those very captures for the initial parameters reconstructs the compiled body with its remaining variables untouched. The implementation checks this syntactic identity at every abstraction. Induction on the source, expanding the fresh definitions and contracting the capture applications, recovers the source up to renaming. Hence existence of a weak-head lambda and existence and size of a full normal form are preserved by confluence. Each capture occurs at least once. If every old parameter occurs, it still occurs either at a use or in a capture application. This justifies retaining the stronger non-erasing tests after compilation.

For example, wrapper 94 has $B=\lambda a.x\,(\lambda b.a\,C_0\,(a\,b))$. The block compiler can capture the partial application $a\,C_0$ when constructing the inner lambda. Its depth-three full proof uses 35 tags and 254 call rows. [The ledger](../results/round49.tsv) records the first witnesses, with split at 4 and 8, block at 73, 94 and 97. Some also have other proofs. The new representation is particularly useful in the head comparison below.

## Other proofs and limits

* Row 123 matches [the sum rule](https://github.com/rain-1/lambweh/blob/02892ad/reports/39-delay-rates.md) with outer multiplicity two and inner multiplicity three.
* Seven flow proofs run [lazy_flow](https://github.com/rain-1/lambweh/blob/02892ad/lazy_flow.py) on the source or a one-binding β-expansion. The driver raises the C++ cell cap from 16,384 to 65,000. It checks each expansion by contraction, and the original Python verifier checks the complete flow certificate. The active cell counts at 20, 30 and 60 exceed the original cap. A recipe stores the mode, expansion path or equality sign, actual input, policy and cell count.
* Rows 31 and 32 have weak-head CTL certificates. Rows 57 and 62 have full ones. For 31 take two head steps first. Each recipe gives the mode, prefix length, projection depth, forwarding flag, fact cap and actual states. The one-frame search is followed by [independent validation](https://github.com/rain-1/lambweh/blob/02892ad/check_ctl.py).
* A return recipe gives compiler, depth, mode, constructor tags, call rows and empty rows. The last three fields are check statistics. The replay regenerates the proposed tables and verifies the inclusions. Five additional head proofs at 88, 94, 96, 97 and 114 are checked separately in [check_round49.py](../check_round49.py). An eager or full certificate alone cannot imply weak-head divergence.

## Transfer across six sizes

[The head experiment](../heads49.py) starts with all 4,840 head questions marked unknown in [the archived panels](https://github.com/rain-1/lambweh/tree/02892ad/results/halting). It tries the two new structural arguments first. Then for each of lift, block and split in order it tries depths four and two, with 2,600 propagation events per attempt. Each column gets only the first success. This is an ordered comparison, so the numbers do not measure independent coverage or subsumption.

| Bits | Questions | [Copies](423-copies.md) | [Padding](422-padding.md) | Lift | Block | Split | Proved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 45 | 21 | 0 | 0 | 0 | 1 | 0 | 1 |
| 46 | 86 | 0 | 0 | 0 | 0 | 0 | 0 |
| 47 | 387 | 5 | 0 | 12 | 6 | 1 | 24 |
| 48 | 635 | 6 | 0 | 23 | 19 | 1 | 49 |
| 49 | 1,191 | 12 | 1 | 27 | 24 | 7 | 71 |
| 50 | 2,520 | 13 | 0 | 65 | 29 | 7 | 114 |
| **Total** | **4,840** | **36** | **1** | **127** | **79** | **16** | **259** |

These are all weak-head divergences, including the four outstanding questions from 419. The two alternative compilations contribute 95 after ordinary lifting at the specified budget. Of the 259 proofs, 34 overlap head answers in the later local source and extended-CTL ledgers. Other independent results exist too. For example, the 45-bit success already has a separate algebra proof in the local reconciliation. The local comparisons are background only and are unnecessary for replay.

At 49 bits, 58 of the 71 head proofs also answer an archived **full** question. Fifteen overlap the [previous 194](419-portfolio.md), five overlap this wrapper round, leaving 38 additional answers beyond those lists. The union now covers **270 of the 2,341** full questions, with 265 divergences and five normalizers. This leaves 2,071 relative to that archive and these lists.

## Replay

From the repository root with the pinned Lambweh beside it, use Python 3.11 or later and g++ with C++17 support. The first command checks the positive wrapper recipes and reproduces the saved open rows as such. The second regenerates every positive head proof, checks the joins, tests 360 small normalizers and produces the current open list.

~~~sh
python3 -BO round49.py ../lambweh > /tmp/round49.tsv
diff -u results/round49.tsv /tmp/round49.tsv
python3 -BO check_round49.py ../lambweh > /tmp/wrapper-open49.tsv
diff -u results/wrapper-open49.tsv /tmp/wrapper-open49.tsv
~~~

For rediscovery including the bounded failures, with the four CTL hints retained, run

~~~sh
python3 -BO round49.py ../lambweh --discover > /tmp/discovery49.tsv
diff -u results/round49.tsv /tmp/discovery49.tsv
python3 -BO heads49.py ../lambweh > /tmp/heads49.tsv
diff -u results/heads49.tsv /tmp/heads49.tsv
~~~

Timeouts, open rows and unsuccessful attempts make no mathematical claim. The proofs in these notes are handwritten with executable checks. No new Lean certification is claimed.
