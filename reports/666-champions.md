# 666. At 30 bits the winner depends on parity

[The moving-base proof](664-knots.md) · [All 102 exceptional sources](../results/size666/ledger.csv) · [Earlier winners](660-champions.md) · [Next queue](../results/size666/remaining.csv) · [Replay](666-replay.txt)

**No single program wins eventually through 30 bits.** The 29-bit champion I wins every sufficiently large odd input. One new 30-bit program wins every sufficiently large even input. These are the only two maximal programs under eventual strict dominance. The new one beats the 32-bit J on its stronger, even side.

Pay for a closed BLC program of **at most** the stated length. Supply $C_n=\lambda f z.f^{[n]}z$ free. Admit programs with full β-normal forms on all sufficiently large n. Measure the unshared BLC bit length $s(n)$ of that form under normal order, without η. Compare at the same n. All conclusions below are eventual, with no numerical estimate for the common threshold.

## The podium

~~~text
I   29   00010110000110000101101101010    λm.m (λx.x (λy.y x y)) m
S   30   000101100000010110011101101010   λm.m (λa b.b (a a) b) m
P   30   010001100110100000010111010110   (λx.x (x x)) (λt a.t a t)
~~~

P here denotes **race row 62**, unrelated to programs locally called P in other notes. Let $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$, $A(x)=F_x(x)=F_\omega(x)$, and $h=n/2$ on even inputs.

| Source | Eventual lower bound | Eventual upper bound | Why |
|---|---:|---:|---|
| I | $A(2n+1)$ | $A(2n+2)$ | [Two ranks add](653-exchange.md) |
| S | $A(2n-1)$ | $A(2n)$ | [The last copy](663-seed.md) |
| P, odd | | $A(n+c)$ | [The base stays fixed](664-knots.md) |
| P, even | $A^{[h-1]}(n)$ | $A^{[h+2]}(n)$ | [A new base every two calls](664-knots.md) |
| Every other eligible source | | $A(n+c)$ | Census below |

Inequalities are strict, and c is an absolute constant for this finite census. Thus the first three places on even inputs are **P, I, S**, and the first two on odd inputs are **I, S**. We do not know P's precise odd place. Among sources of **exactly** 30 bits the maximal pair is P and S.

The result changes when we carry previous peaks forward, keeping the same eligible programs. **P is the unique eventual running-maximum winner through 30 bits.** Its last even answer alone beats the increasing upper bound $A(2n+2)$ for every other program at every sufficiently large input up to n. Finitely many earlier answers are eventually swallowed too. The same argument beats the running maximum of [J](655-witnesses.md), whose even iteration count is only $\lfloor n/3\rfloor$ and whose odd count is two. On the other hand J wins their odd pointwise comparison. J therefore cannot be the outright 32-bit pointwise champion either.

## What changes inside P?

The complete instruction that gets copied is $T t a=t\,a\,t$. Set $F=T T$. Then $F y=y\,T\,y$. If y is the numeral for u this creates a stack of u levels, each containing its entire predecessor. Now run F again.

* On an even u the stack **returns a numeral**. Call its index $g(u)$. It is still even, so the next call creates $g(u)$ levels. In particular $g(u)\ge A(\lfloor u/6\rfloor)$ eventually.
* On an odd u the stack returns a composition power of the level-u instruction. Subsequent calls can change the number of copies but cannot increase the level.

In both cases there are n calls, followed by $n-1$ more arguments from the original stack. The [transition proof](664-knots.md) checks those arguments too. On odd inputs they produce an actual Church numeral. On even inputs they leave a single binder with an enormous body. A weak-head stop or a numerical-only filter would miss the growth.

## Where all the candidates went

The [earlier census](652-size.md) and [full 30-bit replay](../race666.py) account for **293,840** exact 30-bit programs. The archive supplies 1,001 finite domains and 288,089 size laws with primitive recursive bounds. [Replaying the normalization proofs](654-positive.md) and [guarded words](652-size.md) bounds another 4,648 by primitive recursive functions. This leaves 102, in two queues.

| Previous result | Count | Ineligible | PR bound | Further bounds below I | Crossing |
|---|---:|---:|---:|---:|---:|
| Open against $F_{\omega^2}$ | 49 | 8 | 40 | 0 | 1 |
| Below $F_{\omega^2}$ only | 7 | 0 | 6 | 1 | 0 |
| Below $A(A(n))$ only | 40 | 0 | 11 | 29 | 0 |
| Earlier exclusions | 6 | 6 | 0 | 0 | 0 |
| **Total** | **102** | **14** | **57** | **30** | **1** |

The 62 **race** rows are numbered as in [657](657-readout.md), before removing its six exclusions. The 40 **words** rows have their own numbering. The [ledger](../results/size666/ledger.csv) includes both original and simplified syntax. Its results are sufficient conclusions, not disjoint growth classes.

* [661](661-first.md) solves rows 1–18 by tracking arguments that will be erased. One surviving template prints $\Theta(n^{n+1})$ bits.
* [662](662-second.md) solves 19–32 by inferring which arguments must be neutral and proving two failures beneath a lambda.
* [663](663-seed.md) settles the remaining seeded rows through 58. A single change in parentheses separates a diverger from S.
* [664](664-knots.md) proves two head loops and the crossing in 60–62.
* [665](665-words.md) charges a single extra fast-growing row for each new level of word storage. This sharpens the 40 old double-diagonal bounds to $A(n+c)$.

Every primitive recursive bound falls below A eventually. Through 29 bits [653](653-exchange.md) bounds all five other diagonal programs below $A(n+2)$, and [660](660-champions.md) covers the rest. Taking the maximum of finitely many constants proves the last row of the podium table. Overall **292,825** exact 30-bit programs qualify, giving **645,630** eligible programs among **647,463** through 30. This is a tail count. We need not locate every individual hole.

## What remains open?

P is the shortest eligible witness beating $A(A(n))$ infinitely often, even beating **every fixed number** of A calls on its even progression. No eligible source here beats $A(A(n))$ eventually. All are eventually below $F_{\omega+1}(n)$ and therefore below $F_{\omega^2}(n)$. With the [previous witnesses](655-witnesses.md) this moves the minimum for eventual dominance of $A(A(n))$ to **31–32 bits**, $F_{\omega\cdot2}$ to **31–34**, and $F_{\omega^2}$ to **31–41**. These bounds use [the project's hierarchy conventions](167-landmarks.md).

The new rules already [settle another 68 sources](../results/size666/transfer.csv) beyond the target budget, 63 primitive recursive bounds and five exclusions. The [remaining queue](../results/size666/remaining.csv) separates both questions.

| Exact bits | Previously open against $F_{\omega^2}$ | Settled | Still open against $F_{\omega^2}$ | Additional comparisons below that target |
|---:|---:|---:|---:|---:|
| 31 | 137 | 23 | **114** | 25 |
| 32 | 358 | 45 | **313** | 53 |

For the next championship the natural tests are **P on even inputs and I on odd inputs** at 31 bits. At 32 use at least J on odd inputs. A program can fail one test and still change the other half of the answer.

## Reproduce

~~~sh
python3 -B knots664.py
python3 -B race666.py
python3 -B -m unittest test_first661 test_second662 test_seed663 test_knots664 test_words665 test_race666
git diff --exit-code -- results/size666
~~~

The [replay](666-replay.txt) also exercises earlier checkers. This is a computer-assisted mathematical result using the archived law and domain proofs. The driver checks source coverage, replays proof choices and writes reproducible ledgers. The unbounded inductions are handwritten, without Lean verification.
