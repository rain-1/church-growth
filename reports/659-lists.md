# 659. Why the 25-bit list holds for three budgets

[All winners](660-champions.md) · [Checker and numbered terms](../lists659.py) · [Tests](../test_lists659.py) · [Comparison ledger](../results/size652/comparisons.csv)

Use the closed Church experiment of [652](652-size.md). Score the unshared BLC size of every full β-normal form, without η, on input $M=C_n=\lambda f z.f^{[n]}z$. Require normalization on every sufficiently large input. Compare strictly at the same n on a tail. Brackets mean iteration. Write $K a b=a$, $R a b=b a$, $I x=x$, $D(x)=x^x$, and $T(x,h)$ for a tower of h copies of x.

**Two winning sources.** With $L(x)=T(x,x^2+x-1)$ and $g(x)=D^{[x]}(x)$ the answers are

| Budget | BLC | Program | Size for $n\ge2$ |
|---|---|---|---|
| 25–27 | `0001011000011000011011010` | $\lambda m.m\,(\lambda a.a\,(\lambda b.b\,a))\,m$ | Put $x=L^{[\lfloor n/2\rfloor]}(n)$. Even $5x+6$, odd $4+x(5x+8)$ |
| 28 | `0001011000010110000110101010` | $\lambda m.m\,(\lambda a.a\,(\lambda b.b\,b)\,a)\,m$ | $5g^{[n]}(n)+6$ |

The first update maps $C_x$ to the list $\lambda z.z\,C_x\cdots C_x$ with x operands. The second takes the list to $C_{L(x)}$ by [the two-step calculation](06-families.md). For the second source, $C_x$ iterates self-application x times from itself, giving $C_{g(x)}$ in **one** update. Both programs normalize everywhere including at zero and one.

The [archived branch comparisons](26-ackermann.md) put these laws above all other assigned laws at the indicated budgets. [The earlier comparison](656-early.md) already handles every shorter unassigned source. Here is the rest of the proof. Counts are by **exact** length.

| Bits | Core proofs of [658](658-short.md) | Families | Orbits | Closure | Numbered words | Total outside the laws |
|---:|---:|---:|---:|---:|---:|---:|
| 25 | 116 | 4 | | | | 120 |
| 26 | 209 | | 5 | | | 214 |
| 27 | 531 | | | 35 | | 566 |
| 28 | 847 | | | 22 | 42 | 911 |

The core proofs give **1,703** bounds by fixed compositions of $H(x)=T(x,x)$. Call such a bound short. A short size bound loses to the list on **both** parities. It suffices to do an elementary number of elementary operations on data, with each operation bounded by a fixed-height exponential tower on the current size. Indeed, if the number of operations is e, the accumulated tower height is at most $c(e+1)$ for some fixed c. Two applications of H to an elementary majorant of the initial size and e more than suffice. A fixed number of such phases still gives a short bound. A loop whose next iteration count is repeatedly determined by an earlier *tower* needs separate treatment.

## Families and orbits

At 25 bits the [wrapped test](06-families.md) has step $a\mapsto R(a(K a))$ on a fresh variable. After one step the test $a(K a)$ returns a itself. Further steps add a reversal each. For the two tower rows $M\,K\,M\,M=K^{[n-1]}M$ is acted on by M or supplied one last M, fixing or peeling the constant. In the remaining row $M\,R\,M\,M$, the last application gives n appends of $R^{[n-2]}M$ to a fresh variable. All four bounds are elementary.

At 26 the stabilization, reset, neutral power and feed-K rows of [9](09-orbits.md) have a fixed reset, a count $n^n$ of explicit copies or an n-step binder counter. The fifth deserves a closer comparison.

~~~text
00010110000110000110111010
λm.m (λa.a (λb.b m)) m
~~~

One occurrence of a has become m. From $C_x$ the new update makes a list of x copies of **M**. Its second step supplies $R M$ as head of that list. The first operand yields $M M$, the remaining $x-1$ each exponentiate base n, giving $C_{T(n,x+1)}$. This is strictly behind $L(x)$ for $x\ge n\ge2$. Induct through pairs. On an odd leftover step the losing list has fewer entries, each no larger than the winner's. This establishes strict defeat even when neither output is numerical.

## The 57 closure proofs

Use exactly the rules checked by [closure.py](../closure.py) in [notes 12](12-closure.md) and [13](13-iterators.md).

* For affine unrolling, substitution repeats a fixed body n times, hence at most exponentially many nodes. All subsequent β contractions decrease size.
* The neutral-power maps have a previous map allowed only as an operator on a data expression. Unroll the map definitions **before** evaluating them, starting with application of a fresh rigid. An old unary expression of length s substituted at each old call in a fixed body gives length at most $(s+2)^c$ for a fixed c, including nested calls and duplicated arguments. After n updates the expanded expression therefore has at most double exponential length over a polynomial. Evaluate bottom up by the algebra of [12](12-closure.md). Exponentiation, repetition of neutral syntax, appending, wrapping and peeling are elementary on explicit data. The elementary operation count proves shortness.
* For the constant algebra the clocks are fixed input trees, so their counts are elementary. Each update uses elementary arithmetic and wrapper counts. Append-power concatenates a list of n operands at each of n stages and folds it by the same neutral algebra. Append-thread, peel-pair, the two reversal rules and feed-K-final need only n stages with appends, reversals or counters.
* For constant-tower the first payload acts as $z\mapsto M(q z)$ with q fresh. Further levels multiply its composition count by n. The count through n stages is at most $n^n$. Each action repeats a neutral on an explicit normal argument. The two substitution programs just replace a parameter n times by a numeral or its own wrapping.

These estimates give short bounds even when unshared copies under new binders are charged. Charging the variable indices in a closed tree adds at most a quadratic overhead in node count.

## Pricing the 42 words at 28 bits

Numbers in this section refer to the complete reducts in `WORDS` in [the checker](../lists659.py).

**An elementary application lemma.** The [guarded words of 652](652-size.md) at level $W_0$ have an elementary cost per application. Measure the input words by combined tree size s, with all indices and multiplicities in unary. For this estimate keep the composition lists expanded and store a bare neutral separately from its expansion.

1. Reading out a word on a fresh variable uses only inert compositions. A numeral repeats the current representation by its stored factor, a neutral appends the current normal result once and an R letter plugs its normalized payload once. An inert composition is a linear context. Compute the normal forms of the stored payloads bottom up. There are at most s original letters and each increases the accumulated readout bound by at most a factor polynomial in $s+2$, including addition of previous results. This gives an elementary bound.
2. In a guarded-on-guarded call, the active descent follows a single chain. Each frame scans the leading numerals and descends at most once on an R letter. The crucial point for the cost estimate is that **repetition cannot lengthen a leading run of numerals in a guarded word**. Its first guard occurs inside the first copy. The two next words are consequently a repetition of an original subword and an original payload. A frame multiplies lengths by at most $(s+2)^s$. At most s descents give a stack of elementary total length. When the result first becomes inert, unwind by the linear operations of step 1 on that expanded stack, still within an elementary bound.
3. For an identity or numerical input the first guard can instead return a guarded word, possibly repeated. The leading numerical action has elementary size by multiplying the indices of the composed letters. After the first guard the next guard either produces an inert value directly or invokes step 2. A numerical operator merely repeats. This finishes the lemma.

Rows **3–23** start the outer map at a fresh variable. For 3, 4, 18 and 19 the previous map acts on a guarded y or its reversal $R y$ or its one-argument expansion $\lambda c.y c$. Applying the resulting word and y in either order stays guarded. Expand the n definitions as for neutral powers. For the other rows in this interval, follow the path to the single parameter b of the new word. The old a is guarded. Every right-application payload is guarded, being a, $a M$, $a a$ or a word made from them. Composition with M and repetition by M are allowed. For example $M(b a)$ denotes the reversal followed by M. Outer actions $M(\lambda b.\ldots)$ simply repeat the constructed word. Each update uses a fixed number of elementary operations, so all these answers are short.

**Other short rows.** Row 1 is the wrapped test with an extra binder. In 2 an outer variable y is supplied n times to M. The second application exposes a neutral head y, after which all remaining operands append. The projection algebra in 25, 28, 35–37 and 39 uses one elementary update per step on numeral indices and binder counters by [15](15-words.md). Rows 26 and 42 use the layer counter of [652](652-size.md), and 31, 33, 34, 40, 41 use its append and reversal calculations. In 24 and 38 self-application peels two constant layers to M then iterates D at most n times. A final numerical application is elementary on that result. In 27 the first step yields a list of n copies of M, the second makes its head M, and all later operands are M. In 30 the first step drops the wrapper on $K M$, then $a(\lambda b.a b)$ gives self-application on numerals by β.

**Two list rows.** In 29 the winning list update starts from $K M$, spending one step getting to M. Its score is at most the ordinary list score at the same input. On odd n the delayed answer is the numeral contained in the undelayed list. On even n the delayed list has quadratic size in the preceding index x and loses to the numeral for $L(x)$. In 32 the fixed-payload update of the 26-bit challenger starts at I. Its first two steps give $R M$ and $M M$. The latter index $n^n$ is smaller than the first paired index $T(n,n+1)$ from M. The remaining paired and unpaired steps preserve that disadvantage. Thus both programs lose to the 28-bit winner.

## Replay

Run `python3 -B lists659.py` and `python3 -B -m unittest test_lists659`. The audit checks the [integrated archive](34-order.md) by budget, counts every spelling of the leading law, and dispatches the remaining programs to individual proofs. The new comparisons are mathematical arguments with executable coverage checks, relative to the archived laws and domain decisions. They decide the winner at each of these budgets without sorting all lower scores.
