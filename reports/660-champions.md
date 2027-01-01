# 660. What wins when every normal form counts?

**Update.** [The completed 30-bit comparison](666-champions.md) finds a different winner on each parity and raises the lower endpoints in the higher growth table by one bit. This report preserves the original 29-bit census.

[Every budget and BLC source](../results/size652/champions.csv) · [Proof ledger](../results/size652/comparisons.csv) · [Full census](652-size.md) · [Next comparisons](657-readout.md) · [Replay](660-replay.txt)

**There is a unique eventual winner at every budget from 4 through 29 bits. The first six programs to beat the Ackermann diagonal all cost 29 bits. The winner never returns a Church numeral on a positive input.**

## The question

Pay only for a closed binary lambda calculus program P of at most b bits. Give it $C_n=\lambda f x.f^{[n]}x$ for free. Use full normal-order β reduction under binders without η. Allow finitely many inputs with no normal form. Every answer earns its **unshared BLC bit length**

$$
s_P(n)=\operatorname{bits}_{\rm BLC}(\operatorname{NF}_\beta(P\,C_n)).
$$

A champion beats each other eligible source at every sufficiently large n, at the **same input**. We allow its threshold to depend on the competitor. Since there are finitely many competitors, a common threshold then exists. No value at a smaller input is carried forward.

Two distinctions matter. A term with a weak head lambda and a divergent body has no score. A huge argument list waiting underneath a lambda has a perfectly good score. The latter is what changes the top of the table.

## The ten winners

Write $c(x)=5x+6$ for the bit length of $C_x$. Let $D(x)=x^x$, $g(x)=D^{[x]}(x)$, and $T(x,h)$ be a right-associated tower of h copies of x. Brackets mean iteration. Set $\delta=\lambda a.a\,a$. Each range gives **budgets**, including shorter competitors. All displayed formulas are on a tail.

| Bits | Winning source | Size or location | Proof |
|---|---|---|---|
| 4–6 | $\lambda m.m$ | $c(n)$ | [Size atlas](24-strata.md) |
| 7 | $\lambda m a.m$ | $c(n)+2$ | [Size atlas](24-strata.md) |
| 8–11 | $\lambda m.m\,m$ | $c(T(n,2))$ | [Numeral arithmetic](25-size-algebra.md) |
| 12–15 | $\lambda m.m\,m\,m$ | $c(T(n,3))$ | [Numeral arithmetic](25-size-algebra.md) |
| 16–17 | $\lambda m.m\,m\,m\,m$ | $c(T(n,4))$ | [Numeral arithmetic](25-size-algebra.md) |
| 18–21 | $\lambda m.m\,\delta\,m$ | $c(g(n))$ | [Iterators](26-ackermann.md) |
| 22–24 | $\lambda m.m\,m\,\delta\,m$ | $c(D^{[n^n]}(n))$ | [Equal clocks](656-early.md) |
| 25–27 | $\lambda m.m\,(\lambda a.a\,(\lambda b.b\,a))\,m$ | Alternating numeral and list, below | [The list](659-lists.md) |
| 28 | $\lambda m.m\,(\lambda a.a\,\delta\,a)\,m$ | $c(g^{[n]}(n))$ | [A moving clock](659-lists.md) |
| 29 | $\lambda m.m\,(\lambda x.x\,(\lambda y.y\,x\,y))\,m$ | $A(2n+1)<s(n)<A(2n+2)$ | [Adding ranks](653-exchange.md) |

Here $A(n)=F_\omega(n)=F_n(n)$, $F_0(x)=x+1$ and $F_{k+1}(x)=F_k^{[x]}(x)$, as in [167](167-landmarks.md). The input shift in the last row is specific to this convention.

The 25-bit program turns $C_x$ into a list of x copies of itself. On the next update those copies act as instructions and yield a numeral with index $L(x)=T(x,x^2+x-1)$. Put $u=L^{[\lfloor n/2\rfloor]}(n)$. The even score is $c(u)$, the odd score is $4+u(5u+8)$. Already at two the answer has $5\cdot 2^{65536}+6$ bits.

## What one bit buys at 29

~~~text
28    0001011000010110000110101010     λm.m (λa.a (λb.b b) a) m
29    00010110000110000101101101010    λm.m (λx.x (λy.y x y)) m
~~~

The 28-bit program uses the previous answer to set the number of calls to the **same** self-application operation. The 29-bit program uses the previous answer twice in different roles. It builds a new instruction $B_x(y)=y\,x\,y$ with x stored inside, and runs x on that instruction. After i updates the result is a composition power of an instruction containing the previous level. At each application the two rank coordinates add in the growth estimate. The last update combines ranks $n-1$ and n.

This produces a useful calibration without naming ordinals. Take the old [numerical leader H](277-feedback.md). The new winner at n prints more bits than H at $2n$ and fewer than H at $2n+1$, for $n\ge25$. It has just one leading binder at every positive n. Counting only numeral outputs removes it from contention entirely. The [same comparison method](653-exchange.md#a-comparison-algorithm-for-arbitrarily-large-clocks) works when any application tree of copies of the input sets the number of updates.

## How we know we did not skip a faster program

The [census replay](../size652.py) verifies the per-length source counts, closed encodings, distinctness and membership counts of the [archived laws](34-order.md). The [championship replay](../lists659.py) restricts that archive to each budget. For periodic laws it compares ranks in every simultaneous phase over the least common multiple of the periods. It requires a strict winner against every other law, then checks **all spellings** of the winning law in budget. This is stronger than choosing the highest layer in a partial order.

Through 29 there are 353,623 programs. Of these, 818 have finite domain and 348,411 have applicable size laws. The [4,394 others](../results/size652/exceptions.csv) require additional reasoning.

* Through 24, [656](656-early.md) resolves the 122 missing comparisons. One contender has exactly as many exponentiations as the champion, but its base stays fixed.
* At 25–28, [658](658-short.md) reads 1,703 size bounds directly from proof dependencies. [659](659-lists.md) covers the other 108 by list, closure and word calculations.
* At 29, [652](652-size.md) and [654](654-positive.md) bound 2,455 more by primitive recursive functions. Every law in the archive and every other eligible shorter program also has a primitive recursive bound. [653](653-exchange.md) proves the strict ordering of the six remaining sources. Its explicit threshold 24 applies to those six. The global championship is eventual.

This identifies the maximum at each budget. Many comparisons far below the top are still open. In particular these results do not sort every pair into a linear order.

## How far does the growth go?

For each target ask for the minimum bits to exceed it at every sufficiently large input. The table works for the displayed targets and also if we charge their numeral lengths $c(\cdot)$. An interval is a lower and upper bound on the minimum. The named witness supplies the upper end. We have no exclusion of intermediate lengths in those intervals.

| Target | Bits | Witness |
|---|---:|---|
| $F_\omega(n)$ | **29 exactly** | [Six programs](652-size.md) |
| $A(A(n))$ | 30–32 | [J](655-witnesses.md) |
| $F_{\omega\cdot2}(n)$ | 30–34 | [B](655-witnesses.md) |
| $F_{\omega^2}(n)$ | 30–41 | [R](167-landmarks.md) |
| $F_{\omega^\omega}(n)$ | 30–45 | [Quadratic](173-quadratic.md) |
| $F_{\varepsilon_0}(n)$ | 30–61 | [Hydra](655-witnesses.md#landmarks-beyond-these-three-programs) |

For the common lower bound, even the 29-bit winner is below $A(A(n))$ eventually. The [higher comparisons](655-witnesses.md) specify fundamental sequences and explain the hydra convention. Two surprises stand out.

* **J, 32 bits.** At odd inputs its nonnumerical answer lies between $c(A^{[2]}(n))$ and $c(A^{[2]}(n+1))$. At even inputs replace 2 with $\lfloor n/3\rfloor$. Both bounds hold from 17. The computation can spend most of its time away from a numeral without losing its growth.
* **B, 34 bits, and P, 37 bits.** P wins every sufficiently large even input. B wins every sufficiently large odd input. Both normalize everywhere. Neither eventually dominates the other. The [odd upper bound](655-witnesses.md#why-the-later-powers-cannot-buy-another-full-l) comes from separating the huge starting value from the subsequent iteration.

The 32-bit audit checked **2,148,823** programs. [657](657-readout.md) leaves 629 other possible rivals to J, including 85 already below the quadratic ordinal target. The **544** still in the latter search split into 49 at 30 bits, 137 at 31 and 358 at 32. The [queue](../results/size652/race32.csv) keeps old domain status and new evidence separate. Most still need a decision about eligibility or a bound conditional on it. Start with the 49.

## Reproduction and scope

The results combine mathematical proofs and finite executable checks. They assume the archived domain and size-law derivations. There is no Lean verification of the new championships. The [replay log](660-replay.txt) records the rerun and byte comparison of the eight CSV files.

~~~sh
python3 -B size652.py
python3 -B exchange653.py
python3 -B positive654.py --atlas
python3 -B witnesses655.py
python3 -B early656.py
python3 -B race657.py
python3 -B short658.py
python3 -B lists659.py
python3 -B -m unittest test_size652 test_exchange653 test_positive654 test_witnesses655 test_early656 test_race657 test_short658 test_lists659 test_partial33.Partial33.test_budget test_polynomial_round.Invariants.test_packed
git diff --exit-code -- results/size652
~~~
