# 670. No program through 32 bits reaches the quadratic ordinal diagonal

**Update.** [The completed comparison](677-podium.md) resolves all 79 rivals and sharpens the 342 earlier double-diagonal bounds.

[All 427 decisions](../results/size670/ledger.csv) · [79 possible rivals for the size championship](../results/size670/rivals.csv) · [Prover](../contracts667.py) · [Replay](670-replay.txt)

**Every eventually total program through 32 bits has output size strictly below $F_{\omega^2}(n)$ at every sufficiently large input n.** The shortest possible eventual winner against this target now lies between **33 and 41 bits**, inclusive. This is a computer-assisted result with handwritten mathematical proofs. The earlier censuses are inputs to this round.

Pay for a closed BLC program P. Supply $C_n=\lambda f z.f^{[n]}z$ for free. Measure the unshared BLC bit size of the full normal-order β-normal form of $P\,C_n$, reducing under binders without η. The answer can have any shape. Finitely many missing answers are allowed. We compare at the same n. Use [the project's hierarchy](167-landmarks.md), with $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $A(n)=F_\omega(n)=F_n(n)$ and $F_{\omega^2}(n)=F_{\omega\cdot n}(n)$.

## The last 427

The numbers in the proofs count the open rows of [666](../results/size666/remaining.csv) in file order from one, separately at each length. Thus 32.25 means row 25 among the 313 open 32-bit programs. Each [ledger entry](../results/size670/ledger.csv) includes original bits, original lambda term, β reduct, outcome, method and note.

| Exact bits | Entering | Primitive recursive ceiling | Other ceiling below target | Infinitely many failures | Open |
|---:|---:|---:|---:|---:|---:|
| 31 | 114 | 97 | 1 | 16 | **0** |
| 32 | 313 | 259 | 4 | 50 | **0** |
| Total | 427 | 356 | 5 | 66 | **0** |

| First successful method | 31 | 32 | Argument |
|---|---:|---:|---|
| Small arrow pool | 27 | 126 | [667](667-contracts.md) infers several contracts for one iterator |
| Larger arrow pool | 6 | 36 | Same theorem, more intermediate types |
| Descending pairs | 34 | 0 | A forbidden pair of leaves makes every recursive call smaller |
| Collision | 5 | 6 | Two self-pairs force an infinite nonerasing reduction |
| Stack reset | 1 | 1 | [669a](669a-stack.md) proves the second copy sorts an arbitrary stack |
| Handwritten cases | 41 | 144 | [668](668-thirty-one.md), [669](669-probes.md) and [669b](669b-seeds.md) |

The automatic rules decide **242** rows. The remaining **185** use source-specific arguments, often in groups or by reduction to earlier results. The driver checks their coverage and records the conclusion supplied for each. The method counts depend on order.

The surprise is how much information can be discarded. Take these two sources.

~~~text
31.27   λm.m (λa b.m (λc.a (c b)))
32.25   λm.m (λa b c.m (a (c b)))
~~~

Moving the iterator across a binder changes the printed result. In both programs, however, a stack beginning at level i returns the stack $i-1,\ldots,1$ after application, whatever the order of its old tail or its operand. A call may duplicate its tail, yet each subcall decreases a sum of powers of three. [The proof](669a-stack.md) yields a primitive recursive bound for infinitely many programs by allowing independent nested clocks.

For an opposite pair see [239 and 288](669b-seeds.md). With $V a b=a(b a)$, repeatedly supplying V advances one index at a time after the first two operands. Squaring V reaches a region of index pairs that calls itself forever. The latter fails even though the next index looks like the answer to an ordinary arithmetic recursion.

## How the census closes

[652](652-size.md) checked the enumeration against the closed-term counting recurrence. [666](666-champions.md) settled the comparison through 30. At the two new lengths the first pass includes exact eventual laws and primitive recursive ceilings, all eventually below A, and [double-diagonal ceilings](654-positive.md) below $A(A(n))$. Its other decisions exclude finite domains. Here is the rest of the accounting.

| Exact bits | First pass exclusions | First pass open | [657](657-readout.md) excluded / bounded | [666](666-champions.md) excluded / bounded | This round excluded / bounded |
|---:|---:|---:|---:|---:|---:|
| 31 | 1,451 | 168 | 6 / 25 | 1 / 22 | 16 / 98 |
| 32 | 3,588 | 443 | 30 / 55 | 4 / 41 | 50 / 263 |

The 55 include 53 word bounds, one primitive recursive ceiling and [J](655-witnesses.md). Each word bound uses some fixed $F_{\omega\cdot r}$, below the growing index of the target on a tail. J takes at most n Ackermann calls from $n+1$ plus printing overhead, eventually below $F_{\omega+2}(n)$. Of the five other ceilings here, 31.114 and 32.226, 253 and 260 use [one extra row per word level](665-words.md) and cost at most $A(n+c)$ on a tail. In 31.114 the final primitive recursive printing cost is absorbed by increasing c, since a fixed finite row pays for it. Row 32.297 uses a bounded number of A calls per update, below $F_{\omega+2}(n)$ eventually. These bounds suffice for the target. Each exclusion gives infinitely many failures of full normalization. Taking the maximum of finitely many thresholds gives a common tail.

| Length | All closed programs | Excluded | Eventually total |
|---|---:|---:|---:|
| Through 30 | 647,463 | 1,833 | 645,630 |
| Exactly 31 | 522,913 | 1,474 | 521,439 |
| Exactly 32 | 978,447 | 3,672 | 974,775 |
| **Through 32** | **2,148,823** | **6,979** | **2,141,844** |

This counts eligible sources. It neither finds the last hole of each domain nor identifies distinct functions extensionally. For the upper endpoint of the 33–41 interval use [the 41-bit witness R](655-witnesses.md). The familiar 33-bit moving reset cannot supply that endpoint because it misses infinitely many odd inputs.

## What still matters for the championship?

At a budget of 32 bits, [P](666-champions.md) wins the head-to-head comparison with [J](655-witnesses.md) on large even inputs, and J wins on large odd inputs. Both exceed $A(A(n))$ on their winning parity. The first-pass double-diagonal ceilings therefore suffice on both sides. The same holds for any $A(n+c)$ ceiling since $n+c<A(n)$ eventually. Every other source through 30 loses to their pointwise maximum by 666. This leaves [79 further possible rivals](../results/size670/rivals.csv), the 25 and 53 word bounds in 657 plus 32.297. This is an upper bound on the number of rivals. In a separate race capped at 31 bits J is unavailable, so the 132 double-diagonal ceilings at 31 also need scrutiny on odd inputs against I.

## Reproduce

From the repository root with the archived input tables present, run

~~~sh
python3 -B square670.py
python3 -B -m unittest test_square670 test_knots664 test_first661 test_second662 test_seed663 test_words665 test_race666 test_race657
git diff --exit-code -- results/size670
~~~

[The driver](../square670.py) pins the input digest, rechecks simplifications, rejects duplicate or unassigned claims and regenerates both tables. [The tests](../test_square670.py) also join the earlier queues by BLC, check finite reductions against several explicit formulas, expand the stack law without using the shortcut, and compare two independent normalizers on small inputs. Limits are inconclusive. The [run log](670-replay.txt) compares the ledger against a previous run. This replay checks the partition and finite examples. The inductions and asymptotic comparisons have not been verified in Lean.
