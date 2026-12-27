# 307. A numeral can safely square itself

Take $M=C_n=\lambda f x.f^{[n]}x$ and an arbitrary closed program P. Use full β-normalization without η. Only a literal $C_k$ scores k. We want an upper bound on successful indices, even if P fails on infinitely many inputs. Nothing below infers a missing answer from exhaustion.

The two new tests have only **four** successes in common among 1,554 late survivors of the [35–37 bit search](302-census.md). Together they put 149 more records below $F_{\omega\cdot2}$. The first synthesizes finite tables for whole input tails. The second runs existing provers in contexts where a literal numeral has a known obligation. Both tests were run on the same incoming rows.

## A distinguishing experiment

Let $\Delta x=x\,x$. In general $\Delta$ is dangerous. But if $P M=C_k$, then
$$
P M\,\Delta\,M = \Delta^{[k]} M.
$$
For $n\ge2$ this **must** be numerical. Each step replaces a numeral index x by $x^x$. Its last index is at least k. Thus divergence or an impossible numerical shape in the experiment excludes a success. Even a mere upper bound on the experimental index transfers to k. The test says nothing about whether the original unprobed program has a normal form of some other shape.

Consider 35-bit rank 5033863,
$$P=\lambda m.m\,(\lambda a b.a\,a\,b\,(a\,b))\,m.$$
Write $S a b=a\,a\,b\,(a\,b)$. Use the [six classes](106-tables.md) B, L, N, A, Q, U where B means weak-head divergence, L means divergence after any operand, N admits numerals of index at least two, U is unconstrained, and A and Q are auxiliary function classes. Take the row A equal to $(B,B,N,B,B,U)$, with Q its square. Here the two rows agree.

* $\Delta$ admits A. In the N column self-application yields N. In the B, L, A and Q columns it yields B.
* $S M$ admits A. The body on b has the same guarantees as $(M b)(M b)$ since $M M$ admits N. On B or L both sides have L, giving B. On N both have N. On A or Q both have Q, giving B. U imposes no condition.
* If a admits A then $a\,a$ admits B, so $S a$ admits A. Thus $M S M$ admits A after any positive number of updates.

So $P M\,\Delta$ diverges at weak head uniformly for $n\ge2$. The U column of A alone could never have told us this. The **choice** of test operand is doing work.

## A small library of safe experiments

[probes37.py](../probes37.py) considers these contexts with $X=P M$, $I x=x$, $K x y=x$, $\Omega=\Delta\Delta$. Assume $n,k\ge2$ and X reduces to $C_k$. For this transfer an eventual bound on k only has to hold from two upward.

| Name | Context | Forced result |
|---|---|---|
| outer | $M X$ | $C_{k^n}$ |
| square | $X\,\Delta\,M$ | Iterate $x\mapsto x^x$ from n, k times |
| self | $X X$ | $C_{k^k}$ |
| two | $X C_2$ | $C_{2^k}$ |
| feedback | $X\,(\lambda a.a\,M)\,M$ | Iterate $x\mapsto n^x$ from n, k times |
| erase | $X\,(K M)\,\Omega$ | M |
| unit | $X\,\Delta\,I\,M$ | M |
| zero | $X\,C_0\,\Delta\,M$ | M |
| trap | $X\,(K I)\,\Omega\,M$ | M |
| pass | $X\,I\,I\,M$ | M |
| sandwich | $X\,\Delta\,I\,(M M)$ | $M M$ |

All follow by β reduction. In particular $C_0$ maps every argument to I, and $\Delta I=I$. Only the first five transfer a size bound. The last six require a proof of **impossibility**. In erase and trap the experiment deliberately contains a diverging subterm. It cannot count as a failure unless the chosen proof shows a forced problem.

First try the [ordinary growth screen](283-minimum.md) on the first group. Next try the [uniform table checker](292-rivals.md) and the [DAG abstraction](95-folding.md) at cap six and modulus two, requiring a negative result on **both** residue classes. Finally try [demand flow](286-reject.md) at minimum input three, with history and mode pairs $(0,0),(1,0),(2,1)$. The table may force divergence on an additional arbitrary argument or two. This too excludes a numeral, since one can choose I for both arguments. All runs use forward β simplification. Each test can decline.

## Keeping the action of an abstraction

[actions37.py](../actions37.py) uses a related five-column model. It retains **all** the proved guarantees of an abstraction, and records the action on each possible argument class even when no named class captures the whole action.

| Operator | B | L | N | A | U |
|---|---|---|---|---|---|
| B | B | B | B | B | B |
| L | B | B | B | B | B |
| N | L | L | N | U | U |
| A | p | p | q | r | U |
| U | U | U | U | U | U |

Try $p\in\{B,L,U\}$, any q and $r\in\{B,L,A,U\}$, giving 60 models. The N row is weaker than in the preceding six-class example. A may refer to itself in either position. We do not require that its square stabilize. The five digits of a label give the A row in the displayed order, with B numbered zero and U four.

Here is the finite-observation semantics, following [note 106](106-tables.md). At budget zero every class holds. U always holds. B at budget k means no weak head is exposed in fewer than k head contractions. For another row at k, require the following for every $j<k$ and argument in column X at j. The application must take $1\le r\le j+1$ head steps to a member of the indicated result class at $j+1-r$. These assertions are well founded because the argument and conclusion budgets are smaller than k. Membership weakens at smaller budgets. Prepending one forced head step raises the available budget by one, by prepending the same step to the application obligation at the preceding budget. B implies every row, since its head can spend the entire budget. Thus at a common budget we may apply any proved row to any proved column and retain its conclusion. Literal numerals of index at least two satisfy N. Iterating B or L on any argument gives B and hence a function in L after partial application. The N row composed with itself gives N's row on the constrained columns.

Use a four-bit mask of simultaneous guarantees. U is implicit, and B implies all bits. Interpret each lambda body on each singleton column in the current environment. The five masks form an action vector. Each row whose required outputs are all contained in this vector is granted to the lambda. Its first head contraction pays for the smaller observation budget used in the body. Keep the vector as well. On an operand with several guarantees take the **union** of results from all its columns, including U. Retain the consequences of all the named rows of the operator too. An arbitrary application normally forgets any finer action of its result.

There is one special case. Mark the actual input M separately, including under further binders. Never infer that mark from N. If M acts on a value with vector v, then $M v$ reduces in one head step to an abstraction iterating v. For each starting column use its mask x and iterate
$$x\longmapsto\bigcup_{i\text{ justified by }x} v_i.$$
There are only 16 possible masks. Beyond step 16 a cycle has been reached. If it has length d and begins at step a, an input $n\equiv r\bmod m$ can only end at a cycle position $i\in[a,a+d)$ satisfying $i\equiv r\bmod\gcd(d,m)$. Take the **intersection** of guarantees from all those positions. This gives five output masks for the new abstraction. The same proof works inside another such calculation because it uses only the supplied uniform guarantees. Two literal input markers can directly yield N. The algorithm tries modulus one first, then accepts a separate successful certificate in each of the six residue classes if possible.

The vector argument is a simultaneous induction at every observation budget. For a lambda, check the body one budget lower as above. For an input power the iterated function is already justified at the current budget and hence at every smaller one. Each successive application preserves the common smaller budget, so there is no need to know a bound on the number of iterations. The initial head step of $M v$ can be prepended to the resulting lambda judgment. This is why a cycle of **guarantees** is sufficient even when no concrete state repeats.

For example, at 35-bit rank 3876185 the body is $\Delta T$ with $T a=a\,M\,(a\,a)\,I$. The inferred A row is `00204`. I admits N. On N the body has N. On A the first application gives N, the self-application gives B, the next application gives L, and supplying I gives B. On B and L the calculation is immediately forced. Hence T admits A and $T T$ has B. This argument needs no unrolling of the input.

Certificates are `row.variant.test`. Variants are the deduplicated simplified source, raw source, one β pass and the shrinking contractions of [note 302](302-census.md), omitting bodies over the search cost limit. A numeric test counts arbitrary probes before B, from zero to two. The square and erase tests use the contexts above and accept B or L on the result. In erase we may assign all guarantees to the actual $\Omega$. L suffices since a numeral applied to I normalizes. A six-part label would list results in input residue order. Every success in this census already worked with modulus one.

## What worked

| Size | Incoming | Vectors | Contexts | Both | Union |
|---|---:|---:|---:|---:|---:|
| 35 | 128 | 4 | 13 | 1 | 16 |
| 36 | 483 | 12 | 36 | 1 | 47 |
| 37 | 943 | 14 | 74 | 2 | 86 |
| All | 1,554 | 30 | 123 | 4 | **149** |

The first successful contexts were square 74, erase 29, trap 16, zero 2, outer 1 and self 1. By underlying rule there were 74 DAG, 28 flow, 20 uniform table and one first-screen proof. These are order-dependent contributions. The overlap column compares the **two entire procedures** independently. It gives no universal subsumption theorem.

Run `python3 -m unittest test_partial37` for concrete β checks of the contexts, comparison with direct iteration on small mask graphs, negative controls and replay of the successful [last-stage labels](../results/partial37/frontier.csv). To rerun both searches on the incoming rows use `python3 census37.py --jobs 5`. The algorithms are sufficient tests. Their failure gives no lower bound, no totality verdict and no evidence that the program grows quickly.
