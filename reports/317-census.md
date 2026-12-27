# 317. A census of one copying operator through 100 bits

> **Later result.** [Note 341](341-nine.md) settles the cases with one fewer copy than arguments. The ledger linked below preserves the original classification. Running the current classifier produces the [updated ledger](../results/hydra-programs.csv).

> **Update.** [Note 321](321-domains.md) corrects the fourth 65-bit body below from the original transcription, proves the first four positive inputs for all six examples and connects their positive domains. The census counts are unchanged.

Fix $d\ge3$ and $c\ge1$. Write

$$
H_{d,c}\ g\ a_{d-1}\cdots a_1\,y
=y\,\underbrace{g\,\ldots\,g}_{c}\,a_{d-1}\cdots a_1\,y.
$$

Consider **all binary application trees under one outer binder** $\lambda m$, with exactly one leaf the displayed closed operator and all other leaves m. Charge actual expanded BLC bits. Evaluate on every $C_n=\lambda f x.f^{[n]}x$, $n\ge0$, by full β-normalization without η. A strict program always returns a literal numeral. For comparisons allowing gaps, take the largest literal index through each cutoff. The size of an unshared numerical answer is five times its index plus six.

This is a census within a grammar. It includes the 54-bit one-copy program, the 61-bit two-copy program, and the 68-bit [BO operator applied to a Church input](315-hydras.md). It does not enumerate all BLC programs through 100 bits.

## Results

| Class | Number of sources |
|---|---:|
| Wrong shape on every positive input | 610,253,317 |
| Strict numerals | 108,271,803 |
| Numerals on every positive input, I at zero | 214,055,397 |
| Positive tail open, already I at zero | 4,059,936 |
| Positive tail open, passes zero | 2,153,236 |
| **Total** | **938,793,689** |

The [hydra rule](315-hydras.md) applies when $c\ge d$ and the path supplies enough arguments. In the $c\ge d$ part of the census there are 15,108,785 sources. The rule proves positive numericality for 4,312,312 of them, including 1,508,298 strict programs. The other 10,796,473 have too few arguments. There are no unknowns in this part.

The first open positive tail occurs at 61 bits. Its zero output is I. The first open strict questions occur at 65 bits, **all five with two copies and three arguments**. Put $H=H_{3,2}$ and abstract m in the following bodies.

~~~text
m (m H m m m) m
m H m m (m m) m
m (m H m) m m m
m H (m m) m m m
m H m m m m m
~~~

For the 61-bit body $m H m m m m$ the proof in note 315 cannot hide the old operand behind two new nodes in a three-layer window. In particular it would be unsafe to infer termination by just deleting a copy from the 68-bit term. A failed proof is also insufficient evidence of divergence.

## Read the path starting at H

Write L for a step applying a pure m tree on the left of the current expression, R for supplying a pure m tree as argument. Every positive input gives a literal positive numeral at each pure tree, by $C_p C_q=C_{q^p}$. Thus L takes a positive composition power.

**Fewer than $d+1$ R steps.** The current expression still has at least one initial binder, with the last such variable heading a nonempty application spine. This holds initially for H. Giving one argument to an expression with at least two such binders removes the first one, preserving the last variable as head. A positive composition power preserves this form too. With at least two binders the outer application consumes the first and the power supplies a fresh first binder. With one binder, iterating the operation on a fresh variable keeps that variable at the head with arguments. These statements require only head contractions. One remaining binder cannot turn into two, two have the wrong head or arguments, and three or more give excess binders. This excludes every positive input even if a hidden argument diverges.

**At least $d+1$ R steps.** The initial L run gives a product t of positive tree indices, with empty product one. The first R step supplies a starting numeral B. The current expression is $X_t=H^{[t]}B$.

* For $c\ge d$, represent each later L step as appending a numeral child to the current root and each R as giving the tree a new numeral root. After d more R steps the only possible positive label is at depth at least d. Hence the hydra theorem applies. Later steps combine ordinary numerals.
* For $c=1$ the [finite tower interpretation](175-towers.md) applies. $X_t$ acts at sort $d-1$. Until the numerical answer, each R step supplies a numeral of the appropriate lower sort and each L step composes an endomorphism with itself. Equivalently use the full function types over positive indices, with a numeral denoting a power map at the bottom and composition powers above it. This argument needs only totality at each type.
* For an empty initial run and arbitrary c, $X_1$ has that same sort. Its iteration count is computed by applying the final numeral to c copies of B, still a positive numeral. The same typed argument proves totality.
* The remaining mixed cases are left open on positive inputs. At one the substitution always gives $C_1$ after enough R steps since $C_1$ applied to an abstraction reduces to it by β and all copies of the fully supplied body become $C_1$.

## The zero calculation

The two possible pure values are Z and I for false and true, and application is Boolean implication. An L step by Z replaces any current value with I. One by I has no effect. If H survives, track the Boolean it would have produced **just before the final application** for a hypothetical last argument Z. Start this bit at false, apply the first R argument c times, and then each intervening R argument once. If the last argument is Z, negate the stored bit. If it is I, the result is I. Continue with Boolean implication. Thus every fully supplied expression has an exact zero verdict, even when the tail remains open.

## A lower bound for all placements

For $d=3,c\ge3$ the first R argument has index at least n on $n\ge2$. After the next three R steps the tree embeds the uniform tree for $X_t C_n C_n C_n$ in [note 316](316-projection.md). Delete the extra subtrees arising from L applications, and use the larger-index clause for the numerals and the seed B. A copied positive label always retains its seed, so corresponding label-one expansions insert ordered zero indices. Any further R or L raises a positive index by an ordinary power, preserving the lower bound on this tail.

The last four columns in the [ledger](../results/hydra-programs-317.csv) count sufficient comparisons. They overlap the verdict columns. One m leaf among the initial L steps gives $t=n$ and the win over the lower 58-bit benchmark. Two or more give $t\ge n^2$ and the win over the matching third diagonal, which itself exceeds the lower 58-bit benchmark. The columns count these cases **separately**. In the second group 289,794 programs are strict. No optimality claim follows from a zero in a sufficient comparison column.

## Counting and replay

For m ordinary leaves, each containing the index zero, the bit length is $2+|H|+4m$. In this count m is a number of leaves. There are $(m+1)\mathrm{Cat}_m=\binom{2m}{m}$ ways to select the binary tree and distinguished leaf.

[The program](../hydra_programs.py) tabulates pure trees by leaf count and implication bit, combining every split of the leaves at an application. It then builds the marked path from H by appending an L or R with a pure sibling of every possible positive size. Multiply by the sibling multiplicity and add equal states. The state stores the R count capped at $d+1$, the zero calculation and the initial L leaf count capped at two. Each tree has just one decomposition at its root. The binomial sum checks the recurrence at every size.

~~~sh
python3 hydra_programs.py --census 100 --audit 84
python3 hydra_stack.py
python3 -m unittest test_hydra_programs
~~~

The separate audit enumerates all **71,403** marked trees with $d\ge3,c\ge d$ through 84 bits. It round-trips the BLC, compares with the symbolic counts, checks input one by ordinary β reduction, and checks zero for fully supplied programs. It finds 60,122 shape exclusions, 4,331 strict programs and 6,950 returning I only at zero. This finite replay tests the implementation. The positive-input and growth theorems use handwritten proofs.
