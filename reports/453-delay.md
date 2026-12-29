# 453. Two iterators that first fail at three

[452](452-iteration.md) classified all $f_d=\lambda n.n\,d$ for closed d through 23 bits. Every failure there happened at one or two. Here are two 28-bit d for which **zero, one and two succeed, then three fails**. We also give a uniform construction that delays first failure by one at a cost of 13 bits.

~~~text
0000010101101011001110001110   λa b. b b a (a (κ a))
0000010101100011101001110110   λa b. b (κ a) b (a a)
κ a = λz.a                     z fresh
~~~

Count d alone. The closed Church-input wrappers are 34 bits each. Use full β-normalization without η. On input j it suffices to normalize $d^{[j]}r$ for a fresh r, since the output reduces to $\lambda r.d^{[j]}r$. This is a question about full readback. The leading lambda is present even in the failing case.

## The loops

Write $x=d r$ and $y=d x$. Rigids have variable head and normalizing operands. Application associates to the left.

For the first term let $u=r(\kappa r)$ and $v=x(\kappa x)$. Then

$$
 x=\lambda b.b b r u,\qquad v\to^* x r u,\qquad y=\lambda b.b b x v .
$$

Since $x r=r r r u$ is rigid, v normalizes. Both x and y normalize. At the third step the body demands $y(\kappa y)$. This reduces to $y x v$, then $x x x v v$. The leading redex regenerates itself with two extra arguments,

$$
 x x\to x x r u .
$$

Head reduction continues forever. The term $d y$ uses this expression as an operand of the bound variable b, so full normalization must confront it.

For the second term write $u=r r$ and $v=x x$. Then

$$
 x=\lambda b.b(\kappa r)b\,u,\qquad
 v\to x(\kappa r)x\,u,\qquad y=\lambda b.b(\kappa x)b\,v .
$$

Here $x(\kappa r)$ reduces to the rigid $r(\kappa r)u$. Again x and y normalize. Now $d y$ demands $y y$, which reduces to $y(\kappa x)y\,v$ and then $x(\kappa x)v\,y\,v$. The leading redex regenerates in two steps with one extra argument,

$$
 x(\kappa x)\to(\kappa x)(\kappa r)(\kappa x)u\to x(\kappa x)u .
$$

In both cases normal order is forced into the infinite head computation. Normal-order completeness excludes a full normal form. No claim about later inputs is needed.

## A general delay law

For **any closed normalizable d** put $F(d)=\lambda a b.b(a\,d)$. The extra two binders, two applications and variable references cost $4+4+2+3=13$ bits. Then for every $j\ge0$,

$$
 F(d)^{[j+1]}r\to^*\lambda b.b\big(d^{[j]}(r d)\big).
$$

Open the outer copy of F and use $F(d)\,a\,d\to^*d(a\,d)$ exactly j times. The trailing argument $r d$ is a rigid. Replacing the seed r by $r d$ preserves **and reflects** normalization here. First reduce d in this decoration to its normal form e. Replacing each free r by $r e$ creates no redex at a variable head, and there are no redexes inside the replacement. Every β step therefore corresponds to a step before substitution and conversely, up to renaming binders. Confluence allows the initial reduction in the decoration. Finally b demands its sole operand.

Thus the entire domain shifts one place and gains a successful zero input. If the first failure of d is $j\ge2$, that of $F(d)$ is $j+1$. The hypothesis that d normalizes matters for the converse. Starting with either 28-bit witness gives an operator of size $28+13(j-3)$ with first failure j for every $j\ge3$. The construction makes no minimality claim.

## What was searched

The [search](../iteration_delay49.py) enumerates closed **β-normal** d and tries the one-arrow totality test of 452. Next it checks up to three successive applications by normal order with a fresh seed, reusing the normal form from the previous application. If that fails, it checks for a forced head loop at two and, when the first two succeeded, at three.

| Bits | Proved total | Directly through 3 | First failure 2 | First failure 3 | Unclassified |
|---:|---:|---:|---:|---:|---:|
| 24 | 1,907 | 68 | 7 | 0 | 10 |
| 25 | 2,929 | 163 | 6 | 0 | 14 |
| 26 | 5,227 | 298 | 6 | 0 | 4 |
| 27 | 8,549 | 526 | 14 | 0 | 16 |
| 28 | 14,892 | 890 | 51 | 2 | 81 |

The categories are disjoint by first success. A zero in the failure column counts detections only. [The remaining 125 terms](../results/iteration-open49.tsv) include 44 shorter than our witnesses. Non-normal source syntax at sizes 24–28 was outside this search. Combining these upper bounds with 452 puts the minimum cost of a first failure at three **between 24 and 28 bits inclusive**.

A repeated head redex alone is unsafe as a test. With $I=\lambda z.z$, the term $I I I$ encounters $I I$ twice while consuming an argument from its context. The checker discards the pending arguments and replays positive head steps from the **bare redex**, requiring it to return as a prefix. It only descends under a leading lambda or into operands of a variable head. The finite normalizer allows 100 contractions and 3,000 bits per iterate. The loop search allows 150 visits and 1,500 bits per visited term. Exhaustion stays unknown.

~~~sh
python3 -BO iteration_delay49.py
python3 -BO -m unittest test_delay49
python3 -BO -c 'from iteration_delay49 import sweep
with open("/tmp/iteration-open49.tsv", "w") as out:
    sweep(out)'
cmp /tmp/iteration-open49.tsv results/iteration-open49.tsv
~~~

These are handwritten proofs with executable reduction checks. The [tests](../test_delay49.py) include a spurious cycle, an erased loop, both positive-length returns and the delay equation. There is no Lean claim for the new syntax arguments.
