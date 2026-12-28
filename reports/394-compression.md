# 394. Hiding the kernel behind closed redexes cannot save the two bits

**Computer-assisted theorem.** A closed BLC term of at most 50 bits cannot beat [Melo's 49-bit program](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) if **any sequence of closed β-contractions** exposes one of the following subterms, anywhere in the resulting tree.

~~~text
M   = λf x.f (f x)
Rᵣ  = λg y.(y^[r] g) M        r ≥ 1
S   = λg f y.y g f M
~~~

Here $y^{[r]}g$ means r nested applications. A closed contraction means that the entire redex $(\lambda x.b)a$ is closed as a standalone term. We allow any number of such contractions, even inside abstractions, and place **no bound** on the intermediate lengths. In particular every weak-head step on a closed program is allowed. The empty sequence recovers the literal case.

Melo's term is $(\lambda u.u\,u)(\lambda x.x(x R_1))$. It is the unique maximizer under the condition above. The comparison uses full β-normalization without η and counts unshared normal-form bits. This extends [389](389-census.md) and rules out a way of compressing the [51-bit](385-melo.md), [53- and 57-bit](386-melo.md) and [61-bit](383-triple.md) designs. It covers reconstructions of the actual operators. Other implementations of the same numerical functions remain possible.

A sharper necessary condition follows. Consider **any** sequence of β-contractions from a hypothetical winning program of at most 50 bits to a tree containing one of these kernels. There must be a last contraction of an open redex on this path. Its **result must be at least 51 bits**. Otherwise the remaining closed contractions would start at a closed program of at most 50 bits with the same full normal form, contradicting the theorem.

## How to reverse an unbounded computation

Look for two features in the input.

1. A literal occurrence of M.
2. An expression shaped like $R_r$ or S with M replaced by an arbitrary expression B, provided B makes no free reference to the variables bound by this particular kernel.

Call the second feature a shell. The filler B may refer to enclosing binders. It may contain M, or M may occur elsewhere. For example $\lambda m.m(\lambda g y.y\,g\,m)m\,m$ contains a shell whose filler is a free variable relative to the shell.

**Each feature separately persists backwards across a closed contraction.** Write the redex as $(\lambda x.b)a$, the contractum as $b[x:=a]$ and take bound names fresh. The argument a and the contractum are closed.

* M has no proper closed subterm. An occurrence in the result cannot straddle the boundary of the contractum, since the overlapping proper part would be closed. Inside the contractum it may lie in a substituted copy of a, or come from b. In the latter case no proper piece of it could have been supplied by a. So M was present already.
* For a shell every proper subexpression outside the filler B contains a free occurrence of a variable bound by the shell. This includes the partially stripped abstractions. Thus a closed contractum strictly inside a shell must lie inside B. Restoring the closed redex there preserves the independence condition. For a shell inside the contractum, it may lie inside a copy of a. Otherwise any substituted copies used in assembling it must be wholly inside B, by the same free-variable test. Undoing the substitution restores references to x in B and preserves independence from the shell's own binders.
* Occurrences disjoint from the contracted redex need no change.

An exposed literal kernel has both features. By induction the source must have had both. This replaces a search through arbitrary reduction histories by a finite test on the source. We count a **superset** of the sources that can actually expose the kernels.

## Exhausting the superset

[The checker](../compress49.py) reserves two marks, one for M and one for the shell. Positive de Bruijn index i costs $i+1$ bits. An application spends two bits and partitions the outstanding marks and remaining budget between its children. A binder spends two bits, shifts the allowed indices by one and permits the new index 1. The M mark costs 16 bits. A shell spends $9+4r$ bits for $R_r$ or 21 for S, then generates B from the balance. The shell's own binders shift the allowed indices **without permitting their new indices**. B can still introduce any binders of its own.

These cases exhaust the possibilities by structural induction. A marked M cannot surround a shell or cross its fixed spine. If it lies inside the same shell it must be generated inside B. The minimum filler costs four bits, either an identity or an outer reference past two binders. With both marks present, $25+4r\le50$, hence $r\le6$. The checker deduplicates by complete BLC string and checks closed parsing and length. It also checks containment of the entire literal census of 389 restricted to this budget.

| Source bits | Already in 389 | New direct answers | New symbolic answers | New failures of full normalization |
|---:|---:|---:|---:|---:|
| through 46 | 2,495 | 10,177 | 0 | 0 |
| 47 | 2,543 | 12,916 | 2 | 0 |
| 48 | 3,178 | 13,828 | 0 | 0 |
| 49 | 8,176 | 43,400 | 12 | 17 |
| 50 | 11,384 | 53,752 | 0 | 0 |
| **Total** | **27,776** | **134,073** | **14** | **17** |

Among 161,880 distinct sources, **the largest of the 134,104 additions** returns $C_{2^{65536}}$, where $C_k=\lambda f x.f^{[k]}x$ costs $5k+6$ bits. Exactly two new sources attain it. Both hide $R_1$ by sharing M.

~~~text
(λm.m ((λg y.y g m) m) m) M       0100010110010000010110110111010100000011100111010
(λm.m (λg y.y g m) m m) M         0100010101100000010110110111010100000011100111010
~~~

Both reduce to the left spine of five copies of M. Even the intermediate tower of six twos in [Melo's calculation](387-ticks.md) exceeds their numeral index.

## Checking all 31 exceptions

The ordinary evaluator is the [closure machine](../tick_census.py) from 389. The largest new direct answer costs 1,301 bits. We compared **every** new direct normal form, as an entire tree, with the independent [Lambweh substitution evaluator](https://github.com/rain-1/lambweh/blob/master/normal_size.py). They agreed.

For each of the remaining programs the checker prints a target label, the number of forced head β-steps and the literal. It first removes either of two harmless contexts when present. A prefix `pad` denotes a binder with a closed body, adding two bits. A prefix `shell` denotes $\lambda g y.y\,g\,B$ with B closed, adding 13 bits. Both contexts require the body B to have a full normal form.

* **Ten A4 and two A5.** The A4 targets are $M M M M$ or $M(M M)M$, both giving $C_{65536}$. A5 adds one M to the former. Use $C_a C_b\to^* C_{b^a}$ for positive indices. Neither A5 case has a wrapper.
* **One H and one J.** With $H=\lambda x.x M x$ and $J=\lambda x.x(x M)$ these are $H H$ and $J J$. Inside the shell the first has length $22\cdot2^{16}-18$, the second gives $C_{2^{256}}$, by [388](388-spines.md).
* **Four builder cases.** These are self-applications of the other four permutations and bracketings of $x,x,M$ analyzed in 388. Each lacks a full normal form.
* **Six omega and four rigid cases.** Write $D=\lambda x.x x$, $\Omega=D D$, $Q=\lambda g y.y g\,\Omega$. An omega case has $\Omega$ at the head with any remaining arguments. The rigid cases reach $M\,\Omega$, $Q M$ or $M Q$. Under binders the first exposes $\Omega$ at the head. The other two give $\lambda y.y M\,\Omega$ and $\lambda x y.y(Q x)\,\Omega$ respectively. Each requires normalizing $\Omega$.
* **Two dup and one loop.** Put $N=M D$ and $K=\lambda g y.y g D$. Four head β-contractions take $N N$ to $N N(D N)$, retaining the prefix. Three take $K K D D$ back to itself. These reductions repeat indefinitely.

This accounts for every cutoff. The symbolic results and the backward argument are handwritten. The sizes, syntax, ordinary results and exceptional launches are computational checks. No global maximum follows for programs using other mechanisms.

## Replay

From the repository root run

~~~sh
python3 -BO compress49.py
~~~

With a sibling Lambweh checkout the second evaluator can also be replayed.

~~~sh
PYTHONPATH=../lambweh python3 -BO compress49.py --lambweh
~~~
