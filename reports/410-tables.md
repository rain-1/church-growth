# 410. Seventeen small application tables for full divergence

**Result.** A six-state table proves full divergence for all three difficult new linear cases of [411](411-wrapper.md). We kept that table and sixteen more found on the same family. On a separate screen, these tables prove full divergence for **1,467** of the public 49-bit holdouts outside that wrapper. This counts successful proofs on a historical snapshot. Some programs may already have other proofs.

Use full β-normalization without η. A closed term may reach weak head immediately and still fail this test for full normalization. The new ingredient is that an operand can have **several usable labels**, and the evaluator can choose among them separately at each application. The same small table can certify programs with very different lambda bodies.

## Why look at the argument too?

Suppose a program is made entirely of abstractions whose bound variable occurs in the body, the $\lambda I$ calculus. A divergent subterm is fatal anywhere in the program. Indeed the [relevance lemma](398-lower.md) says that existence of a full normal form implies strong normalization in this class. In particular no argument can be thrown away. We explicitly check the hypothesis on the term being tested.

[Lambweh's finite algebras](https://github.com/rain-1/lambweh/blob/02892ad/algebra.py) motivated our experiment. Here we can put a zero in **both** the row and the column for divergence. This strengthens the argument rule. It would be unsound on arbitrary lambda terms. For example $(\lambda x.I)\Omega$ normalizes to I.

## Rules

Take a square table A of n labels, with zero at the bottom, $n-1$ at the top and the intermediate labels pairwise incomparable. Check that zero absorbs either operand and that $A(f,a)$ is monotone in f for each fixed a. There is no monotonicity requirement in a.

An environment assigns one positive label to each variable in use. Judgments can have multiple derivations.

* A variable has the assigned label.
* Given labels f for u and a for v, the application $u\,v$ can have label $A(f,a)$. If **either** subterm has a proof of zero the application has a proof of zero even without a label for its other subterm.
* Give $\lambda x.u$ a positive label f when, **for every** positive a, there is some derivation of a label $b\le A(f,a)$ for u under $x:a$. The choice of derivation may depend on a. Even for a top entry we require a derivation.

A zero conclusion at the root of a closed relevant term is a certificate that the term has no full normal form. No positive conclusion certifies termination.

**Proof.** Substitution preserves a selected derivation when the substituted expression has the assigned label. Induct on derivations, renaming binders freshly and weakening by unused variables as necessary. At the lambda rule substitute separately in every premise. This proof refers to the rules, so an implementation may discard some derivations.

Suppose a closed strongly normalizing term has label zero. Choose one minimizing the maximum possible β-length, then the syntax size. If zero was propagated through an application from a child, take that strictly smaller closed subterm. Otherwise follow the application spine to the first lambda. A zero-labeled argument or strict prefix again gives a smaller counterexample. The head lambda must have positive label f and must have at least one argument, of positive label a. By the lambda rule and substitution, contracting this first redex yields a prefix with some label $b\le A(f,a)$. Retain the derivations for each remaining argument. Left monotonicity propagates the inequality to the final result, so the reduct still has label zero. Its maximum reduction length has decreased. Both alternatives contradict minimality. By relevance we have excluded weak normalization too.

## A table one can reuse by hand

The first table in [the checker](../eager49.py) is

~~~text
    0 1 2 3 4 5
0   0 0 0 0 0 0
1   0 0 5 0 3 5
2   0 1 2 3 4 5
3   0 3 3 0 3 3
4   0 3 5 3 3 5
5   0 5 5 3 5 5
~~~

For $X=\lambda x.x(x B_x)$ and $B_x=\lambda g y.y(x I)(x g)$, choose 2 for I and 1 for X. When the label of x ranges from 1 through 5 choose the labels $(4,5,5,4,5)$ for $B_x$. For a given x and g take the row indexed by their curried application $A(B_x,g)$ as the label of the abstraction over y, using the chosen label of $B_x$ here. These choices satisfy the lambda inequalities by direct inspection. The body $x(x B_x)$ gives labels $(0,5,0,3,5)$ in that order. Thus $X X$ gets $A(1,1)=0$.

The inference procedure computes sets bottom-up and caches by syntax and labels of only the free variables. At an application, a zero in either set suffices. At a lambda, intersect the sets of qualifying f as the argument label runs through all positive values. An empty set blocks that inference. The checker verifies each table independently, then rebuilds all used lambda judgments. It does not trust the search solver.

## Discovery and transfer

For discovery we ask for a square of small integers. Fix $A(1,1)=0$ and seek label 1 for the operand X of the self-application. Assign a positive unknown to each lambda in each environment of positive labels. For each possible argument constrain the computed body label to be at most the table entry. These constraints suffice to find tables, even though the set-valued checker can reuse a table more flexibly. [Optional Z3 search](../synth49.py) implements the constraints. Search timeouts and the choice among multiple models can change the table library. The seventeen published tables are frozen for exact replay.

In [411](411-wrapper.md) the earlier passes left 371 expressions, of which 182 were relevant. The first table alone handled 31 of those 182. The full library handled 87. The last figure measures results on the discovery family.

For a separate test we removed all 955 sources beginning with the exact 20-bit wrapper prefix from the [27,085-source snapshot](https://github.com/rain-1/lambweh/blob/c3cc36a/results/sweep/remaining49.csv.gz). The resulting source sets are disjoint. They may have β-equivalent members. We used the first closed relevant core reached by stripping unused outer lambdas or performing forced head contractions, using at most nine inspections. A discarded outer lambda requires its body for full normalization. Confluence justifies the head steps. We reached 6,632 eligible cores out of 26,130 sources. Table one proved 517, and table two added 539. Together the seventeen proved 1,467. [Every success](../results/eager49.tsv) specifies the source, prefix and first successful table. Prefix letters p and h mean stripping a binder and performing one head contraction respectively. A dash means no prefix.

~~~sh
python3 -BO eager49.py ../lambweh/results/sweep/remaining49.csv.gz > /tmp/eager49.tsv
diff -u results/eager49.tsv /tmp/eager49.tsv
~~~

The prefix bound, finite tables and inference strategy are incomplete. No negative conclusion follows from failure. The proof of the rules is handwritten.

> **Follow-up.** Among the 1,467 successes, [64 answer full questions in the later archive](413-bridge.md). [Report 414](414-roots.md) compares both table libraries under the same prefix budget.
