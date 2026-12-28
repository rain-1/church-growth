# 355a. Every deleted subtree costs an outer application

Let $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, and

$$
 X_{a+1} A B Y=Y\,\underbrace{X_a\cdots X_a}_{c}\,A\,B\,Y .
$$

Write a raw expression as a binary application tree with an atom for each $X_i$. Use the rightmost-leaf rules of [342](342-projection.md), equivalently the finite-run relation in the Lean formalization. The count k is the number of saved outer M applications. When a run finishes, full β-reduction without η gives the literal numeral of index $n^{n^k}$ for positive n.

**Theorem.** Assume a finite run on a tree A saves k applications. If B comes from A by lowering labels and deleting operator subtrees, then B also has a finite run and its saved count is at most k for every $n\ge1$. If at least one subtree was deleted and $n\ge2$, the new count is **strictly below** k. Neither a saturation assumption nor a particular value of c is required.

## Why strictness survives

Count atoms. Let their number in V be $m(V)$, independently of labels. During a zero repetition $M A B\to A^{[n]}B$ the change in mass is

$$ (n-1)m(A)-1. $$

At a positive leaf with third operand Y the change is

$$ m(Y)+c-1. $$

Both are nonnegative for $n\ge2$. Moreover, if two runs perform matched repetitions or matched positive steps, the change in the larger tree is at least the change in the smaller tree. The relevant operand on the larger side still embeds the one on the smaller side.

Induct on the larger run. At the application spine either an operator on the way to the redex was deleted, or the roots of all those applications still match. In the first case move only the larger tree. The smaller one stays embedded. In the second case a matched positive head can expand on both sides, or its label on the smaller side was lowered to zero. Then move the larger side alone, since the replacement still embeds a zero. If any argument application has discarded its operator, the positive replacement inside that operator can be ignored as well. At a zero repetition, if the active zero is gone but its parent remains, keep one copy of the parent. If the entire parent was dropped, discard all the copies. Otherwise repeat on both sides.

So the mass gap cannot shrink during these moves. A matched save subtracts one from both masses and increments both counts. If only the larger tree saves, the weak inequality for the remaining runs is enough to give a strict one for the original runs. A terminal atom cannot strictly embed any nonempty tree of smaller mass. This proves both inequalities. The weak proof uses only the availability of one copy at a zero repetition.

The strict inequality would be false at $n=1$. The step $M M M\to M M$ itself deletes a leaf without changing the saved count.

## All atoms contribute

Write $\nu(A)$ for the count on $A M M M$. Delete one operator leaf at a time until only the root remains, then lower the root to zero. This uses exactly $m(A)-1$ strict comparisons and one weak comparison. Whenever the observation of A has a finite run,

$$
 \nu(A)\ \ge\ n^n + m(A)-1 \qquad(n\ge2).
$$

The width bound needed to justify fans follows immediately. The argument counts even descendants buried deep in an operand. It gives no independent proof of termination of the original observation.

## Reproduction

The proofs are `Church.Run.prune`, `Church.Run.pruneStrict`, `Church.Run.extra` and `Church.Run.mass_credit` in [Church/Embedding.lean](../Church/Embedding.lean).

~~~sh
lake build Church.Embedding
~~~
