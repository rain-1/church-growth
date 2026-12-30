# 487. A finite graph for the one path a numeral must take

A divergence proof at input seven leaves infinitely many possible record-setting inputs. Can one graph cover the entire tail? On the [1,288 remaining 35–37-bit programs](../results/round482/open.csv) the [new test](../spine_tail.py) proves **406** have no numerical answers beyond an explicit cutoff. The largest cutoff used is small enough to put in the certificate. No extrapolation from small inputs is involved.

For example, consider 35-bit rank 5036461.

~~~text
P m = m (λa.a (λb c d.a (d d))) m
00010110000110000000011111001101010
~~~

[Note 302](302-census.md) reported a failure of full normalization at seven. With closure depth two and stack blocks of length one, the new proof takes 14,059 abstract transitions and **excludes a numeral at every positive input**. At zero the result is zero. We have learned the entire numerical domain without settling full normalization on each input.

## The necessary path

Supply $M=C_n=\lambda f x.f^{[n]}x$, where brackets count iterations. Use full normal-order β reduction without η. Only a literal $C_k$ counts and we measure the largest such k so far. If $P M$ scores, then for fresh rigid f and x,

$$
P M f x \longrightarrow_\beta^* f^{[k]}x.
$$

Run head reduction with a stack of unevaluated operands. When the head is f with **exactly one** operand, discard the f and continue with that operand on an empty stack. A possible success must eventually reach x with **no** operands. A lambda with no operands, another arity for f or x, or a head computation that continues forever cannot do this. Confluence and normal order justify each observation. The converse is unnecessary because the extra arguments can mask a missing binder.

This is why the calculation can ignore all the arguments of a wrong-shaped neutral. Unlike the [earlier demand analysis](286-reject.md), it follows one machine configuration at a time and stores the stack explicitly.

## One grammar for infinitely many inputs

Fix nonnegative p and q. With $f^{[p]}$ denoting a prefix of p applications, use the regular grammar

$$
M=\lambda f x.f^{[p]}B,\qquad B\to f^{[q]}x\ \mid\ f B.
$$

It contains $C_n$ for every $n\ge p+q$. Permit separate copies of the input to choose different lengths. That adds possibilities, so an impossibility proof remains sound. Putting some copies before the choice and some after changes which closures can be distinguished at a fixed depth.

The graph has two stores.

1. **Closures.** An address consists of syntax and the live environment projected to depth d. At the last level all deeper pointers share a placeholder. Environments of unused variables are ignored. Under that address store *all* the actual tuples of argument addresses encountered, including their links at full address depth. A variable looks up its argument directly. When a new tuple arrives, revisit every stack that has demanded this head. When a new demand arrives, try every stored tuple. In particular the placeholder is never executed as a term.
2. **Pending operands.** Keep a front block of at most w argument addresses, top first. If a push overflows, retain the first operand and save the rest under a key made of that tuple and a bit saying whether a further block follows. Record all continuations observed at that key. On emptying a front block restore every allowed continuation. A new continuation must also be sent to every head waiting for this key. An initial stack longer than a block is split the same way, splitting again on restoration if needed. The bit distinguishes a final block from one with more pending arguments.

For a negative width the implementation instead retains the first $|w|$ operands and a flag for a nonempty discarded tail. Needing any discarded operand aborts that attempt. Knowing that there is at least one such operand can still rule out an arity.

## Why a closed graph is enough

At the root put P over the stack $M,f,x$. An application pushes its right closure then follows its operator. A lambda pops an argument into the environment and enters the body. A grammar choice generates both successors. Use the rigid-letter rules above at f and x.

Represent a concrete closure by its projected address together with the stored tuple of addresses for its live bindings. A concrete stack is represented by its front block followed by a path of stored continuations. Induction on the length of any finite computation now gives a path in the graph.

* At a push both concrete child closures are represented because projection restricts to their live variables. The new front and any saved tail are among the allowed choices.
* At a pop the actual argument is one of the recorded possibilities and the old captured tuple is among those tried. The new body and, when needed, the restored block are covered.
* The concrete iteration length expands by a permitted sequence of grammar choices. At a rigid letter the same arity is known from the front and whether a further block exists. A discarded tail can only stop a proof.

No accepted graph contains a possible successful exit. The state space for fixed parameters is finite, since the syntax is finite, address depth and visible block size are bounded and store entries range over finite sets. A budget stop has no mathematical meaning. After saturation the checker freezes the stores and **replays the initial state, every head/stack/environment combination and all restoration obligations**. Any missing consequence or possible success prevents acceptance.

## What this buys

| Bits | Entering | Stack graph | [Grammar 485b](485b-grammars.md) | Both | Union |
|---:|---:|---:|---:|---:|---:|
| 35 | 92 | 44 | 45 | 27 | 62 |
| 36 | 400 | 133 | 125 | 72 | 186 |
| 37 | 796 | 229 | 224 | 121 | 332 |
| All | 1,288 | 406 | 394 | 220 | 580 |

The grammar rules out positive scores from input two. The stack graph rules out even zero on its certified tail. Both give an eventual constant upper bound on the running record. Neither asserts divergence on every missing input. The first graph policy alone accounts for 129 successes. The maximum state count among saved successes is 14,905 for 35-bit rank 5037016.

[Saved graph parameters](../results/round488/spines.csv) · [Combined results](488-jump.md) · [Tests](../test_polynomial_round.py)

~~~sh
python3 -m unittest test_polynomial_round
python3 polynomial_round.py
python3 polynomial_round.py --discover
~~~

The middle command reconstructs each successful graph from its parameters. The last repeats the search on all 1,288 cases including failures. The tests include confirmed numerical hits as negative controls. These are mathematical proofs and executable checks without a Lean formalization.
