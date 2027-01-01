# 680. Discovering the induction hypotheses by opening one more copy

[Prover](../questions680.py) · [Results](../results/size678/automatic.csv) · [Earlier hand calculations](669-probes.md)

Use full normal-order β-normalization without η on $M=C_n=\lambda fz.f^{[n]}z$. Measure unshared BLC output bits. Every accepted program has a primitive recursive size ceiling and normalizes on every positive input.

Consider row 35,
$$
\lambda m.m\,(\lambda a b.b(b(a(\lambda c.a)))).
$$
After opening the composition on a fresh q we need the normal form of $X_n$, where $X_0=q$ and $X_{i+1}b=b(b(X_i(K X_i)))$, $K u v=u$. Knowing that $X_i$ has a normal form does not justify applying it to a constant function returning itself.

Instead, opening the next copy on a variable **generates a question**. Can we also normalize $X_i(K X_i)$? Put $Y=X_{i+1}$. Then
$$
Y(K Y)=(K Y)((K Y)(X_i(K X_i)))=Y.
$$
So the new question reduces to the old one at the same successor, which in turn uses only the new question one level down. Both base cases are immediate. For the whole answer it suffices to store the two normal forms simultaneously. Nothing requires X to accept an arbitrary endofunction.

## Search and proof

Strip the input binder and any following output binders, interpreting their variables as fresh rigids. Recognize an application of M to a step, possibly with further copies of M acting on that step. This makes $n^d$ updates for some fixed positive d. Use the first further operand as seed, or open on a fresh variable when it is absent. Any remaining operands belong to the initial question. The input symbol inside the step is a literal numeral with known readout, with no general numerical reduction rule needed here.

A question is a term template with occurrences of X all denoting **the same state**. Each rigid placeholder Q independently ranges over variable-headed terms with normal arguments. A second placeholder V ranges over arbitrary normal forms. Initial questions and generated questions are interpreted universally over these parameters. For each question E do both of the following.

1. Insert the actual seed for every X, reduce the head and demand a complete normal form.
2. Insert the step on X for every X, still using the **same old X** throughout. Normalize by the rules below. Every unresolved old call becomes a question at the smaller index.

Beta reduction uses capture-avoiding substitution. At an output lambda open on Q and restore the binder. At a rigid head normalize every operand separately. A V or M with no operands can be read directly. At an old-state head stop with the **entire argument list**. Simplify the arguments by head reduction. A rigid application may be replaced by Q after requesting normal forms of its operands. Inside an unused binder we may simplify its body and restore the binder. Optionally replace an abstraction by V after proving its normalization. All questions needed by these simplifications are added too. A V applied to even one operand is insufficient information.

The only accepted searches exhaust a finite work list with every base and step check successful. Induct on the iteration index, simultaneously for all the questions. Every old-state request is at a strictly smaller index. The head reductions and openings within a single check are finite, even if a query generates itself for the previous level. In particular this is not a guess about when an orbit repeats.

For the size bound, each completed check has a fixed finite number B of subrequests and a fixed finite amount of template manipulation. With concrete trees one can even keep unnormalized copies of $X_i$, whose initial construction takes primitive recursion in i. A depth-i expansion visits at most $(B+2)^{i+1}$ checks. Count them in evaluation order so that the normal forms from earlier calls may enter later ones. Each local operation on the current maximum tree size is bounded by a fixed primitive recursive function, including substitution and all copying. Iterating this bound along the visit count is primitive recursive. Unary indices add at most a quadratic cost. This also explains why the promise here is about the full normal form, without an estimate of leftmost execution time.

## Limits

The algorithm can refuse perfectly good programs. Row 49 replaces the body above by $b\,b\,(b(X(K X)))$. The same probe now exposes a self-application demanding itself. [682](682-cases.md) proves divergence there independently. A failed search alone would not have done so.

Run `python3 -B race681.py 5` to replay the 26 first successes. In `680-exact-k` the number k counts all questions including the root. The current successes need only two or three. The driver fixes the order of methods, so these counts do not measure unique coverage.
