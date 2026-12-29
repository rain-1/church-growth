# 476. Get exact BLC lengths by tracing variable occurrences backwards

[The 472 evaluator](472-second.md) forgets the identities of free variables. It can count the nodes in a normal form using a small table of subproblems, but two terms with identical table keys can have different BLC lengths. [474](474-lengths.md) solves that problem for words with a single neutral payload. The following extension works on **arbitrary closed inputs** whenever its bounded search succeeds.

The [new implementation](../weight57.py) gives [121 exact lengths](../results/weight57.tsv) among the 352 residual terms from [464](464-orders.md). Each is below $10^{227}$ bits, far below the initial tower of 18 twos in [w218](383-triple.md). Row 24 reproduces the independent word calculation. For row 30 we now obtain **3,203,463 bits**. We use full β-normalization without η and unshared syntax. Resource failures stay open.

## Put the cost on the binder

Use one-based indices. A variable costs two bits plus one for every intervening lambda between the occurrence and its binder. **Every syntax node therefore costs two bits before these crossing charges.** In $\lambda x.\lambda y.x\,y$, five nodes cost ten base bits. Only x crosses the inner lambda. The result costs eleven bits.

At readback an exposed binder supplies a fresh rigid symbol. We can replace every such symbol by the same mark 0. Unopened binders retain their original indices. The key distinction is between identical symbols in different **input positions**. Track how many times each position contributes to the output, including repetitions after substitution. A position erased in reduction has multiplicity zero.

For every open evaluation problem v, return a triple.

* n counts unshared normal-form nodes.
* b counts its bits, charging free occurrences two bits plus their depth inside this problem. An enclosing calculation will pay for any additional intervening lambdas.
* w assigns a nonnegative multiplicity to every occurrence of 0 in v. It counts the copies of that occurrence surviving in the normal form. It lives on the **input** tree.

This is a finite proof rule for a completed calculation. Assigning different names to identical 0 symbols preserves all head reductions and all argument counts, as in 472. For correctness, temporarily give each original occurrence a distinct name. Substitution copies it with that name. The names never participate in a β decision.

## Forward reductions, backward weights

A head walk records a trace. Descending into an application pushes its operand. At a binder with a waiting operand a, substitute a in the body f. At a rigid head recursively read every waiting argument. At a binder without a waiting argument recursively read its body with 0 substituted. In both recursive situations we can return the weights to the original syntax.

For a substitution $f[a/d]$, d denotes the one-based index of the binder being opened, adjusted as we descend. Given weights on its result, `pull` returns weights on f and a.

1. At a substituted variable, give the whole local weight tree to a. The old bound position gets no weight.
2. At 0 keep the weight for f. Other unaffected bound occurrences have zero weight.
3. At a binder recurse one level deeper. At an application keep the two body results in their respective positions and **add** the operand weights pointwise.

These rules follow by structural induction. The substitution is always into a body whose only external variables other than the opened binder are rigid. There is no need to shift a pending positive index in the operand. A zero weight for an entire subtree lets us skip it.

At a rigid head with k operands add $1+k$ nodes and $2(1+k)$ bits to the sums from the operands. Start the head itself at weight one. Now reverse the trace. Undoing substitution recovers the operator's body weights and returns the operand weights to the stack. Undoing an application pops those weights into the right subtree. Ordinary β steps change neither output total.

The interesting case is the exposed lambda. Pull the body profile back through the substitution of 0, separating the old free occurrences from the new rigid occurrences. Let W be the sum of the **old** weights. The returned node count is $1+n$ and the returned bit count is
$$
 2+b+W.
$$
Only the old free occurrences cross this binder. The new ones refer to it directly, with deeper intervening lambdas already charged. Discard their weights. This proves the claimed invariant by induction on a completed readback. A closed source must have zero external weight.

## Storage and checks

We intern the binary weight trees, use a single zero for the empty tree and memoize addition and pullback. Variable counts are arbitrary-precision integers. This makes the work depend on the number of different weight patterns encountered, which can still be large. For example, a huge number of copies of one operand may have the very same weight pattern. The node interning, profile, head walk and weight table have separate cutoffs. The machine makes no divergence inference from them.

~~~sh
python3 -BO -m unittest -v test_weight57
python3 -BO weight57.py > /tmp/weight57.tsv
diff -u results/weight57.tsv /tmp/weight57.tsv
~~~

The [tests](../test_weight57.py) compare with the direct closure normalizer on 6,060 small normal forms through 22 bits, exercise erasure and variable capture, and check eight of the 57-bit lengths against [an evaluator retaining actual indices](../normal_size.py). The weighted run used Python 3.15.3 with recursion limit 4,000. The precise cutoff set may depend on the runtime. Numerical values of completed evaluations must agree.

A [second comparison](../compare57.py) conditions on the 121 weighted successes. The older shared evaluator matched 47 at a limit of 35,000 syntax nodes and 76 at 240,000, including eight of nine weighted successes at 57 bits. All completed lengths agreed. Run `python3 -BO compare57.py`. These counts measure overlap on this subset. The weight table uses extra storage, and this experiment does not compare equal wall time or memory.
