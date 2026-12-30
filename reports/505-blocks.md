# 505. Save the stack, then count the letters

One of the 41-bit survivors of [the deep pass](501-round.md) has this proof record.

~~~text
rank,policy,flip,cap,tasks
205438544,7,0,4,285
~~~

In **285 transfer tasks**, the graph proves that no numerical output from input three onward can exceed four. It uses blocks of just **two operands** while allowing stacks of unbounded length. The answer four is actually attained.

## Where the four comes from

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β normalization without η. Only a literal $C_k$ scores k. The running maximum starts at $-1$ and ignores other outcomes.

~~~text
00010110000110000001110000001110011101010
λm.m (λa.a (λb c.b (λd e.d (d e)))) m
~~~

Fix **any** integer $k\ge1$. Write $A=C_k$, $B b c=b A$, $K a b=a$ and $U_k m=m(\lambda a.a B)m$. The displayed term is $U_2$. Write $W=A A=C_{k^k}$ by positive Church exponentiation.

**Claim.** $U_k$ normalizes at every input. Zero scores zero, every positive multiple of four scores $k^k$, and the other inputs miss.

Indeed $B b=K(b A)$, so $B(B b)=B b$. The program supplies n copies of B as successive arguments to M. At zero this leaves $C_0$, and at one it gives B. At two or more, the first two copies give $M B B=B B=K(K W)$. Each further argument B advances one place around

$$
K(K W)\ \longrightarrow\ K W\ \longrightarrow\ W\
\longrightarrow\ B\ \longrightarrow\ K(K W).
$$

For the third arrow, $W B$ is the positive power of the idempotent B, hence B. The two wrapped numerals have extra binders. B ignores its second variable, so it cannot be a numeral. This gives the claimed pattern. The graph found the cap without discovering idempotence or the period.

## The graph extension

[The old weighted graph](495-unrouted.md) follows an abstract head machine with a stack. On an empty stack, require two actual exposed lambdas to introduce the rigid letters f and x. At that depth, f with one operand switches to it, adding one unit of weight. Bare x succeeds. Wrong rigid heads, a third lambda or wrong arity cannot be a literal numeral. The sole successful observation of $C_k$ has weight k. The graph can have infinitely many concrete calculations behind one state.

The old implementation discarded a suffix on overflow and abandoned a proof if that suffix became necessary. [487](487-spine.md) could recover a hidden stack but only asked whether any score was possible. We combine **recovery, literal binder checking and weights** in [one graph](../path495.cpp). Three details matter.

### 1. Save a block instead of forgetting the operand

A machine stack has a visible segment and either no tail or a pointer to a saved block. On a push into a full segment of w operands, use the following key for the segment being saved.

$$
(\text{ordered tuple of w operand addresses},\ \text{is there an older block?})
$$

Associate each key with a set of possible links to the older block, including the bottom marker where appropriate. Store the old link and use the key itself as the new tail. The new visible segment contains just the pushed operand.

When a lambda would pop from an empty segment over a saved block, register the current graph vertex, the address of the lambda in its environment, and the current binder depth as a request on that key. For **every** older link, restore the w saved addresses with that link and add a zero-weight edge to the restored configuration. A new older link also satisfies **all previous requests**. This last direction matters even after a configuration has been processed. The same restoration is required at rigid f with empty visible segment and nonempty tail, where there might be precisely one hidden operand. Bare x cannot succeed with any hidden tail. A nonempty visible segment over a saved block already contains at least two operands in total.

For soundness, consider any finite prefix of a concrete successful observation. Represent each consecutive full block by its key and its actual older link. A push adds that link before taking the next step. A required restoration includes the concrete older link, irrespective of the order in which the graph discovers the request and the link. Binder depth comes from the request. Induction therefore gives the same observation weight on a path of the saturated graph. Keys can form cycles, and distinct histories may be joined at a block. This can only add paths.

### 2. Split the input before looking for positive cycles

For a policy $(p,q,d,w,b,s)$ take a separate graph for each $r=0,\ldots,s-1$. The input has the grammar

$$
M=\lambda f x.f^{[p]}Y,\qquad
Y\to f^{[q+r]}x\ \mid\ f^{[s]}Y.
$$

This covers every input $n\ge p+q$ by taking $r=(n-p-q)\bmod s$. Different uses within a graph can still choose different lengths. They now agree on the residue. A spurious cycle assembled by alternating incompatible residues can disappear. Require **all** s graphs to succeed, use the maximum cap and sum the task counts. For example, policy 12 uses $(1,2,3,-2,2500,2)$, where the minus sign on w selects restoration. Width two applies to each visible block independently.

### 3. Preserve the environment and the cost

An operand address indexes a syntax site and a fingerprint of live bindings up to depth d, now up to nine. As in 495 every distinct tuple of actual live addresses at that key is retained. A new tuple is tried at every demand, and conversely. Projection collisions merge possibilities. The new hash tables for looking up state and address keys compare the keys for equality. The old linear lookups and the new indexed lookups produced identical weighted decisions on the 955-source trial for policies 6 through 21.

All edges except the observed rigid f have weight zero. For each strongly connected component reaching a successful exit, refuse a bound if any internal edge has weight one. Otherwise every such component can be contracted at zero cost. The longest remaining path is an upper bound on **every successful score** by the simulation. A graph with no successful path gives cap $-1$. Incomplete saturation, resource exhaustion or an unbounded abstract path yields no proof. A successful finite cap implies a bounded running record since only finitely many earlier inputs are omitted.

## Measurement and replay

| Bits | First graph batch | Larger graph batch | Of these using a residue split |
|---:|---:|---:|---:|
| 38 | 192 | 36 | 27 |
| 39 | 2,779 | 115 | 254 |
| 40 | 6,046 | 336 | 569 |
| 41 | 13,960 | 641 | 1,254 |

Counts credit the first successful policy. The two batches are disjoint. The residue column covers both batches and is not an ablation. The first includes the old policy 5 and a deeper discard policy 11. The second runs only on programs left after the intervening proof searches. At 38 bits, 115 first-batch graphs have no numerical exit, 65 cap the score at zero and 12 at one. Those bounds can be loose.

[The driver](../graph505.py) stores the successful policy, the choice of original or β reduct, the cap and the task count in the [archive](../results/round501/). Replay reconstructs the terms from their ranks and reruns the recorded policy. For a fresh search add `--discover` to the graph commands in [501](501-round.md). The larger batch reserves up to 64,000 entries per main table. A larger process stack is useful for the recursive component traversal.

~~~sh
ulimit -s 32768
python3 graph505.py
python3 graph505.py --wide
python3 -m unittest test_blocks505 test_path495
~~~

The controls include restoration at f, excess operands, refusal of a bound on the identity program, the exact four-cycle family and direct finite observations against saved caps. A timeout has no evidential value. These are exploratory proofs with executable replay, without Lean verification.
