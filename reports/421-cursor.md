# 421. Thirty-four copies are enough forever

**Feedback row 148 never reaches a lambda.** A 49-bit program spends its early life constructing a much larger operator Y. It produces a sequence of delayed copies of Y. When we give Y fresh arguments, it produces the *same sequence of delays* on one of them. A bound on the gaps between consecutive delays guarantees an endless supply of arguments.

~~~text
0100010110101000000101011100000011110011101010110
(λu.u u u) H
H a b = a (B b) b a
B t = λc d.t (c d)
~~~

Use call-by-name weak-head β-reduction without η. All the steps in the return are forced. The result also excludes a full β-normal form. The [first part](420-queue.md) supplies a verified finite path into a machine on prefixes. The [discovery program](../cursor49.py) finds the block and replays its action. [Lean](../Church/Cursor.lean) checks the general arithmetic invariant and its instance on all 34 numbers. The compiler, β-reductions and link between the two machines are outside the Lean theorem.

## What the program built

Write $Y_k=B^k Y$. Index a list starting at zero, including the operator in position zero. It denotes the left-associated application of its entries. A displayed prefix in this report always has **at least three further arguments**. Their values do not matter.

After the initial reduction in [420](420-queue.md) and 294,549 updates of its shorter machine we find a list beginning with $Y_{e_0},Y_{e_1},\ldots,Y_{e_{33}}$. Here is e.

~~~text
  8  16  20  39  43  50  54  57  80  84  91  95  98 109 113 120 136
140 147 151 154 177 181 188 192 207 211 218 222 225 236 240 247 251
~~~

There are actually 37 equal underlying operators in the prefix. The final three delays are 254, 261 and 260. We can drop those three. In particular we need never explain away the decrease at the end of the run.

Define Y exactly by removing the initial eight B constructors from the first token of that state. Its expression is a finite tree of the A, Q and application constructors of 420 with their delays. The checker excludes every forgotten argument from this tree. The 34 occurrences agree even on their stored payload, independently of their delays.

How much syntax did the 49 bits build? Y alone takes **5,982,172,219 bits**. The first 34 delayed copies applied left to right take **203,393,915,312 bits**. These are intermediate expressions during evaluation. Neither is a normal form. To count the expanded tree, each application adds two bits to its children's costs and each B on a closed term adds thirteen. We calculate the costs of A and the one-hole context Q from the raw definitions in 420, then count each use separately even when the evaluator shares the underlying node. The prefix costs $34|Y|+13\sum_i e_i+2\cdot33$.

The second witness comes from giving Y **four fresh rigid arguments** and a reserve of at least three. In 239,647 queue moves, for arbitrary f, x, z, w, we get the following prefix.

$$
  [Y,f,x,z,w,\ldots]\ \longrightarrow^+\
  [f,x,B^{e_0}z,\ldots,B^{e_{33}}z,\ldots].
$$

This notation is important. We have proved a statement about calls with a reserve. In particular it would be unsafe to discard w from the hypothesis just because it is absent from the conclusion. The input reserve supplies any additional arguments required by a macro of 420. The output again has a reserve. The four symbols remain opaque until f reaches the head. Substituting concrete terms for them therefore preserves the finite path. The path includes a Q contraction, so it has positive β-cost.

## A general cursor theorem

Let the block e have length m, start at $a\ge0$, and have successive differences in $[0,d]$. Assume an operator Y satisfies the prefix law above for this block. Put

$$
 R=1+a+d,\qquad m\ge R+2.
$$

Consider any list of copies of Y with delays $k_0,k_1,\ldots,k_{n-1}$, again followed by the reserve. Define the cursor $p=k_0+3$. Here are sufficient conditions for weak-head divergence.

1. The list includes positions p and $p+1$, so $n\ge p+2$.
2. Every consecutive delay difference is between zero and $R-1$.
3. At the cursor the stronger bound $k_p-k_{p-1}\le d$ holds.

**One step.** The $k_0$ initial B's package the next $k_0+1$ arguments into their left-associated application f. The next three entries supply x, z and w, so z is exactly $Y_{k_p}$. Apply the prefix law. Unpacking f restores its entries without changing their order. The new delay list is

$$
  k_1,\ldots,k_{p-1},\
  k_p+e_0,\ k_p+e_1,\ldots,k_p+e_{m-1}.
$$

The output reserve justifies cutting the list immediately there. No statement about subsequent values is required.

**The only new gap.** The join between the old and new segments has gap $k_p-k_{p-1}+a$. It is nonnegative and at most $d+a=R-1$. All other gaps are inherited or internal to e. This proves condition 2 for the next step.

**Why the stronger bound renews itself.** The new block starts at position $p-1$ of the new list. Its new cursor is $p'=k_1+3$. Hence

$$
 \boxed{1\le p'-(p-1)=1+k_1-k_0\le R.}
$$

The new cursor lies at least one place inside the block. The preceding position is inside too. Thus the next cursor gap comes from e itself and is at most d. Moreover, even at offset R there is room for the following argument since $m\ge R+2$. This proves conditions 3 and 1. Every round has a positive number of forced β-steps, ruling out finite weak-head evaluation.

## Why this list works

Here $a=8$ and $d=23$. The largest permitted gap after a join is $23+8=31$. The next cursor is at offset **at most 32**, and the following argument is at offset at most 33. A block of **34** entries fits exactly. The initial list equals the block itself, with $p=11$, so all three hypotheses hold. This width is sufficient and sharp for the stated numerical test. No minimum over all proofs is claimed.

The key distinction is between the size of a delay and its change from one entry to the next. A direct simulation of the abstract update reaches leading delay 22,063 after 2,500 rounds. The proof never puts an upper bound on that leading delay.

## Automatic discovery and scope

The search starts with the queue of 420. At each step with an A or Q at the head, it checks for a repeated payload beneath the initial B layers. It skips groups too short to pay for the first cursor. With the delay removed, it evaluates the candidate on the four rigid symbols, caching the result by payload identity. If the output starts with f and x, it scans the runs of delayed copies of z in increasing prefix length. The first sufficient width is retained. The candidate must contain no opaque slots. The search limits both the entrance and each separate action to 300,000 shorter moves. A failed search is inconclusive.

A second pass replays the two paths without the discovery cache. No step consults a forgotten operand. The replay compares both extracted lists with the literal list in the Lean source. [The Lean file](../Church/Cursor.lean) defines the update on bounded lists, proves preservation for every block meeting the inequalities, and checks the concrete adjacent differences by reduction. Its theorem **ready148** says that for every natural round count the list still supplies the required positions. It does not assert a theorem about BLC syntax.

~~~sh
python3 -BO queue49.py
python3 -BO cursor49.py
lean +leanprover/lean4:v4.37.1 Church/Cursor.lean
~~~

[The full portfolio](419-portfolio.md) uses this result at any demanded head exposing $H\,H\,H$ with an arbitrary suffix. The width argument itself is independent of the particular spelling of H, A and Q.
