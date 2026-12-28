# 396. From twenty million sources to 58 comparison questions

For **exactly 49 bits with a literal Church two**, the search for an improvement over [Melo](385-melo.md) is down to **63 other sources in 58 groups**. This follows from the [119-row first pass](393-literal.md) and the additional tests below. The groups are a sufficient set of questions. Separate groups might still give the same answer. The other 49-bit sources, including programs that make a Church two at run time, are outside this bound.

The [ledger](../results/residual49.tsv) retains all 119 rows in their original order. Filter on status `open` and take distinct representative strings. Each is a closed 49-bit BLC term. The reference itself has a separate status. In the numeric column a tree row gives exact bits, a finite row gives charged machine operations, an iterate row gives the iteration count, and zero means the column is unused.

| Decision on the 119 rows | Count |
|---|---:|
| Melo | 1 |
| The swapped kernel and the padded 47-bit expression | 2 |
| Exact sizes by shared reduction | 16 |
| Finite application tables with a size bound | 14 |
| Iteration on a fresh variable | 14 |
| Repetition with a spare binder (pad) | 4 |
| Large power and large constant stack | 2 |
| Strict application and constant loops | 3 |
| Open here | 63 |

Use full β-normalization without η. The score is the unshared BLC syntax length. A closed normal form with s nodes costs at most $s(s+1)$ bits. A full diverger cannot improve the score. [391](391-flip.md) compares the swapped kernel and [389](389-census.md) handles the 47-bit program under one unused lambda, costing two extra bits. Shared substitution directly gives at most 142,682,554,541,591,751 bits on the 16 tree rows.

## How to get an upper bound from a yes/no normalization test

A finite [Lambweh call table](https://github.com/rain-1/lambweh/blob/02892ad/reports/100-call-table.md) forgets the shape of the output. In full mode every already normalizable neutral has value zero. At a rigid application quote the operand before returning zero. To quote a lambda, apply it to a fresh rigid variable, then quote the result. Variables read values from the environment, lambdas capture environments, and applications evaluate both sides and look up a pair of values. A successful finite table completes every such request before it can be reused. It contains no speculative cyclic returns.

**Cost transfer.** Suppose a full-mode run finishes with the finite verdict in at most $c=20{,}000$ machine operations. Restore the concrete neutral spines, with globally fresh names. Replay each cached call by copying its earlier derivation, substituting the current representatives for the input values. This is valid for *all* representatives. A closure has the recorded code and a concrete environment representing the recorded entries. A neutral can only be extended by a quoted argument or returned. Its identity and its internal arguments are never tested. Induction on the completion order thus justifies the replay, even when two uses of a table entry build different trees.

There are at most c completed entries, and any one replay before inlining has at most c operations and c further references to earlier entries. Consequently fewer than $(2c)^{c+2}$ operations suffice without memoization. Each operation allocates at most a constant number of nodes of a concrete output graph. A rigid spine can share its existing prefix, a lambda is produced by quotation with one fresh variable, and environment lookups need only pointers. The graph is acyclic, and counting paths rather than vertices restores every occurrence. Ten nodes per operation more than suffice. Thus there are fewer than $2^{400000}$ graph nodes and fewer than $2^{2^{400000}+1}$ tree nodes. This elementary bound is already below the threshold after the quadratic readout. For $a_1=2,\ a_{i+1}=2^{a_i}$ even $a_7$ suffices, and Melo exceeds $a_{10}$ by [385](385-melo.md). This argument would not apply to a proof that guesses values for cyclic requests.

## Fourteen long iterations

After β-reduction under any initial binders we recognize $C_n\,L$. The indices are 65,536 on twelve sources and $2^{256}$ on two. The arithmetic uses $C_a C_b=C_{b^a}$ for positive indices and the extra identity $J J=C_{2^{256}}$ for $J x=x(x M)$ and $M=C_2$. Indeed $J C_x=C_{2^{x^2}}$, and $J J=J(J M)$.

* When L is affine, meaning each binder has at most one use, $\lambda z.L^{[n]}z$ is affine too. Every contraction reduces node count, so full normalization terminates with at most the initial number of nodes. This argument allows free references to permanently rigid outer binders.
* For $L=\lambda x y.x M$ the first call on z gives $\lambda y.z M$ and every further call returns the same expression up to α-renaming.
* For $L=\lambda x y.M x$ the first call gives one ignored binder around $M z$. Every further iteration adds exactly one. Indeed $M(K u)\to^* K u$ with $K u=\lambda y.u$.

The recognizer limits the prefix to 25 steps and the term before expansion to 400 nodes. Even $500(n+1)$ nodes cover the resulting readbacks.

## A spare binder can break a loop

Write $P=\lambda x y.x M x x$. Then $P P$ returns an unused lambda around $P M P P$, and $P P P$ gives the same body. It reduces to

$$
 M M M M P = C_{65536} P .
$$

Starting at a fresh z, $P^{[i]} z$ for $i>0$ has normal form $\lambda y.U_i$ with y unused and $U_i$ neutral. Indeed $U_1=z M z z$ and $U_{i+1}=U_i\,(\lambda y.U_i)\,(\lambda y.U_i)$. Thus each step uses at most three copies plus a constant. This settles four sources, also allowing unused outer lambdas.

For $Q=\lambda x y.x(x M)x y$ the same phenomenon occurs at a much larger count. We have $Q C_n=C_{n^{2^{n^2}}}$ for $n\ge2$ by numeral application, with the supplied last argument under its lambda. In particular $Q M=C_{65536}$. The pair $Q Q$ gives $\lambda y.Q(Q M)Q y$, thus $\lambda y.Q^{[b]} y$ with $b=65536^{2^{65536^2}}$. On fresh z the i-th iterate for $i>0$ has form $\lambda y.V_i y$ with $V_1=z(z M)z$ and $V_{i+1}=V_i(V_i M)(\lambda y.V_i y)$. This again triples node count up to a constant. Even $100\cdot4^{b+1}$ nodes suffice for both calculations and $b<a_7$, leaving the bit lengths below $a_{10}$.

Replace the last operand y instead by K and remove its binder. This gives $X x=x(x M)x K$. Here $X M=C_{65536}K$, the operation L that adds $k=65536$ constant binders. Now $X X=X L X K=L(L M)L K X K$. The last four operands remove four of $2k$ ignored binders around M. The answer costs $2(2k-4)+16$ bits.

## Three failures

Put $R x=x(x M)x$. The analogous calculation gives $R R\to^* C_b R$ with b as above. Supplying the constant $K R$ forces iteration starting from $R(K R)$. This last expression takes head steps back to itself. Further outer iterations force their argument to the head, so the entire demand diverges. The original source includes an outer binder and cannot have a full normal form.

The other two are self-applications of $\lambda x y.J x y$ with $J x=x(x M x)$ or $J x=x M x x$, using the body of J in place. If either normalized then so would $J J$, contrary to [393](393-literal.md). Here is why the implication is legitimate in a β-only problem. A single η-contraction preserves the existence of a β-normalizing path of length at most $l$ for each $l$. Commute that contraction past the next β-step of a normalizing sequence. Disjoint redexes commute. For a contraction in the body or argument of a β-redex, contract the surviving copies on the β-first side. When the η-redex itself is the applied function, both steps give the same result. Inside $\lambda x.f x$ a β-step in f commutes, and a β-step at $f x$ when f is a lambda gives f up to α. Thus the η-first side needs at most one β-step to meet the β-first side after finitely many residual η-steps. Induct on $l$, applying the assertion for $l-1$ repeatedly along that residual list. The base case holds because an η-contraction on a β-normal tree leaves it β-normal. This implication only rejects divergers. No output length is measured after η-contraction.

## Grouping and replay

[The checker](../residual49.py) records short paths by closed head contraction, parallel β-development and size-nonincreasing development. If two paths meet, confluence gives the same full answer or the same failure to normalize. Taking the transitive closure of these equalities groups 63 remaining sources into 58 questions. Every member is retained. The bounded paths need not find every equality.

Run the following from the repository root with [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside it. Reproduce the input by [393](393-literal.md).

~~~sh
python3 -BO residual49.py ../lambweh > /tmp/residual49.tsv
diff -u results/residual49.tsv /tmp/residual49.tsv
~~~

This is a computer-assisted bound using handwritten proofs. The remaining programs can still exceed Melo, and the bound on their count does not cover terms lacking a literal M.
