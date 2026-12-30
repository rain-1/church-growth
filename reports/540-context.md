# 540. A taller leaf and the cost of moving a copy

[Lean proof](../Church/Context540.lean) · [The staircase](353-stairs.md) · [The old depth bound](354-launch.md#why-these-particular-labels) · [Same-input target](537-gap.md)

Use full β-normalization without η, with the Church numeral $M=C_n$ supplied separately. Put

$$
H=\lambda g a b y.y\,g\,g\,a\,b\,y,\qquad P=\lambda m.m\,H\,m\,m\,m\,m,
\qquad X_0=M,\quad X_{j+1}=H X_j .
$$

At $n\ge5$ the 61-bit program starts the tree computation at $X_n M M M$. We also consider $X_h M M M$ for independent $h\ge5$ and $n\ge2$. The [projection order](342-projection.md) permits pruning and lowering labels to give lower bounds on the terminating answer. Write $p(n)$ for the literal output index at positive inputs. The open question concerns $p(n)$ versus $F_{B_n}(n)$ with [the project's Buchholz sequences](352-branches.md).

**A reversible identity breaks the old depth bound.** The new label can be used as a leaf. It cannot be used as an internal node under the edits below. There is also a separate restriction on attempts to skip the low positions while copying a context. Even if a copy can jump two positions, the two new links produced by each move impose a cost on successive traversals.

## A concrete new projection

Draw an application as the operator appended as the last child of the operand. The root has depth zero. For $i=h-4$, first make the following unary path, listing the labels at depths three through nine.

~~~text
depth          3   4   5   6   7   8   9
ordinary       i   i   i   i   i   i   i
after folding  i   i   i   i  i+1
~~~

[The launch](354-launch.md#a-long-path-with-a-high-minimum-label) with two waiting branches gives eleven consecutive labels $i$ starting at depth three. Retain the first seven. All fans in this prefix are paid for even at base two. Now apply the positive expansion rule **backwards**.

$$
Y\,X_i\,X_i\,A\,B\,Y =_\beta X_{i+1}\,A\,B\,Y.
$$

Take $Y=A=B=X_i$. The two copies of $Y$ agree exactly. Apply both sides to another $X_i$ and then to $M,M,M$. The result has a leaf of label $h-3$ at depth seven, where the [forward calculus](../Church/Raw.lean) permits only $h-4$. The proof terms `witness` and `separation` check both claims. The equality is literal β-convertibility, so this is a genuine new syntactic projection. The numeral obtained from the seven-node path is unchanged.

## What survives arbitrary positive folds

Allow the following edits in **any** application context.

* Lower an atomic label or erase a child subtree.
* Fire a zero or use a fan. For the structural bound we even permit the replacement $X_j A B\to A^{[k]}B$ at any $j,k$. The extra replacements need not preserve a numerical lower bound.
* Use the positive equation in either direction, always requiring identical copies of $Y$ when folding.

For $d<3$ put $c_d=t_d=0$. Otherwise put

$$
c_d=h-((d-3)\bmod 5),\qquad
t_d=1+\min(c_d,c_{d+1}).
$$

**Theorem.** Every internal node at depth $d$ has label at most $c_d$. Every leaf has label at most $t_d$.

| Phase $(d-3)\bmod5$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Internal bound | $h$ | $h-1$ | $h-2$ | $h-3$ | $h-4$ |
| Leaf bound | $h$ | $h-1$ | $h-2$ | $h-3$ | $h-3$ |

**Proof.** Since $c_d\le t_d$, deleting children can make a node into a leaf safely. Repetition duplicates the residual parent at the same depth. Expansion of a leaf $j+1$ at $d$ gives two internal links $j$ at $d,d+1$. The leaf bound pays for both. The copied third ancestor and its retained subtrees move down five edges, which preserves the phase or moves out of the three zero positions. Conversely the two occurrences of $X_j$ on the left of the fold are **both internal**, since the higher one has the lower one as a child and the latter has $Y$ as a child. The two internal bounds imply $j+1\le t_d$. The resulting $X_{j+1}$ is bare. Any surrounding application can append a child at the root of the redex or put the redex in an operator position. Neither operation appends one at the new leaf three edges inside the redex.

The Lean predicate `Good` includes a flag for a root already carrying another child in the surrounding context. This lets `Edit.preserve` handle all contexts. `limit` proves the invariant, and `move` embeds the forward edits.

## What would break it

The other reversible equation is $A^{[n]}B =_\beta M A B$. The right side attaches a new zero child to $A$. For $n>0$ the invariant survives **exactly when** the root of $A$ fits the internal cap (`guard_zero`). Thus even this fold is harmless if $A$ already has children. A bare leaf over the cap is the only exception.

For instance, take $B$ a zero at depth six with $n$ children all equal to $A=X_{h-3}$. They fit the leaf bound at seven. Grouping them with the reverse zero equation violates the internal bound there (`reverse_zero`). This counterexample is to local preservation. It gives no reachability result for $n$ such siblings at one parent. Producing those siblings would be a concrete way to escape the invariant.

## Why jumping one extra position can still fail

During a [copying round](353-stairs.md#one-round) each positive mark produces two adjacent links of strictly smaller label. A second traversal using similar marks could try to jump over a low link. The following abstraction isolates a problem with this strategy.

A word records the available mark labels along a path. A sweep from word $u$ to word $v$ chooses a set of positions meeting every adjacent pair of $u$. Each chosen position of label $j$ must give **some adjacent pair** in $v$ with both labels strictly below $j$. Nothing is required of the remaining entries. The chosen positions need not be visited in order. The produced pairs may overlap. This models traversals that cannot skip two consecutive positions and retain both decrement links in the next path. It permits arbitrary extra marks and variable spacing.

**Theorem.** Suppose the first word spans at least six consecutive depths starting at depth at least three, with each mark bounded by the leaf bound at its depth. If $k$ sweeps result in a word with all labels positive, then $k\le h-4$.

**Proof.** Among any six such sites there is a consecutive phase-three and phase-four pair. Both labels are at most $h-3$, even with reverse positive edits. If two adjacent entries are at most $q$, at least one must be chosen. Its two new links have labels at most $q-1$. Follow this pair through the successive words. The final positivity requirement gives $1\le h-3-k$. See `Sweep.pair`, `Cascade.debit` and `bound`.

For example, the theorem prevents a design that would represent $h-1$ successive index decrements by that many full sweeps. It does **not** show that arbitrary Buchholz simulations need this many sweeps. A design could discard one of the new links, skip an entire pair, replenish marks from elsewhere or store the relevant data off the path. Whether the real hydra beats the diagonal at equal input remains open.

[Follow-up in 545](545-last.md) rules out two such siblings in the system above and isolates the exceptional case after mixing the two kinds of folds.

## Reproduce

~~~sh
lake build Church.Context540
lake env leanchecker Church.Context540
~~~

Lean checks the projection witness as a finite sequence of budgeted forward edits followed by a structurally admissible reverse edit, the strict syntactic separation, the internal and leaf bounds, the reverse-zero test and the abstract sweep theorem. The connection of the positive equation to β-convertibility follows by unfolding $H$. No enumeration or hydra evaluation is needed.
