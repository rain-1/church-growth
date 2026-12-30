# 546. The forbidden siblings are reachable

[Lean proof](../Church/Fold546.lean) · [The depth bound](540-context.md) · [Why a taller leaf must come last](545-last.md) · [The four-frame restart](544-restart.md)

**Yes, one can cross the physical label bound.** Both reverse equations together make a much stronger calculus than either of the restricted systems studied so far. The previously hypothetical group of $n$ high siblings at depth seven is reachable from the literal starting tree. One more fold gives a high **internal** node at depth seven. We can even retain positive labels on the path down to that node.

There is a price. Unrestricted reachability between terminating trees turns out to be exactly comparison of their numerical save counts. One can translate a proof of either statement into a proof of the other. The useful new small proof rule deletes one argument from a fully observed call. It does not need to compute either count.

## Program and convention

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply the Church numeral $M=C_n$ separately and fully β-normalize without η. Write $H$ for the inner abstraction, $X_0=M$, $X_{j+1}=H X_j$, and

$$
O(A)=A\,M\,M\,M.
$$

At base $n\ge 2$ the [initial computation](355-lean.md) of $P\,M$ is $O(X_n)$. Here $X^{[r]}Y$ means $r$ applications of $X$ to $Y$. An application $F\,A$ appends $F$ as the final child of $A$ in the tree. The operator is one edge deeper and the operand stays at its current depth. Write $s(T)$ for the save count when the raw two-copy computation on $T$ terminates and $\nu(A)=s(O(A))$. All observations terminate by [the reserve proof](356-reserves.md). The full normal form of a tree with $k$ saves has Church index $n^{n^k}$.

## A complete comparison calculus

Allow the following edits in **both** application positions, nested arbitrarily.

1. Delete a child or lower a label.
2. Apply either of the two equations in either direction.

$$
M\,A\,B =_\beta A^{[n]}B,\qquad
X_{j+1}\,A\,B\,Y =_\beta Y\,X_j\,X_j\,A\,B\,Y.
$$

The repetition uses exactly the base $n$ and the two copies of $Y$ must be identical. Only the equations may be reversed. Write $T\leadsto U$ for a finite sequence of these edits. This is `Mix` in [the proof](../Church/Fold546.lean). A `Fire` derivation only uses the equations from left to right. A `Basic` derivation also permits deletion and lowering.

**Theorem** (`comparison`). If $T$ and $U$ have finite runs, then

$$
\boxed{T\leadsto U \quad\Longleftrightarrow\quad s(T)\ge s(U).}
$$

**Sufficiency.** If $s(T)=k$, there is a derivation using only forward equations

$$
T \longrightarrow M^{[k]}M.
$$

Here the right side is a stack of $k$ unary applications of $M$ to $M$. This is an induction on the run. Positive and zero contractions are the two equations. A save is the case $M\,A$. Keep the outer $M$ in place while reducing its argument $A$. This last detail lets the derivation run **backwards** as well. If $s(U)=l\le k$, delete $k-l$ zeros from the result and reverse the derivation for $U$. In particular the mixed proof always has a version consisting of a forward computation, deletion of zeros, and a single backwards computation.

**Necessity.** We need to compare intermediate trees even if we only know that the endpoints have runs. Observe each intermediate tree with three additional $M$ arguments. The resulting runs all exist. A forward projection cannot increase the observed count by [the projection theorem](../Church/Transport.lean). Each reversed equation preserves the observed count exactly, by [parallel contraction](../Church/Parallel.lean) in the forward direction and uniqueness of the run count. Hence $\nu(T)\ge\nu(U)$. For a tree with its own run, [the saved-count equations](../Church/Evaluation.lean) give

$$
s(T\,M)=n^{s(T)},\qquad
\nu(T)=n^{n^{n^{s(T)}}}.
$$

Strict increase of this tower gives $s(T)\ge s(U)$.

The equality case also gives a two-way conversion theorem. Equal counts require no deletion in the construction. They give a conversion between the two raw terms by the displayed equations alone.

## A short way to erase an argument

A direct use of completeness could require the full normalization of both trees. Instead we can prove once and reuse the following rule (`skip`), valid for **arbitrary** $A,B$.

$$
O(A\,B)\leadsto O(A).
$$

First lower $B$ to $M$ by deleting its children and lowering its root. We have

$$
O(A\,M)=(O(A))\,M,\qquad
s((O(A))\,M)=n^{\nu(A)}>\nu(A).
$$

Apply completeness. A proof checker can now use `skip` as one derived step without replaying the potentially enormous path through the zero stacks. The three observation arguments matter. In particular the rule gives no way to excise an arbitrary interior node on a path of positive labels.

## Moving a subtree across four positions

Fix a height $h=j+4$ with $j\ge1$. The argument $A$ can include any earlier children or waiting subtrees. Put

$$
W_j(A)=A\,X_j\,X_j\,X_{j+1}\,X_{j+2}.
$$

The first two positive moves below each discard just the copied $M$ at the head. The last move retains the complete third operand.

$$
\begin{aligned}
O(X_{j+3}\,A)
&\leadsto O(X_{j+2}\,X_{j+2}\,A)\\
&\leadsto O(X_{j+1}\,X_{j+1}\,X_{j+2}\,A)\\
&\leadsto O(A\,X_j\,X_j\,X_{j+1}\,X_{j+2}\,A)\\
&\leadsto O(W_j(A)).
\end{aligned}
$$

The last step is precisely `skip`. In the first line the root of $A$ is at depth three. In the last line it sits at depth seven, **four** places deeper. Without the last step the active copy would sit five places deeper and the original $A$ would remain at depth three.

The source itself gives plenty of choices for $A$. One positive move and one zero move give

$$
O(X_h)\longrightarrow O(X_{h-1}^{[n]}X_{h-1}).
$$

Take $A=X_{h-1}^{[n-1]}X_{h-1}$. The theorem `high` gives this reachable configuration at $h=n\ge5$.

| Depth | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---|
| Label | $n-2$ | $n-3$ | $n-4$ | $n-4$ | **$n-1$** | $n-1$ on each of $n-1$ children |

The internal cap from [540](540-context.md) is $n-4$ at depth seven. The transferred subtree exceeds that cap by three.

### An arbitrary displacement

Keep the original $A$ in the result of the third positive move and replace it and the four preceding arguments by $M$. We get $O(A)$ applied to five extra arguments $M$. Repeating this construction with $s$ consecutive operators $X_i$, for $i\ge3$, gives $O(A)$ applied to $5s$ extra arguments. Each extra application raises $n$ to the previous save count. We can keep any $d\le5s$ of them by completeness.

In particular, for all $5r+d\le5n$, the theorem `relocate` projects $O(X_{i+1})$ onto a tree with a node of label $i$ at depth $3+d$, carrying $r$ children of label $i$. All ancestors in this version are zeros. At a four-place displacement the stronger `high` construction keeps positive ancestors.

## The exact counterexample to the depth guard

Start at $h=n\ge5$. Use the four-position transfer at $r=1$ with zero ancestors. Lower the remaining child to $M$ and lower its parent to $X_{n-3}$. Thus the active tree is $O(M\,X_{n-3})$ with four additional arguments $M$.

Fire the leading $M$. There are now $n$ siblings $X_{n-3}$ under a zero at depth six. This is exactly the local configuration of [540](540-context.md#what-would-break-it). It satisfies the internal and leaf bounds. Group the siblings using the reverse numeral equation. Their parent now has a single child $X_{n-3}$ with an attached zero. That child is internal at depth seven, so the bound fails.

The theorem `escape` verifies reachability, the good intermediate configuration, the exact fold and the violation. [545](545-last.md) proves that a restricted mixture of the equations cannot do this. Here both reverse directions are unrestricted. Consequently a path through these folds must use the previously exceptional kind of fold somewhere. The completeness proof avoids enumerating that path.

## What this buys for the ordinal problem

The earlier obstruction was real for its stated edit rules. It cannot serve as a general impossibility proof once exact folding is allowed in both directions. The positive bridge still has **two positions at $n-4$**, now at depths five and six. Lifting a specified position and producing a long uninterrupted chain of high frames are different tasks. A useful next test is to encode a frame that can operate on either side of that shifted pair. We have no proof yet of a same-input win over the Buchholz diagonal.

~~~sh
lake build Church.Fold546
lake env leanchecker Church.Fold546
bash replay-lean.sh
~~~

The [Lean module](../Church/Fold546.lean) proves the statements for every indicated input. It uses no numerical simulation of a giant run.
