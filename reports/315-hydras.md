# 315. A hydra certificate for the 68-bit program

After the [47-bit term](314-cut.md), add one argument and a third copy. This is the operator in [Tromp's BO.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam).

~~~text
H g a b y = y g g g a b y
E m       = m H m m m m
S m       = (m m) H m m m m

68 00010101010110000000000101010101011011110111101111011101101010101010
72 000101010101011010000000000101010101011011110111101111011101101010101010
~~~

Use the literal input $M=C_n=\lambda f x.f^{[n]}x$, full β-normalization without η and the index of a literal numeral as score. E returns I at zero, then a numeral on every positive input. S returns a numeral on **every** input, including zero. [Note 316](316-projection.md) proves lower bounds. The Buchholz growth label in the source is a separate question.

The [Lambda Calculus Hydra Proof linked in BO.lam](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/edit?tab=t.0) gives the tree approach, a three-layer maximum and a modified game for E. Here we give a direct termination proof for the modified game by adapting the special-move induction of [Nivasch and Shiboli, §2](https://arxiv.org/pdf/2612.29269#page=5). We extend the simulation to arbitrary arity, and compile each contraction into a replayable certificate. The proof below needs no assumed comparison with a particular ordinal notation.

## The family

Fix $d\ge1$ and $c\ge d$. Set $X_0=M$ and $X_{i+1}=H_{d,c}X_i$, where

$$
H_{d,c}\ g\ a_{d-1}\cdots a_1\ y
= y\,\underbrace{g\,\ldots\,g}_{c}\,a_{d-1}\cdots a_1\,y.
$$

**Theorem.** For $n\ge1$, every application tree W over these operators, followed by d copies of M, normalizes to a literal numeral. More generally the bottom d layers of the tree defined below need only consist of positive Church numerals, possibly different. The operators themselves may start at any positive numeral. The test for E takes $d=c=3$, $W=X_n$. For S it takes $W=X_{n^n}$. With $Z=C_0$, the zero results reduce to four Z's applied leftwards for E and seven for S, giving I and Z respectively.

## Reading β reductions as a tree

An atom is a single node labelled i for $X_i$. Represent $U V$ by appending the tree of U as the **last child of the root of V**. Thus a node with children $u_1,\ldots,u_k$ reads $u_k(\cdots(u_1 X_i))$. The rightmost leaf is the head. Call a tree saturated if all nodes at distances $0,\ldots,d-1$ from the root have label zero. An occurrence of zero remembers the index of the numeral it represents.

* A zero head at depth at least two consumes the parent and grandparent operands. Delete that leaf and replace the residual parent subtree by n adjacent copies, using the index at the leaf. This is $C_n B A=B^{[n]}A$.
* A zero head directly under the root is an outer numeral application. Set it aside and continue on the remainder. For a terminal root of index m, restoring a saved application of $C_n$ sends m to $m^n$, by β for positive m and n.
* A head of label $b>0$ has at least d ancestors. Let w be the ancestor at distance d. Let W be the subtree at w with the last child removed. **Replace only the head** with c unary nodes labelled $b-1$ above a copy of W. This inserts $W X_{b-1}\ldots X_{b-1}$ in the head position and leaves all d arguments in place, precisely the equation for $X_b$.

All moves preserve saturation. Until only the root remains one move always applies. Thus termination suffices. When all zero labels have the same index n, setting aside k heads gives the exact answer $n^{n^k}$.

## A terminating game with extra moves

Use a finite forest with natural labels. Allow the following moves anywhere.

1. Delete a subtree, or strictly lower a label.
2. When a node a has a single child b with $b\ge a$ in label, erase the child and give all its children to a.
3. Remove a zero leaf and repeat its residual parent any positive finite number of times in total. A zero root simply disappears.
4. For a positive leaf of label b find its nearest ancestor v with label below b. Take a copy of the subtree at v, change its root label to $b-1$, and make a hole at the chosen leaf. Call the resulting context C. Replace the original leaf by $C^{[k]}(0)$ for any positive k, starting with a zero leaf.

We need the nested form of move 4 and the unary contraction in move 2. Here is why the extra choices are harmless.

For the proof only, allow a **special move** at a positive leaf b with no lower ancestor. It replaces that leaf by any terminating single tree with root label below b. This definition is well founded. Define termination for forests with root labels at most m in order of m. Every special move in such a forest uses $b\le m$ and can use the definition at $b-1$. Root labels never increase. These definitions therefore agree when the bound is raised. A terminating forest admits no infinite sequence of moves, including special moves.

A forest terminates exactly when its components do. Each move belongs to one component and all resulting copies retain that component's origin. In an infinite play one original component must account for infinitely many moves.

**Root lemma.** Attaching a new root of any label a below a terminating forest F preserves termination.

Induct along the well-founded successor relation from F, with the claim simultaneous in a. We check every possible first move on the rooted forest.

* Lowering the new root is handled by a subsidiary induction on a. Deleting the entire tree ends the game. If F is empty, the only other possibility is a special move to a terminating tree.
* Contracting at the new root means F consists of one tree with root $b\ge a$. The result is F itself with that root lowered to a if necessary, hence terminating.
* Removing a zero root of F gives finitely many copies of the new root over a successor of F. Use the induction hypothesis and the component observation.
* All moves wholly in F that are unchanged by attachment give a new root over a successor of F, again covered by induction.
* The remaining case is a leaf b with no lower ancestor in F that now sees $a<b$. It is allowed a special move in F. Replace it there by a zero leaf. The result is a successor, so attaching root $b-1$ gives a terminating tree $C(0)$. This tree is itself now a legal special replacement at the **original** leaf of F. Repeating the argument gives $C^{[k]}(0)$ for any finite k. One last special replacement in F and attachment of a gives exactly the desired outcome.

This proves the lemma. Induction on tree height now proves termination of every forest. In particular we may use the four ordinary moves with arbitrary finite replication.

## Compiling a step

Paint each raw node by the maximum of its own label and all descendants at distance below d, using **raw** labels throughout. The painted root is zero. A zero move is simulated by move 3 except at depth one, where deletion suffices. Removing a zero cannot lower the maximum seen by a surviving node. Duplicating the residual parent preserves every such maximum too.

Consider a positive leaf b. In the painted tree its first $d-1$ ancestors are at least b. The nearest lower ancestor v exists. Write its distance as $d+s$, $s\ge0$. Remember that w is the raw ancestor at distance d. Set $i=b-1$. Our target is the painting of a chain of c copies of i above W, the trimmed subtree at w. From the old tree we can build this target as follows.

1. Make one nested move with $1+\max(0,c-s)$ copies of C.
2. In each copy except the innermost, prune all siblings off the path to the hole. Contract all intermediate nodes into the relabelled root i. Each has label at least b. This leaves one i per such copy.
3. In the innermost copy, prune off-path siblings **only above w**. If $s>c$, contract $s-c$ intermediate nodes into i at the top. At w retain exactly W by removing the child towards the original head. When $s=0$, w is the relabelled root itself.
4. Lower labels to their target values.

The count of chain nodes is $\max(0,c-s)+\min(c,s)=c$. We check the last step carefully. Number these nodes from the bottom with p starting at one immediately above W. Its desired label is i or the maximum of i with the raw labels of W visible at distance below d. At $p\ge d$ this is just i. At $p\ge s$ it is also i, because the old v saw all the relevant labels of W and was below b. For $p<s$ the surviving node originally stood p steps above w, saw every relevant label and had paint at least b. The paint at w can only have decreased by pruning, and when $s=0$ its old value was at most i. Finally no ancestor of the old head needs an increase, since $c\ge d$ keeps all of W outside its window. This proves that lowering suffices throughout.

Each raw reduction therefore has a **nonempty** simulation in the terminating game. Together with the readout rule this proves the theorem.

The restriction on c matters to this simulation. At $d=3,c=2$, put a leaf of label 1 three edges above a node of raw label 2, itself at depth three under three zeros. The replacement is $0(0(2))$ in unary tree notation. Its new root has paint 2, although the head it replaced had label 1. The certificate above would require an increase there. This is a failure of this proof, with no inference of divergence.

## Replay

~~~sh
python3 hydra_stack.py
python3 -m unittest test_hydra_programs
~~~

[The checker](../hydra_stack.py) generates legal moves and replays them from the initial painting against an independently computed raw step. The audit varies d from one to five, the allowed surplus copies, off-path branches and all four cases $s=0$, $0<s<c$, $s=c$, $s>c$. It includes 2,000 trees. The finite checks exercise the compiler. The unbounded termination argument is handwritten. Neither arbitrary β reduction sequences inside unused arguments nor a specific ordinal rate follow from this theorem.
