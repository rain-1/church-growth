# 342. A leaf that can read its third argument

**The useful resource is a number of waiting children.** If the calculation will eventually save k outer applications of the input numeral, we can spend that work on repeating a completely different operator $n^k$ times. Even a small guarantee on k suffices. The construction in [343](343-slots.md) uses it to step down finitary Veblen expressions, and [344](344-growth.md) extracts the necessary trees from an actual 61-bit program.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Take literal Church numerals $C_n=\lambda f x.f^{[n]}x$, full β-normalization without η and $n\ge2$ in this note. Write $M=C_n$, $X_0=M$, $X_{i+1}=H X_i$. All applications associate left. Thus $D M=X_n M M M$ by β. The [termination theorem](340-paths.md) applies to every finite application tree V on these atoms followed by three copies of M.

## What we observe

Write $a[t_1,\ldots,t_s]$ for the tree denoting $t_s(\cdots(t_1 X_a))$. Use the bare label for a leaf. Application appends the operator as the last child of the operand. The root has depth zero. On a tree with only zero labels at depths zero through two, follow last children to the active leaf.

* At zero and depth at least two, erase the leaf and replace its remaining parent by n consecutive copies. At depth one save the outer M application and delete that leaf.
* At a positive label a, let Y be its third ancestor with that ancestor's last child removed. Substitute the chain $(a-1)[(a-1)[Y]]$ for the leaf. The original ancestors stay.
* Stop at the bare root. Restore the saved applications.

Write $\nu(V)$ for the number saved on **$V M M M$** and $\mu(V)$ for the index of the resulting numeral. Restoring M to $C_z$ gives $C_{z^n}$. Hence

$$
\mu(V)=n^{n^{\nu(V)}},\qquad \nu(M)=n^n,\qquad
\nu(V M)=n^{\nu(V)}.
$$

The last formula follows because $\mu(V M)=n^{\mu(V)}$. In particular if a tree V itself normalizes to $C_p$, then $\nu(V)=n^p$. We will distinguish all three numbers p, $\mu(V)$ and $\nu(V)$.

Say $T\succeq U$ if $\nu$ for T is at least that for U in every one-hole application context on the atoms, including the empty context. β-convertibility suffices since the index determines the count. We can also prune child subtrees and lower labels in any context. All surviving edges and sibling order must be retained.

Here is the proof. Embedding by those edits survives application. On the saturated observations induct on the remaining trace of the larger tree. If its active leaf is unmatched, take one move there. At a repetition retain a matched copy if one is needed. If matched, the leaf is also active in the smaller tree. Two zeros do the same move, with equal saved increments. Two positives give ordered pairs of new labels and ordered copies of the trimmed ancestors. A positive matched to a smaller zero still embeds that zero after expanding on the larger side alone. These cases prove the claim, including termination at a bare root on the smaller side.

## Correction to the count in note 316

The correct statement is

$$
\boxed{\nu(M V)\ge \nu(V)+1.}
$$

The former equality in [316](316-projection.md) fails already at $n=2,V=M$. We have $\nu(M)=4$ and $\nu(M M)=16$, whereas the purported equality would give 5. The extra application is inside the three observing arguments. It need not become an outer application immediately.

**One extra zero lemma.** Insert a single extra zero leaf anywhere among the children of a saturated tree. Its number of saved outer applications increases by at least one.

Follow the smaller active trace with the extra leaf distinguished. At a matched move retain the distinguished leaf. If its parent is repeated, keep the mark on one copy and erase the extra leaves from the others. If a positive move copies a subtree containing the mark, discard the new mark in the copy and keep the original. These prunings only decrease the larger observation by the embedding argument. Matched outer applications score equally.

When the extra leaf itself is active at depth at least two, it makes n copies of the residual parent. One restores the smaller tree's parent. Lower a second to a bare zero and delete the rest. We again have precisely the smaller tree with one extra zero, now one edge nearer the root. This uses $n\ge2$. At depth one the extra leaf scores one more saved application and leaves the smaller tree. There are finitely many matched moves, and between matches each such promotion decreases depth. Even if the smaller tree finishes first the extra leaf still scores. This proves the lemma.

Apply it at the root of V inside the observation. The proof also works for the longer chains of [316](316-projection.md), since a positive move still keeps the original subtree. That note uses only the lower bound in realizing successor.

Every T embeds M. Thus $\nu(T V)\ge\nu(V)+1$. A tree Y with s immediate children therefore satisfies

$$\nu(Y)\ \ge\ n^n+s.$$

This last estimate uses only the children already present, whatever their eventual values.

## The one-mark projection

**Theorem.** For arbitrary V, A and B in this algebra,

$$
V M M A\succeq M^{[\nu(V)]} A,\qquad
V M M A B\succeq A^{[n^{\nu(V)}]} B .
$$

Here $M^{[k]} A$ means $M(M(\cdots(M A)))$. This version of the [two-layer projection](316-projection.md#a-projection-with-an-arbitrary-operator) marks just the root.

Replay the calculation of $V M M M$ replacing the root M by A. The original children of A precede all appended children. While there is an appended child, the active path is unchanged.

1. An ordinary zero repetition is unchanged. The marked root is never the repeated parent.
2. A positive move may take its trimmed copy from the root. Inside that copy alone, prune the inserted A to M, retaining all appended children. This restores the original copied tree. The marked root stays where it was.
3. At a saved outer zero, keep the outside application of M and continue the replay inside its operand. This is legitimate in the contextual order.

At termination the operand is A. The number of outside applications proves the first inequality. For the second, apply both sides to B and use $(M^{[k]} A) B =_\beta A^{[n^k]} B$. This follows by induction from Church iteration. No η is needed.

## Spending the count

At any active positive leaf with three arguments we may first lower the label to 1. Then

$$
X_1 A B Y=Y M M A B Y
\succeq (A^{[q]}B)Y,\qquad q=n^{\nu(Y)}.
$$

In the tree this deletes the leaf and makes q copies of its residual parent A. The third residual ancestor Y is untouched. Pruning keeps any positive number of copies up to q. We call this derived move a **fan**. It is an inequality in every application context. The larger and smaller terms need not visit the same intermediate states.

For $n\ge4$ and $2\le x\le\nu(Y)$ a fan can always keep $2x+4$ copies, since $4^x\ge 2x+4$. In particular it works if Y already has x earlier children. This is how a request for x copies can be passed **down** a tree. Leave x siblings waiting while you visit the last one. They pay for the next request.

As a small exact test take $n=2,Y=M$. The left side reduces with A and B rigid to $(A^{[16]}B) M$. The raw zero rule would only have afforded two copies.

## Reproduction and limits

~~~sh
python3 -m unittest test_hydra_veblen.Projection
~~~

[Projection checker](../hydra_projection.py) · [Tests](../test_hydra_veblen.py)

The tests count the small traces and β-normalize the rigid-argument checks. The checker uses the fan theorem as a lemma and checks its budget, using the weaker maximum of the two lower bounds for the clock. The general argument is handwritten. Neither the number of projected moves nor the saved count is the normal-order β step count.
