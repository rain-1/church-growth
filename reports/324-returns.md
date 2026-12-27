# 324. What a child returns to its parent

Can we still use the [four frames of note 323](323-frames.md) when a zero leaves several copies of its parent? Yes. The first step is to stop the call one move earlier.

**Result.** There is an exact four-frame recurrence with an ordered tree as its return value. A multiset of multisets proves termination for **every height** with arbitrary positive copy counts in three of the five depth classes and one copy in each of the other two, in the arrangement below. We can let a parent that already has waiting children be copied arbitrarily many times. [Note 325](325-boundary.md) reaches four classes at height five, and [note 326](326-wave.md) computes a large return in the original five-class calculation.

## Which terms?

Use full β-normalization without η and $C_n=\lambda f x.f^{[n]}x$ for $n>0$. Give a node at depth d phase $d-3\bmod 5$. Fix five positive numerical indices $n_0,\ldots,n_4$. Subscripts on phases wrap modulo five. Define

$$
X_{r,0}=C_{n_r},\qquad
X_{r,h+1}=\lambda a b y.\ y\,X_{r+1,h}\,X_{r,h}\,a\,b\,y.
$$

We study $X_{0,h}\,C_{n_4}\,C_{n_3}\,C_{n_2}$. The theorem also permits different positive numeral indices in the allowed classes at individual occurrences. With $h=n$ and all five indices n this is the positive-input calculation for the 61-bit program

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

**Three-class theorem.** When $n_1=n_4=1$, the displayed application returns a positive literal numeral for all heights h. The same holds after rotating the two required unit positions together. For example $(7,1,3,8,1)$ works at height 50 or any other height. This is a restriction on the seeds of the family. D at input five uses $(5,5,5,5,5)$.

In the tree for an application append the operator as last child of the operand. Write $T[U]$ for this operation. A raw atom carries its height as label. At a positive rightmost leaf b the rule puts two atoms $L=b-1$ over a copy of the third ancestor without its active child. The copy moves five levels, so the interpretation of every copied label is unchanged. At a zero leaf repeat the residual parent the number of times specified by the zero's index. Directly below the root, save the outer numeral and remove the leaf. The [tree calculation](319-phase.md) gives these rules by β reduction and explains the numerical readout.

## The exact return

Follow the rightmost path. A frame is a node together with all its **earlier** children, leaving off the child on that path. In

$$
R_r(W,X,Y\,|\,T)
$$

the target T has phase r. The input tree at these positions is $W[X[Y[T]]]$. Stop at the first instant the target is a zero leaf, **before** consuming it. Return the new parent. More exactly the final configuration has the form $W[X[Y'[0]]]$. We count any earlier copies of the target as part of $Y'$. The older frames W and X are unchanged, and $Y'$ extends Y on the right. Only moves strictly below the target can change these frames before the return, and the highest affected position is Y. A positive move at the target reads W and leaves it in place.

Write $E_s(P,U)$ for P with $n_s-1$ additional copies of U appended. The final copy is still the target. For a zero target return Y immediately. For a target with last child U,

$$
\begin{aligned}
V &= R_{r+1}(X,Y,T\,|\,U),\\
R_r(W,X,Y\,|\,T[U]) &= R_r(W,X,E_{r+1}(Y,V)\,|\,V).
\end{aligned}
$$

There is one zero move between the two calls. For a positive atom b,

$$
\begin{aligned}
A &= R_{r+2}(Y,L,L\,|\,W),\\
B &= R_{r+1}(X,Y,E_{r+2}(L,A)\,|\,A),\\
R_r(W,X,Y\,|\,b) &= R_r(W,X,E_{r+1}(Y,B)\,|\,B).
\end{aligned}
$$

One positive move creates $L[L[W]]$. The three calls process the copy, the inner L, and the outer L. There is one zero move between successive calls. So the extra cost is three raw moves. These are exact partial recurrences. Each step into a child descends a finite tree, and the calls that rebuild a target follow an actual move. Consequently a finite derivation gives the genuine first return, and any finite first return can be decomposed this way.

For example, with all indices five, start at four bare frames $0,0,0,1$. Seven moves later the last frame is a zero. The parent now has twenty earlier children. They are four copies each of a zero with 4, 3, 2, 1 and 0 zero children, in that order. One scalar count would lose the different residuals.

## Why these three classes fit

A zero of phase $p+2$ adds earlier children to a frame of phase p. If $n_1=n_4=1$, earlier children can therefore be stored only at phases 0, 1 and 3. The possible waiting families have the following shapes.

| Parent phase | Waiting children |
|---:|---|
| 0 | Phase 1 trees with lists of phase 2 atoms |
| 1 | Phase 2 atoms |
| 2 | None |
| 3 | Phase 4 atoms |
| 4 | None |

The initial unary path satisfies the table. New chain atoms start bare, copied earlier children keep their phases, and only the permitted positions acquire children. Joining frames along the active path is separate from this condition.

Order finite multisets by replacing one element with any finite collection of strictly smaller elements, including the empty collection. Equivalently for a totally ordered base compare descending lists lexicographically with a proper prefix smaller. This is well founded over any well order. For instance map a descending list of ordinals to the sum of the corresponding powers of $\omega$. Use the construction twice.

A phase 1 tree with root a and children of labels $f_i$ has token $\{a,f_1,\ldots,f_m\}$. An atom has token $\{a\}$. The inner elements are ordinary natural numbers. The outer measure is a multiset of these tokens.

**Return claim.** At phases 1, 2 and 4 every child added to Y has token strictly smaller than the initial target's token. At phases 0 and 3 the parent cannot acquire anything. In particular a returned family can be enormous and still be smaller than the consumed target.

**Charged calls.** First set aside targets at phase 0 or 3 with waiting children. For all other calls form the outer measure from W, X, Y and T.

* At phase 0 or 3 count the root as a singleton and each waiting child separately by its token.
* Group each phase 1 frame with its waiting children and, if present in the four positions, its next phase 2 frame. Any phase 2 at the left edge stands alone. Phase 4 always stands alone.
* There is one discount. For a phase 2 target b with a **bare** phase 1 parent y and $y<b$, use just $\{b\}$ for the pair. Otherwise use the full pair token.

The discount deals with a high copied atom W arriving under a fresh low parent. Without it, moving a high singleton w into the pair $\{L,w\}$ could increase the measure.

**Dispatching the set-aside targets.** For a phase 0 or 3 target with a last child, process the last child by the child equation. The parent of the target stays fixed. The return claim for the child replaces its token in the waiting list by a finite collection of strictly smaller tokens. Thus the list decreases at every iteration. Finish with the bare root. When such a call occurs inside a charged call, we must bound each child call and the final bare call by the **original caller's** measure. The comparisons below do this. For a top-level dispatch we can already use the result for all charged calls once that induction is complete.

## Checking the induction

Induct on the charged measure, proving existence and the return claim together. A zero leaf is immediate. The only charged target with children is phase 1. Calling its last child keeps its group together, possibly discounting it, and drops the oldest frame. Returning replaces that child by smaller labels. Thus the residual phase 1 token has decreased. Repeating the residual in the phase 0 parent substitutes finitely many smaller tokens for one. The next call is smaller, and its own additions are smaller still.

Here is the complete positive case, with $l=b-1$. Use the A, B and final calls in the displayed equations. A bare label b pays for any number of tokens made entirely of labels at most l. Deleting a member from a group makes a smaller token, even when the deleted member is zero.

**Phase 0.** W is a phase 2 atom w. A calls it under two low atoms with the old Y retained. If $w>l$ the discount keeps its token unchanged. Otherwise the new pair is paid for by b. A returns a phase 1 tree with root l and children strictly below w. Its token is strictly below $\{\max(w,b)\}$. The B call drops W and b, paying for the new low root and all copies of A. B returns a phase 0 root l with the waiting copies of A and smaller phase 1 tokens. During final dispatch each child call sees X and Y, the low root, and a decreasing family paid for by the same maximum. The final bare call restores W and replaces b by l. No additions reach Y.

**Phase 1.** W is at phase 3. Dispatching it in A keeps its root and waiting atoms, with the selected child now separate, while two low atoms replace b and older frames drop out. Each returned child family decreases. In the bare call the old Y and the root of W remain, with two low atoms. A returns the bare phase 2 atom l. In B the phase 1 parent and its repeated phase 2 children form one token of low labels. The final call keeps the old W, X and Y, replacing b with copies of this smaller phase 1 token. Its returns also satisfy the claim.

**Phase 2.** W is at phase 4. In A the old parent Y has l in the position of b. A second low atom appears and W is retained. The changed group is smaller and pays also for the extra low token. In the discounted case Y was bare with label below b, so all of that group is below b. A returns a phase 3 root l with atoms strictly below w. During B dispatch the atom w has dropped out and pays for all those atoms. The changed group pays for the low root. B returns the bare phase 2 atom l. In the final call the group containing b replaces it by copies of l. This decreases even if the discount disappears. Every addition is below b.

**Phase 3.** W is at phase 0. In A dispatch its children are counted separately, one becoming the target, and their multiset decreases. The two low atoms cost less than b. In the bare call Y is now detached from the old pair with X, which only decreases its cost. A returns the bare phase 4 atom l. B has the old pair X,Y with a phase 3 root and phase 4 copies all labelled l. The final dispatch has the same bound, and the final bare call replaces b by l. No additions reach Y.

**Phase 4.** W and X formed a pair. A calls W after removing X from its group and dropping it from the window. Y stays and b pays for two low atoms. A returns a phase 0 root l with phase 1 tokens strictly below the trimmed W. B dispatch can keep all those tokens and the detached X, since each costs strictly less than the original pair. Y stays and b pays for the low atoms. B returns the bare phase 4 atom l. The final call replaces b by copies of l and every addition is smaller.

This proves all charged calls terminate. The dispatch argument now gives all calls.

## Returning to the source

Start with the three zero frames and the atom of height h. On return, consume the zero and continue with the residual parent as the next target, keeping all its other copies among the earlier siblings. Repeat up to the root. Short contexts can be padded on the left by bare zeros. Saturation prevents a positive move from reading a dummy. At depth one save the outer application and use multiplicity one, which was always permitted. No uniform bound on the positive multiplicities was used. This proves the theorem.

The [machine](../hydra_frames.py) checks strict descent on recursive calls and the actual lists returned by them. It can also run the exact recurrence with no ranking enabled. The latter is a bounded experiment. The [tests](../test_hydra_frames.py) compare the returned trees and costs to ordinary reductions. The script limit is independent of the mathematical proof.

~~~sh
python3 hydra_frames.py
python3 -m unittest test_hydra_frames
~~~
