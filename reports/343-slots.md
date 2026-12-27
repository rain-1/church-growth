# 343. A Veblen slot is a row of twos

The problem is to compute a smaller ordinal **inside** a calculation that still needs a copy of the old one. The 61-bit hydra does precisely this. An ordered row of m leaves labelled 2 remembers which argument of a Veblen function we are working on. Firing the last 2 copies the old calculation. The surviving $m-1$ leaves tell the copy where its result belongs.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Use full β-normalization without η. Fix $M=C_n=\lambda f x.f^{[n]}x$, $n\ge4$, $X_0=M$, $X_{i+1}=H X_i$. Use the [all-height termination proof](340-paths.md) and [the observation and contextual inequalities of 342](342-projection.md). In particular $\nu(V)$ counts saved M applications on $V M M M$. Numbers on trees stand for atoms $X_i$, with the operator appended to the operand.

**Theorem.** For every ordinal $\alpha$ below the small Veblen ordinal, the finite code $L(\alpha)$ below uses only labels 1 and 2. For every application tree V and every $2\le x\le\nu(V)$,

$$
\boxed{\nu(L(\alpha)\,V)\ge F_\alpha(x).}
$$

The result holds for every permitted parenthesization of the code. A second version retains an arbitrary prefix of children of the outer root. This lets [344](344-growth.md) cross the small Veblen ordinal itself.

## Which fundamental sequences?

Use exactly [221](221-arity.md#fundamental-sequences-below-sv) and [its notation implementation](../gamma_steps.py). An ordinal is a nonincreasing list of principal summands. A summand is $\varphi(a_k,\ldots,a_1,b)$ with finitely many slots. Leading zero slots are omitted. Slot zero is b. With no other entries this means $\omega^b$. Slot one gives the binary Veblen functions. In general a positive slot m enumerates common fixed points of the diagonals from smaller entries at that slot.

In normal form all arguments are smaller than the value. If a tuple collapses, its value is its last nonzero argument. Normalize before stepping. We use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. All these functions are at least successor for $x\ge2$ by ordinal induction.

Write $a\langle x\rangle$ for predecessor or limit step. Retain the sum prefix and act on the last summand.

1. For a limit b, step b in place.
2. With no nonzero higher slot, $\omega^0=1$ disappears at a predecessor, and $\omega^{c+1}$ becomes x copies of $\omega^c$.
3. Otherwise let m be the **least** positive slot with nonzero entry a. The final argument is now zero or $c+1$. Suppress the fixed higher entries and put

$$
d(t)=\varphi(\ldots,a\langle x\rangle,t,\underbrace{0,\ldots,0}_{m-1}).
$$

If $b=c+1$, start at $s=\varphi(\ldots,a,0,\ldots,0,c)+1$ using the old m-th entry. At $b=0$ start at zero, except that a successor a at slot one starts at 1. The required result is $d^{[x]}(s)$ for successor a and $d(s)$ for limit a.

These are definitions of the particular branches being compared. We will realize each branch exactly at the level of ordinal labels, without assuming pointwise ordering of different rows.

## A grammar on application trees

Write $P[c_1,\ldots,c_k]$ for a node of label P with children in that order. Every code node has root label 1 and a final **spare leaf 1**. The parts before the spare have the following interpretation.

| Node | Children before its spare |
|---|---|
| A list or transparent group | Its items, in summation order |
| A slot m containing a | m bare leaves 2, then the items of a |
| A principal summand | The nonzero higher slots in decreasing position order, then the items of its final argument |

Items are principal summands or groups. A group denotes the sum of its items. Empty groups can be deleted. In particular a summand for 1 is $1[1]$, a list for 1 is $1[1[1],1]$, and a list for zero is $1[1]$. The interpretation belongs to the proof, so these last two uses of the same two-node shape cause no ambiguity.

For example, $\varepsilon_0=\varphi(1,0)$ and $\Gamma_0=\varphi(1,0,0)$ have the following codes.

~~~text
one item     A = 1[1]
slot 1       R = 1[2, A, 1]
slot 2       T = 1[2, 2, A, 1]
epsilon_0        1[1[R, 1], 1]
Gamma_0          1[1[T, 1], 1]
~~~

An absorbed summand can be converted to a group by pruning. If its value equals its final argument, discard its headers. If it equals a higher slot, keep that slot alone and delete its 2 markers. The slot now groups the desired list. This works even if the spelling became redundant during a predecessor operation, for example when $\omega^{\varepsilon_0+1}$ branches into x copies of $\varepsilon_0$. No unproved contraction of an edge is needed.

## Operating on a list

Here are the mechanics used throughout. A **ready** node has its spare. A **spent** node is missing the spare. The result of an internal edit is a ready node followed, **in its child list**, by one additional disposable 1. This can be made into n adjacent copies of the ready node by lowering that extra child to zero and taking the ordinary zero step. With $n\ge4$ we can keep one updated child, lower a second to its parent's spare, and keep a third as that parent's disposable 1. To create a bare 1 from a subtree, delete all children and lower its root if necessary.

Begin with $L(\alpha) V$ and prune the spare of the outer list. The outer node is now spent. Any fixed, protected prefix before its items stays untouched. For a descent to the last item use [the fan](342-projection.md#spending-the-count) on **that item's** spare. This makes $f=2x+4$ copies of the spent item. Work on the last copy, leaving the others in front of it. Discard these old copies on the return trip.

Why are these fans legal? When the list being edited is the outer root, the third residual ancestor of the activated spare is V. Otherwise the list is the last of f copies and the third residual ancestor contains at least x earlier siblings of that list. Both give $\nu\ge x$. This invariant also covers a second fan at the same position after a child has returned. There is one extra use of a fan when entering a slot, checked below. All the ordinary repetitions on the way back use just n.

We now give the recursive edit. Its internal calls concern proper parts of the original finite syntax. The stretches of new tree created in a call are traversed a specified finite number of times.

### Removing a final one

On a spent list ending in 1, the last summand is $1[1]$. Spend its child as zero, obtaining n bare 1s in place of that item. Retain a spare and a disposable. If the last one lies in a group, prune the group's spare, remove its final one recursively, then use its disposable to repeat the group. Retain the updated group if nonempty, restore the enclosing spare and leave a disposable. This procedure needs no fan internally. It applies also to the final argument of a summand, whose headers stay intact, and to the value in a slot, whose 2 markers stay intact.

**Only at an outer successor**, use a fan instead of the last ordinary repetition. This affords the updated list with its spare and x further bare zeros. For a predecessor code T this is exactly $(M^{[x]} T) V =_\beta T^{[n^x]} V$. If there is a protected prefix, it is part of T and is iterated too.

### A limit inside the argument, or an ordinary power

For a transparent last group with limit value, or a last summand with limit final argument, descend by the fan rule, recursively step its contents, then repeat the returned node using its disposable. Restore the parent as described above. Normalize by pruning if necessary.

For $\omega^{c+1}$ descend to the last item, remove the final one from the spent exponent and use a **second fan** on its disposable. Keep x updated items, a spare and a disposable. The x items may be transparent groups if absorption occurred. They still realize exactly $\omega^c x$.

### A positive slot

Let P be the current spent list node. It may also be a slot or the root of a summand whose final argument we are editing. Keep its original prefix. Its last item A is the principal summand to be changed. As before, fan on A's spare. This gives f spent copies of A. Each still has its original headers and argument.

For each of the required x rounds, or just once for a limit slot entry, do the following.

1. On the **last** copy of A prune the final argument, exposing its last header R of slot m. Fan on R's spare. Its third residual ancestor is P, with at least $f-x\ge x$ untouched earlier copies of A. Recurse on the last spent R to compute $a\langle x\rangle$. Its own fans have the other copies of R available.
2. Spend the returned disposable as zero. Among the n ready copies of R, keep one as the new header if the stepped value is positive. Use another even when the value is zero. Prune that one to $1[2,\ldots,2]$ with exactly m markers and **no** spare. The markers survived because they preceded the edited list.
3. Fire the rightmost 2 by the genuine positive rule. It has P as third ancestor. The new path is

~~~text
P — A — trigger — 1 — 1 — P'
~~~

The trigger retains $m-1$ markers. A retains all higher headers and the stepped entry if positive. The copied P' lacks precisely the active A and still contains the original, unedited earlier copies. Start the next round at P'. Thus **every round starts with the original entry** and computes the same stepped value.

At the deepest copy there are at least $f-x\ge4$ untouched copies. Discard the old prefix there. We now make a list for the seed s with a spare and disposable.

* For seed zero two bare leaves suffice. For seed 1 use one copy for $1[1]$ and two for bare leaves. A spent copy still contains a header, so has a child available.
* For $b=c+1$ remove the final one in the last spent copy, including through any groups. This uses only ordinary repetitions. Repeat the resulting item n times with its disposable. Keep the updated item for $\varphi(\ldots,a,0,\ldots,0,c)$, a second copy trimmed to $1[1]$ for the added one, and two bare leaves. The updated item is ready and therefore has at least its spare.

Climb back up the five edges of each round. At each edge spend the disposable as zero and use the resulting copies to restore the next node with a spare and disposable.

* The two decremented 1s group the returning expression transparently.
* The trigger now has $m-1$ markers. If $m>1$ it stores the returning expression in slot $m-1$, omitted if the expression is zero. If $m=1$ it is a group in the final argument.
* The restored A is therefore exactly the operation d on the returning value. Normalize by pruning if necessary.
* At an intermediate P' discard the old prefix and unspent copies and group the new summand. Only at the original P keep the original prefix, including any slot markers, higher headers and earlier summands. Remove the obsolete copies from the descent.

At every point in this return the disposable belongs to the active node. Both edges needed for its zero step are present. This finishes the positive-slot case.

For a concrete example take $\Gamma_0$ at $x=3$. The spent header has two markers and entry 1. Each round steps the entry to zero, then spends one marker on copying. The other marker puts the returning result in slot one. Starting at zero, three returns give $1$, then $\varepsilon_0$, then $\varphi_{\varepsilon_0}(0)$. These are exactly the first three iterates of $a\mapsto\varphi_a(0)$.

## Reading the result

At an outer limit discard the last disposable. The edit has projected the original term to a code for $\alpha[x]$ applied to V. At an outer successor the edit gave at least x iterations of a code for the predecessor. At zero the whole operator embeds M, so the [extra zero lemma](342-projection.md#correction-to-the-count-in-note-316) suffices.

Transfinite induction proves the stated inequality. In the successor case ask for the first comparison at x, the next at $F_{\alpha-1}(x)$, and so on. The preceding comparison provides the budget each time, since the theorem permits **any** request up to the actual count. Extra iterations only increase the count. At a limit use the very same x. The syntax of the new code, including its parentheses, is covered by the induction hypothesis.

More generally if a fixed left prefix with just the final spare already realizes an inflationary numerical base G on all such requests, the proof gives the hierarchy starting with G instead of successor. The edits did not touch those children. At zero use the given base bound. This version will be used with prefixes that represent earlier small Veblen summands.

## Reproduction and limits

~~~sh
python3 -m unittest test_hydra_veblen.Ordinals
~~~

[Compiler](../hydra_veblen.py) · [Raw moves and projections](../hydra_projection.py) · [Ordinal arithmetic](../gamma_steps.py) · [Tests](../test_hydra_veblen.py)

The seeded test starts with 120 expressions and reuses the actual returned boxes for up to nine steps. The 843 local edits agree with the separately implemented fundamental-sequence function. A second test takes all four-slot tuples over $0,1,2,\omega,\omega+1,\varepsilon_0$, including slot zero. Normalization gives 1,295 distinct values. At $x=2,3$ these give 2,590 successful edits, with 688 uses of the limit-slot rule including recursive calls. Other tests cover absorption, earlier prefixes and the fixed diagonal witnesses. The code checks legal prunings and active leaves, including the waiting-child budgets. It shares the existing normalization routine for ordinal tuples. This is a finite audit of the handwritten proof, with no attempt to expand $F_\alpha(x)$ or to verify the theorem in Lean.
