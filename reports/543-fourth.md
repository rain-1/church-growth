# 543. A fourth high leaf with nowhere to put a counter

[First three frames](539-siblings.md) · [Lean ordinal proof](../Church/Fourth.lean) · [Moving the copies](../Church/Stock.lean) · [Numerical separation](../Church/Restart.lean) · [Compiler](../hydra_fourth.py) · [Replay](539-replay.txt)

The old copying construction wanted to store its counter **under the terminal leaf**. That is exactly the position at which the permitted raw label drops. The solution is to leave several copies of the entire calculation at the top. Each round uses one, carrying the others into the new context. A terminal with no children can now perform the last transfer.

## The new bound

Use the 61-bit program $P=\lambda m.m\,H\,m\,m\,m\,m$, $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. Supply $M=C_n$ separately and fully β-normalize without η. Write $s$ for the initial save count, $p(n)=n^{n^s}$ for the output index at positive inputs, $L(n)$ for shortest full β-normalization length. As in [539](539-siblings.md), take

$$
n\ge5,\quad i=n-4,\quad m=n^n,\quad b=n^m,\quad N=n^{b-1}.
$$

With [the sequences of 352](352-branches.md), let

$$
C_i=D_0 D_i^{[4]}0,\qquad
H_i=D_0 D_i^{[4]}1,\qquad
J_i(t)=D_0 D_i^{[3]}\big((D_i0)^t\big).
$$

Brackets on $D$ mean nesting, while $(D_i0)^t$ is a list of $t$ equal summands. The 1 is the ordinal unit $D_0 0$.

**Theorem.** For $2\le x\le m$,

$$
F_{H_i}^{[N]}(x)\le n^s<L(n).
$$

Here $H_i[x]=J_i(x)$, since the innermost successor is removed and its shortened principal repeats. [Lean](../Church/Fourth.lean) proves that the $J_i(t)$ are strictly increasing and cofinal at $H_i$. Already $J_i(1)=C_i$ and $J_i(2)>C_i+2$. [`fourth_beats`](../Church/Restart.lean) proves $F_{C_i+2}(n)<F_{H_i}(n)$ at every $n\ge4$ with $i$ independently positive. These comparisons use actual row values. Comparing ordinal indices alone need not suffice.

## Carrying a stock of copies

Use the [tree notation, fan budgets and return procedure of 539](539-siblings.md). A ready frame has a final spare $S$, the bare leaf 1. Removing that spare makes it spent. The first three consecutive top constructors retain their tags. We now also allow a fourth $D_i0$, encoded by **just the leaf** $a=i+1$, even in a list of many such terminals. Only the fourth position has this exception. A lower constructor starts a fresh run of top positions.

The grammar is closed under the branch rules. Copying siblings does not change their depth. A new join in a collapse introduces a lower index, resetting the consecutive count. No repeat can create a nonempty argument under a bare terminal. [`Fourth.closed`](../Church/Fourth.lean) checks this for arbitrary requests. Comparing along the leading path, four consecutive tops must end with an empty argument, which loses to 1. Thus even arbitrarily many waiting siblings keep a countable code below $H_i$. The $J_i(t)$ show the bound is sharp.

Consider a terminal $D_i0$ in fourth position. The anchor at the end of the enclosing lower staircase has label $i$. Denote it by $Y$ with its earlier children included. Write $f_1,f_2,f_3$ for the three top frames between the anchor and the terminal. Each includes its earlier children and tag. Write $f[t]$ for appending the child $t$ to a frame. The logical context $C[z]$ consists of the waiting summands at $Y$ followed by those three high wrappers, each with its own waiting summands before the hole. We want

$$
C[z_x],\qquad z_0=1,\qquad z_{r+1}=D_{i-1} C[z_r].
$$

Descend by the usual $x+4$ fans through $Y$. Fan the first high child into $x+1$ spent copies $w$. Each copy still contains all deeper spares. In the last of these we may expose

$$
f_1[f_2[f_3[a,S]]].
$$

The final $S$ belongs to the **third** frame. There is nothing under $a$.

Suppose $k+1$ copies remain. Put $Y'=Y[w^k]$. Here and below a power inside a child list denotes siblings.

1. Use $a$ itself as a mark, so $K_3=f_3[a]$. Fan on the spare to get four copies of $K_3$. Keep the first, trim the next to a bare high mark and the last two to $S$. This gives $K_2=f_2[K_3,a]$ with two extra spares. Continue up to $K_1$ and then $Y'[K_1,a]$, always keeping two extra spares.
2. Use the [marked transfer](353-stairs.md#one-round) three times. On the first split keep **only $Y'$ and a spare** in the stored sibling. Keep $Y[K_1]$ on the working side. The mark in $K_1$ copies the stored sibling from its third ancestor. The next two transfers use the marks in $K_2,K_3$. A mark needs only its label to fire. [`shiftAt`](../Church/Carry.lean) permits it to be the very last child with no retained continuation.
3. Each transfer contributes four nodes of label $i$, counting the stored root in the first transfer. We obtain the original frames followed by eleven unary $i$ links ending at $Y'$. This run of twelve represents $D_{i-1}$. All earlier summands remain, and the new innermost anchor has exactly $k$ spent copies.

Repeat $x$ times, leaving one spent copy. Expose its terminal, fire it, and keep the two positive links and the root of the copied first frame. Trim to $1[1[S]]$. A fan at the last leaf gives $1[S,S]$. The next fan gives three copies of $1[S]$, enough for the unit and two return leaves at the enclosing frame. Restore all spares by the ordinary return.

### The general transfer theorem

This procedure works with any $r\ge2$ intervening frames whose roots strictly exceed the positive anchor label $\ell$, with the parent of the anchor at least $\ell$. Each copy must expose those frames ending in a mark $\ell+1$ and a spare on its parent. The earlier tags and children may differ from frame to frame. For $c$ decrement links the new run has length $r(c+2)$ including the copied anchor. [`Church.Stock.iterate`](../Church/Stock.lean) proves this repeated operation from the four-copy fan rule, for all stocks and frames. The last copy remains available. The [next construction](544-restart.md) uses this generality twice.

All other edits are as in 539. A bare terminal can occur in a waiting forest without participating in a transfer. The earlier branches preserve it verbatim. It cannot itself be a successor or the parent of a unit. Transfinite induction as in 539 therefore proves realization on the extended grammar.

## A five-node operator makes as many terminals as requested

Write $r=i+2$, $a=i+1$ and

$$
Q=a[r[a,r,S]].
$$

On any operand $V$ paying $2\le x\le\nu(V)$ we will project $Q V$ onto the ready code for $J_i(x)$ on $V$. The width is determined afresh on **each** invocation.

**Make the outer staircase.** Fan the spare at depth three into $i+5$ copies of $r[a,r]$. This is affordable since $i+5=n+1\le n^x$. At the current root fire the final $r$ two edges below it. This supplies two links $a,a$. Trim the second link to a bare $a$ and fire it. Its third operand is the current root with one fewer copy. The passage advances five edges, with all labels at least $i$. After $i+1$ passages four children remain. Use one node for the list and $5i+4$ for the outer $D_0$, with first width nine and subsequent widths five.

**Rebuild the budget.** At the new root trim the four children to $a[a]$, $a[a,r]$, $S$, $S$. The first two make the trigger

$$
R=a[a[a],a[a,r]].
$$

The last two pay for the return up the staircase. Remove both extras at the list and descend again using $x+4$ copies at each level, ending with $x+4$ copies of $R$ under the last low node. Every fan uses the operand or the waiting width created by the previous fan.

**Turn the copy into a counter.** In the last $R$ fire the $r$ at depth two relative to its root. The result has four consecutive high frames. The first two already have their tags. Under the fourth sits a copy of the preceding low node with $x+3$ earlier triggers. Lower that copy to a zero with $x$ bare zero children. Keep its original parent on the other side unchanged.

This is enough to get $x$ terminal siblings using only raw zero steps. Let $Z_j=0[0^j]$. Starting with $a[Z_x]$, fire the last zero in $Z_j$. It produces $n$ copies of $Z_{j-1}$. Keep one as a bare zero and one as $Z_{j-1}$. After $x$ such steps there are $x+1$ bare zeros under the high node. Fire each last zero, retaining a bare high sibling and the active copy with one fewer zero. At the final step keep all $n$ copies. We have $x+n$ high leaves. Keep $x$ bare terminals with an $S$ tag before them and two return leaves after them. Return to the root, deleting temporary copies. This is precisely $J_i(x)$.

## Connection to the 61 bits

Starting at $X_n M M M$, fire at depth three. Trim the depth-four node to the leaf $n-1$, fire it, then fire the zero at depth six. Now the depth-four node has $n$ children labelled $r=n-2$. Fan on the last to make $b$ copies, paid by the seed $M$. The first still has $n-1\ge4$ high children, enough to trim to $r[a,r,S]$. Reduce the others to bare zeros and lower the depth-three root to $a$. The result is $Z M M M$ with $Z=M^{[b-1]}Q$.

Thus $\nu(Z)\le s$. Applying one more $M$ gives $Z M=_\beta Q^{[N]} M$ and $\nu(Z M)=n^{\nu(Z)}$. Start at $\nu(M)=m$ and request the previous guaranteed answer each time. This proves the claimed bound using [the reduction-length estimate](533-branch.md). The construction uses no numerical monotonicity assumption.

## Checks and limitations

~~~sh
python3 -BO hydra_fourth.py
lake build Church.Restart
lake env leanchecker Church.Restart
~~~

At bases $5,6,7,8,12$ and requests $2,n$ the [compiler](../hydra_fourth.py) checks the initial code and reuses it through a four-position collapse, a repeat and another four-position collapse. The [independent checker](../check_buchholz.py) verifies the moves and [the ordinal implementation](../buchholz.py) checks each subsequent branch. Launch tests use only $n$ extra zeros. Three negative tests cover a nonempty fourth terminal, an unfunded request and a truncated proof.

The grammar, repeated transfer and numerical separation are checked in Lean. The full compilation and application of the general induction to this representation are handwritten. This row still uses $i=n-4$. The same-input question remains open.
