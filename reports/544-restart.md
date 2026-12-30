# 544. The copied parent restarts the calculation

[Lean restart and numerical proof](../Church/Restart.lean) · [General ordinal theorem](../Church/Fifth.lean) · [Transfer](../Church/Stock.lean) · [Compiler](../hydra_fifth.py) · [Independent verifier](../check_buchholz.py) · [Replay](539-replay.txt)

The most useful part of the fourth leaf in [543](543-fourth.md) was the parent it copied. We turned that parent into zeros to count off a list of terminals. Its children were actually **intact copies of the very operation that made it**. Keep those children and one physical step can start the entire calculation again, five edges deeper.

**Follow-up.** [549](549-seventh.md) makes two low positions act as high constructors and reaches the seventh row in this sequence. [550](550-crossover.md) compares it with the moving diagonal.

## Where we got to

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply the Church numeral $M=C_n$ separately. Take full β-normalization without η. Write $p(n)$ for the output index, $s$ for the initial save count, and $L(n)$ for the shortest reduction to full normal form, one β-contraction per step. At positive inputs $p(n)=n^{n^s}$. As in [352](352-branches.md), $F_0(x)=x+1$, $F_{d+1}(x)=F_d^{[x]}(x)$, $F_d(x)=F_{d[x]}(x)$ at limits. Bracketed exponents on an operator count iterations.

Take $n\ge5$, $i=n-4$, $m=n^n$, $b=n^m$, $N=n^{b-1}$.

| Row | How the operand obtains it | Source |
|---|---|---|
| $B_i=D_0D_i0$ | One generator makes the requested staircase | [533](533-branch.md) |
| $C_i=D_0D_i^{[4]}0$ | Three tagged frames share a single copy | [539](539-siblings.md) |
| $H_i=D_0D_i^{[4]}1$ | A fourth bare terminal carries a mark. A copied parent counts siblings. | [543](543-fourth.md) |
| $G_i=D_0D_i^{[5]}0$ | The copied parent restarts all four frames | This note |

**Theorem.** For $2\le x\le m$,

$$
\boxed{F_{G_i}^{[N]}(x)\le n^s<L(n).}
$$

In particular $p(n)\ge n^{F_{G_i}^{[N]}(x)}$. At input six this uses five nested $D_2$ constructors inside the outer collapse. The [Bachmann–Howard row in this system](357-buchholz.md) has one.

The new single call at $n$ strictly exceeds $F_{H_i+2}(n)$, and $F_{H_i}(n)$ strictly exceeds $F_{C_i+2}(n)$. Both statements are proved in [Lean](../Church/Restart.lean), using the [index-sensitive comparison](541-compress.md). The compilation theorem above combines checked lemmas with the handwritten argument below.

## The exact ordinal ceiling for any number of frames

Allow all indices through $i$ and at most $h$ consecutive $D_i$ on any downward path. A smaller index resets the allowance. Consecutive siblings do not spend each other's allowance.

**Theorem.** For every $i\ge1$ and $h\ge0$, these countable legal notations are closed under every branch. Their exact supremum is

$$
G_{i,h}=D_0D_i^{[h+1]}0.
$$

**Proof.** For closure, moving across a list preserves the allowance. Shortening a successor and repeating the principal uses the same allowance in every copy. A collapse inserts a new principal with index strictly below $i$ at each substitution. Each inserted argument is therefore permitted the full allowance, and the intervening copied context is valid again. Formally one tracks a possibly open hole and permits any substitution that fits even when the remaining allowance is zero.

For the upper bound compare the first summand. Its outer index is zero. When comparing its argument to $D_i^{[h+1]}0$, either it loses before exhausting the $h$ allowed constructors or it must lose at the next constructor. No later summand changes this. For cofinality put

$$
z_0=1,\quad z_{t+1}=D_{i-1}D_i^{[h]}z_t,\qquad
G_{i,h}[x]=D_0D_i^{[h]}z_x.
$$

This is exactly the [collapse rule](352-branches.md). All these branches fit and they are cofinal by the branch theorem. See [`Allows.closed`, `Allows.lt_ceiling` and `ceiling_cofinal`](../Church/Fifth.lean), with $u=i-1$. In particular $G_i=G_{i,4}$. It is enough to generate **four** high frames at a time, provided that we can repeat the whole context as many times as the current request requires.

## Realizing the grammar

Use [the representation of 539](539-siblings.md) with three changes.

* Only the first two consecutive high frames retain tags. With $a=i+1$, their tags are $a[a]$ and $a$. Later high frames are single nodes labelled $a$ with argument children and a spare. Even an empty one gets a spare.
* The principal $D_{i-1}$ may have a first run of length **one**. This length matters because there is exactly one low position between groups of four high ones.
* For a collapse ending in three or more consecutive top principals use the [stock of copies in 543](543-fourth.md#carrying-a-stock-of-copies). Also use it for a lower collapse whose terminal staircase has just one node.

Here is why these changes work together. Successors and repeats need only the ordinary spares. A shortened principal keeps whatever tags it had. One or two top principals still have all the tags used by the direct copy in 539. With $r\ge3$ consecutive tops, there are $r-1\ge2$ high frames between the anchor and the terminal. The last of these has a spare, so the terminal itself trims to the required bare mark. The general transfer installs $4(r-1)$ nodes of label $i$, including the copied anchor. It restores the unit by firing the last mark. The third frame no longer needs a tag.

For a lower collapse ending at $D_{u+1}0$ with $u+1<i$, select the last label $\ell=u+1$ on the staircase of the nearest enclosing principal of index at most $u$. Its remaining staircase supplies at least five higher frames before the terminal. The old carry works when two terminal nodes are available. Otherwise the new transfer works, since the terminal label is $\ell+1$ and all intervening frames have larger labels than $\ell$. The new $D_u$ has a sufficiently long first run. The single-node exception in the code for $D_{i-1}$ therefore causes no loss of a branch.

In the transfer the parent of the anchor must have label at least the anchor's. With a one-node $D_{i-1}$ the parent can now be the last node of an enclosing staircase, a high frame or, for $i=1$, the list root. Each meets the condition. Keep that parent and all its earlier children on the original side. Only its copy must be lowered. This is the `outer` argument of [`shift`](../hydra_buchholz.py).

These cases cover all branch edits. As in 539, the empty list advances the input, successor consumes the first $x$ available calls, and a limit makes the branch edit at $x$. Transfinite induction proves that a ready list for $d$ on an operand $V$ pays at least $F_d(x)$ saves whenever $2\le x\le\nu(V)$, where $\nu(V)$ counts saves on $V M M M$. This argument works for every finite frame allowance. Generating the code from $P$ is a separate question.

## One raw move makes the next trigger

The tree $j[t_1,\dots,t_k]$ is $t_k(\cdots(t_1 X_j))$ with $X_0=M$, $X_{j+1}=H X_j$. A superscript on children below means consecutive siblings. Use $a=i+1$, $r=i+2$, $S$ the leaf 1. Set

$$
R=a[a[a],a[a,r]],\qquad A_k=i[R^k].
$$

For any subtree $Z$ let

$$
U(Z)=i\big[a[a[a],\,a[a,\,a[a[Z]]]]\big].
$$

The leading $i$ is low. Then follow the rightmost path through four $a$ frames. The first two have their tags and the others have no tags.

**Restart identity in the projection order.**

$$
A_{k+1}\ \longrightarrow\ U(A_k).
$$

Fire the rightmost $r$ in the last $R$. Its third operand is exactly $A_k$. It creates two links labelled $a$ above a copy of that operand. The original low node can now discard its other children. All $k$ earlier triggers remain inside the copy. This is [`Restart.fire`](../Church/Restart.lean), proved using only the positive expansion and deletion of children. The arrow allows projection and need not preserve equality.

After $x+1$ such steps from $A_{x+3}$ the remaining $A_2$ trims to $1[S,S]$. Lean checks the whole operation in `Restart.restart`. The **first** low node is the end of the outer $D_0$ staircase. The following $x$ low nodes are each an entire $D_{i-1}$. The final $1[S,S]$ makes the compact unit and starts the ordinary return. Reading the labels gives exactly

$$
D_0 D_i^{[4]} (D_{i-1} D_i^{[4]})^{[x]}1=G_i[x].
$$

For example at $x=2$ the new part has three groups of four high frames. There are two intervening low constructors. The last two waiting triggers supply the unit and its return leaves.

### Supplying the triggers from the source

Use the five-node $Q=a[r[a,r,S]]$ and [its launch in 543](543-fourth.md#connection-to-the-61-bits). For each $V$ and $2\le x\le\nu(V)$ the [staircase and budget construction](543-fourth.md#a-five-node-operator-makes-as-many-terminals-as-requested) produces $x+4$ copies of $R$ under the final low node. Drop one. Apply the restart theorem and return through the frames with the usual fans. The resulting ready list represents $G_i[x]$, so $\nu(Q V)\ge F_{G_i}(x)$.

The launch gives the projection onto $Z M M M$ with $Z=M^{[b-1]}Q$. Thus $\nu(Z)\le s$. Applying $Z$ to $M$ gives $N$ iterations of $Q$ and $\nu(Z M)=n^{\nu(Z)}$. Since $\nu(M)=m$, at every call we may request the answer guaranteed by the preceding one, independently of any excess. This proves the theorem, with the strict length inequality from [533](533-branch.md).

## Can these calls beat the diagonal?

The proposed lower bound still falls short. In fact for $n\ge6$ and $2\le x\le m$,

$$
n^{n^{F_{G_i}^{[N]}(x)}} < E(n),\qquad E(n)=F_{B_n}(n).
$$

To see this, $G_i<B_{i+1}$ because the first principal inside the outer collapse has index $i$. Thus $G_i$ is below the losing ceiling $B_n[n-1]$ in [537](537-gap.md#an-exact-threshold). Its notation has only six constructors. The budget there covers the starting value, $N+2$ moves and the description charge. After $N$ calls the value is at least $n$ because each call advances it and $N\ge n$. Therefore both exponentials are permitted by the self-power rule. The strict inequality follows from that cutoff.

This bounds the extracted expression. The actual program might still win. The present construction fits a high frame into each of four consecutive positions, but the fifth serves as $D_{i-1}$. It would be especially useful to represent a high constructor across that low position, or to change which raw label is needed for a logical index. The [reversible-edit result](540-context.md) constrains attempts to do this by simply raising the label. [A taller leaf must come last](545-last.md) rules out the first proposed way of grouping such leaves.

## Checks and boundaries

~~~sh
python3 -BO hydra_fifth.py
python3 -BO hydra_fourth.py
python3 -BO hydra_siblings.py
python3 -B -m unittest test_buchholz test_hydra_family
python3 -B -m unittest test_hydra_siblings
bash replay-lean.sh
bash OrdinalBridge/replay.sh
~~~

The [transcript](539-replay.txt) separates the checks. The new compiler generated ten initial branches at $n=5,6,7,8,12$ with $x=2,n$. Each was reused through two repeats and two four-frame collapses. The [application-level verifier](../check_buchholz.py) also replayed 982 minimum-width edits, covering the 491 nonempty countable legal notations over indices 0 through 2 with at most five constructors, at requests 2 and 5. Separate cases exercise a one-node lower terminal under four tops and top runs of lengths 3, 4, 5, 8 and 12 with waiting siblings. These last cases start with supplied codes. They do not establish that the 61 bits can generate those longer runs.

Lean checks the grammar for every finite allowance, the transfer from its stated preconditions, the trigger restart, and both numerical improvements. The derivation of the ready codes from the raw projections and the general induction connecting the new grammar to $P$ remain handwritten. The independent replays check finite instances of the compiler, with the projection lemmas as hypotheses.
