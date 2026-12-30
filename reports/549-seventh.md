# 549. Two low positions can store two high constructors

[Projection compiler](../hydra_seventh.py) · [Independent verifier](../check_buchholz.py) · [Transfer in Lean](../Church/LowEntry.lean) · [Restart in Lean](../Church/Seventh.lean) · [Numerical crossover](550-crossover.md) · [Replay](546-replay.txt)

A high constructor used to need a high label. The reason was that the label had to fire as we moved a copy down the path. But a positive move takes **three** arguments. The first two can carry entire forests while a single high mark at the third position does the work. We can put a high constructor at **each** of the two lower positions. If the path ends early, a small side branch supplies the missing mark.

This takes the lower bound for the 61-bit program from five nested constructors to **seven**, with the same operator, input range and number of calls. It uses forward projections only. The [exact folds](546-folds.md) offer another way of moving taller trees.

## The claim

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply the Church numeral $M=C_n$ separately. Take full β-normalization without η. Write $p(n)$ for the output index, $s$ for the [initial save count](355-lean.md) and $L(n)$ for the shortest reduction to full normal form, one β-contraction per step. At positive inputs $p(n)=n^{n^s}$. Use the [Buchholz branches of 352](352-branches.md), $F_0(x)=x+1$, $F_{d+1}(x)=F_d^{[x]}(x)$ and $F_d(x)=F_{d[x]}(x)$ at limits. Bracketed exponents on operators count iterations.

For $n\ge5$ put

$$
i=n-4,\qquad m=n^n,\qquad b=n^m,\qquad N=n^{b-1},\qquad G_{i,h}=D_0 D_i^{[h+1]}0.
$$

**Theorem.** For $2\le x\le m$,

$$
\boxed{ F_{G_{i,6}}^{[N]}(x)\le n^s<L(n). }
$$

It follows that $p(n)\ge n^{F_{G_{i,6}}^{[N]}(x)}$. In particular, at input five even the shortest full normalization takes more steps than the [Bachmann–Howard row](357-buchholz.md) evaluated at **five**, or even at **six**, by [550](550-crossover.md). These are separate comparisons. The moving diagonal at five instead uses $B_5$.

The previous row was $G_{i,4}$. The comparison $F_{G_{i,4}+2}(n)<F_{G_{i,6}}(n)$ is [checked in Lean](../Church/Seventh.lean) for every positive $i$ and every $n\ge5$ independently. Lean also checks the two transfers, the iterated construction and the ordinal grammar. The proof assembling those results into the displayed theorem is handwritten.

## Why six slots suffice for seven constructors

Let $1=D_0 0$ in the ordinal notation. One limit step gives

$$
z_0=1,\quad z_{t+1}=D_{i-1}D_i^{[6]}z_t,\qquad
G_{i,6}[x]=D_0D_i^{[6]}z_x.
$$

Thus every group has just six consecutive $D_i$. Each intervening $D_{i-1}$ starts the count again. In particular at $x=2$ the requested branch is

~~~text
D₀   (Dᵢ)⁶   Dᵢ₋₁   (Dᵢ)⁶   Dᵢ₋₁   (Dᵢ)⁶   1 .
~~~

[The finite allowance theorem](544-restart.md#the-exact-ordinal-ceiling-for-any-number-of-frames) proves that legal countable notations with indices at most $i$ and at most six consecutive $D_i$ on **each path** are closed under every branch. Waiting siblings do not spend one another's allowance. The missing ingredient was to manufacture this branch and support every possible later edit.

## The physical representation

Write $H$ for the inner abstraction, $X_0=M$, $X_{j+1}=H X_j$. A tree $j[t_1,\ldots,t_k]$ is $t_k(\cdots(t_1 X_j))$. For a frame $f$ that already has children, $f[t]$ appends one. Use $S$ for the leaf labelled 1 and $\nu(V)$ for the number of saves on $V M M M$. We use the [projection rules](342-projection.md) in both application positions, writing $\longrightarrow$ for an edit or sequence of edits that can only lower the observation.

* Delete children or decrease a label. A positive leaf $j+1$ can fire, replacing itself by $j[j[Y]]$, where $Y$ is the third ancestor with the active child removed. All three original arguments remain.
* Alternatively a positive leaf can fan its residual parent into up to $n^{\nu(Y)}$ consecutive siblings. The observed count is at least $n^n$ and at least the number of children of $Y$. This [derived rule](../Church/Fan.lean) funds the temporary copies.

As in [539](539-siblings.md), the list root has label 1. Its children are the summands in order and a final spare $S$. A ready structural node ends in a spare. Its spent version omits just that last spare. A lower principal $D_v$ uses labels $v+1$ through $i$ in runs of five. The first run may be longer. For $D_{i-1}$ alone any positive first width is allowed. The unit may also be encoded by $1[S]$. Argument summands sit at the last node of the staircase.

Put $a=i+1$. The following three rows are the entire change to storage. Here $W$ stands for the argument forest.

| Position in a consecutive run of $D_i$ | Physical root | Permanent tag | Ready node |
|---|---:|---|---|
| 1 | $i$ | $i[a]$ | $i[i[a],W,S]$ |
| 2 | $i$ | $a$ | $i[a,W,S]$ |
| 3 through 6 | $a$ | none | $a[W,S]$ |

Tags are waiting children. They are carried through the copying operation like all other waiting children. When a repeat turns a nonempty argument into an empty one, the tag is still there.

## Entering through the two low positions

Consider a rightmost terminal $D_i0$. Let $r$ be the length of the final consecutive run of tops, including that terminal. The anchor $Y$ is the last node of the enclosing lower staircase, including its earlier children. Its label is $i$. There are $q=r-1$ nonterminal frames $f_1,\ldots,f_q$ below it. Each includes its own tag if any and all earlier children. Let $C[z]$ be the logical list starting with the earlier summands at $Y$, followed by those $q$ wrappers with their earlier summands and $z$ in the hole. We must install

$$
C[u_x],\qquad u_0=1,\qquad u_{t+1}=D_{i-1}C[u_t].
$$

Descend by the [usual procedure](539-siblings.md#realization), fanning to $x+4$ copies at each level through $Y$. Use the spare of the first top to make a stock of spent copies $w$ at $Y$. Each still contains all deeper spares. For the last fan $n^{\max(4,x)}\ge\max(x+3,2x+1)$ suffices. A power inside a child list below denotes siblings.

| $r$ | Initial number of copies | Physical path to first firing below $Y$ | Width of the new $D_{i-1}$ |
|---:|---:|---|---:|
| 1 | $x+3$ | $i,i,a$ | 5 |
| 2 | $x+3$ | $f_1,i,a$ | 4 |
| 3 | $x+1$ | $f_1,f_2,a$ | 3 |
| 4 | $2x+1$ | $f_1,f_2,a$ with a marked continuation | 7 |
| 5 | $2x+1$ | same | 11 |
| 6 | $2x+1$ | same | 15 |

### When the path ends early

For $r=1,2$ the terminal's tag completes the path of length three. For $r=3$ keep the terminal itself as the mark. Fire the $a$. Its copy of $Y$ contains every earlier $w$. Drop those temporary copies from the original side while retaining its earlier children. The two new $i$ links, the copied anchor and the $3-r$ unused low positions together encode $D_{i-1}$. Repeat inside the copy $x$ times. The three-position case is [`LowEntry.short`](../Church/LowEntry.lean).

At $r=1$ the three remaining copies trim to $1[S],S,S$. At $r=2$ expose the second terminal in the last copy, fan on its spare and trim three copies of the tagged terminal to the same three trees. At $r=3$ use the bare-mark finish below.

### When more high positions follow

Take $q\ge3$. At a stage with $2t+1$ spent copies put $Y'=Y[w^{2t-1}]$. Trim the next copy to $S$. The last one supplies

$$
f_1[f_2[\cdots f_q[a,S]\cdots]].
$$

The final spare belongs to $f_q$. Put $K_q=f_q[a]$. Using four copies of $K_q$, retain one, trim one to the mark $a$ and two to spares. Repeat upwards, forming $K_j=f_j[K_{j+1},a]$ for $j=q-1,\ldots,2$. Every child used as a mark has root $a$. At $f_2$ drop the extra spares. There is **no** need to turn $f_2$ into a high mark.

Fire the mark under $f_2$. The third ancestor supplied to it is exactly $Y'[S]$. The copy is now under two new $i$ links inside $f_2$, alongside $K_3$. Remove the temporary stock on the original side. Propagate the copied spare up through the two links by three fans, keeping a working copy and disposable leaves. The result at the second frame is

$$
f_2[K_3,\,i[i[Y']],\,S,S].
$$

This is exactly the state expected by the [ordinary transfer](543-fourth.md#carrying-a-stock-of-copies) after the first two positions. Each of the remaining $q-2$ moves advances one position and adds four low links. The new width including the copied anchor is $3+4(q-2)$. The next round starts at $Y'$ with all its earlier children untouched. The proof [`LowEntry.iterate`](../Church/LowEntry.lean) works for any number of further high frames and any link count $c$ with the four-copy rule. Its width is $c+1+(q-2)(c+2)$.

**Bare-mark finish for $r\ge3$.** After $x$ rounds there is one $w$ left. Expose the terminal under all $q$ original frames and fire it. Keep the two links and the root of its positive third ancestor, trimming the result to $1[1[S]]$. Fan the innermost spare to two copies, then the new final spare to three copies of $1[S]$. Keep $1[S],S,S$ under $f_q$. This supplies the unit, a spare and a disposable. Fan on the disposable to keep one ready node and two return leaves at its parent. Repeat up to the list, retaining the original waiting forests.

### All other edits

An outer successor supplies the predecessor and $x$ zeros, giving $n^x$ calls. A repeat removes a final unit and fans the shortened principal to $x$ ready copies on the return. Both use only spares. In a lower collapse ending at $D_{u+1}0$ with $u+1<i$, the anchor label is $\ell=u+1<i$. Even the new low positions have label $i>\ell$. They can perform every old shift. The anchor staircase supplies at least five intervening frames. Use the ordinary carry if the terminal has two nodes, or the [one-node transfer](544-restart.md#realizing-the-grammar) if it has just one. All copied top runs begin at the same logical positions.

These cases give $\nu(U V)\ge F_d(x)$ for a ready list $U$ representing $d$ and $2\le x\le\nu(V)$, by transfinite induction. The empty list advances the input by at least one. A limit uses its branch at $x$. At a successor request the previous guaranteed bound on each of the first $x$ calls and use the fact that any excess calls advance their inputs. This avoids any assumption of numerical monotonicity in the input.

## Building the six slots from the program

The first mark solves the problem of **using** the low positions. To create them with their tags, fire twice on opposite sides of a fan.

Let $r=i+2$ in this section and set

$$
Q=a[r[a,r,S]],\qquad R=a[a[r]],\qquad A_k=i[R^k].
$$

Here is the useful identity for $k\ge1$. Write a word of frames in order from outermost to innermost and put $T_1=i[i[a]]$, $T_2=i[a]$. Both $T_1,T_2$ will receive a further child on the active path.

$$
\boxed{A_{k+3}\longrightarrow i^4\,T_1\,T_2\,a^4(A_k).}
$$

A superscript on a path letter counts nested frames. No spares are included on this path yet.

1. In $A_{k+3}$ the last $r$ has third ancestor $A_{k+2}$. Fire it. On the original side erase the earlier triggers. This gives $i\,a^4(A_{k+2})$.
2. Inside the copy, trim the final $R$ to $S$, leaving $A_{k+1}[S]$. Fan to two copies of $A_{k+1}$ under the innermost $a$.
3. Trim the first copy to $i[a]$. In the second fire the last $r$. The new copy contains all $k$ earlier triggers. On its original side retain one earlier trigger as a bare $a$, giving the second tagged frame $T_2$.
4. Lower all four $a$ ancestors from step 1 to $i$. The innermost one carries $i[a]$ as its waiting child, giving $T_1$. With the initial $i$, the other three give the four plain low positions in the formula.

Thus three triggers produce ten physical positions. The second application of the positive equation copies the next supply **before** the earlier triggers are pruned on the original side. [`Seventh.pair` and `Seventh.restart`](../Church/Seventh.lean) check this calculation and its iteration. From $A_{3x+5}$ do $x+1$ rounds. The final $A_2$ trims to $1[S,S]$ for the unit and return.

### Paying for the stock

Use the [five-node launch](543-fourth.md#connection-to-the-61-bits). In $X_n M M M$ fire the positive leaf at depth three. Trim the depth-four node to the leaf $n-1$, fire it, then fire the zero at depth six. The depth-four node now has $n$ children labelled $r$. Fan on the last one to make $b$ copies, paid by $\nu(M)=m$. Trim the first copy to $r[a,r,S]$, using $n-1\ge4$ children. Turn the others into zeros and lower the depth-three root to $a$. We have projected to $Z M M M$ with $Z=M^{[b-1]}Q$, so $\nu(Z)\le s$.

On $Q V$ with $2\le x\le\nu(V)$ use the [staircase construction](543-fourth.md#a-five-node-operator-makes-as-many-terminals-as-requested). Fan to $i+5=n+1$ copies of $r[a,r]$. Fire the last $r$ two edges below the current root, trim the second new link to a bare $a$ and fire it at distance three. Each passage advances five edges and consumes one copy. After $i+1$ passages there are four children available. Keep one as $a[r]$ under the current root, lowered to $a$, and two more as spares. Thus the active tree at the end of the path is $R[S,S]$. Use the spares to return, then descend with $x+4$ copies per level, fanning $R$ to **$3x+5$** copies at the last step. This is affordable since $n^x\ge3x+5$ for $n\ge5,\ x\ge2$ and the preceding fans leave at least $x$ earlier siblings. The last low node now holds $A_{3x+5}$.

Before the first restart there is a list root and a staircase of length $5i+4$, counting that last low node. The four plain low nodes of the first restart include this node, so the final staircase length is $5i+7$. Choose first width twelve and width five for every later label. Each of the next $x$ groups of four plain low nodes is one $D_{i-1}$ of width four. The $T_1 T_2 a^4$ groups are exactly six top slots apiece. Return from the unit to restore the spares. This is precisely $G_{i,6}[x]$ and establishes $\nu(Q V)\ge F_{G_{i,6}}(x)$.

Finally $Z M=_\beta Q^{[N]}M$ and $\nu(Z M)=n^{\nu(Z)}\le n^s$. Starting at $\nu(M)=m$ and requesting each guaranteed answer in turn gives the theorem. The strict lower bound on $L(n)$ uses the [strategy-independent length estimate](533-branch.md).

## A second use for the same five triggers

[Report 547](547-skip.md) describes how to cross repeated pairs of low positions if supplied with a particular marked path. [`Seventh.periodic`](../Church/Seventh.lean) proves that the initial path can itself be grown from $A_5$. This small stock is available by dropping surplus triggers in the preceding construction.

One restart produces four low nodes, $T_1 T_2 a^4$ and the unit with its disposable. Return through the six frames and fan to $2t+1$ ready copies at the last low node. In one such copy erase the first four spares, retain the last two and remove the unit. This is the entry required in 547 with $X=T_1$, $B=T_2$ and $Y=F=A=a$. For $2t+1\le b$ and $k+1\le b$, the last low node can now begin $t$ successive repetitions of the word

$$
i\,T_1\,T_2\,(a\,a\,a\,i\,i)^k\,a\,a\,a\,i^{10k+14}.
$$

That is a physical result. A repeated pair of plain $i$ nodes lacks the permanent tags of $T_1,T_2$. The three intervening high frames recur with the same initial data. To count the periods as arbitrary additional ordinal slots we would have to support every later edit, including reactivation with distinct waiting forests. The proof of the seven-constructor row makes no such assumption.

## Checks and boundaries

~~~sh
python3 -BOu hydra_seventh.py
python3 -B -m unittest test_buchholz test_hydra_family test_hydra_siblings test_hydra_seventh
bash replay-lean.sh
bash OrdinalBridge/replay.sh
~~~

[Recorded output](546-replay.txt) includes the four earlier compilers. The new compiler starts at $Q V$ on bases $5,6,7,8,12$ and requests $2,n$. Each of the ten generated first branches is reused through a repeat, a six-position collapse, another repeat and another six-position collapse. The [application-level verifier](../check_buchholz.py) also checks 982 minimum-width edits, all six top lengths with waiting siblings, and a one-node lower terminal under six tops. The [regressions](../test_hydra_seventh.py) cover varying requests, a nonempty operand, malformed evidence and insufficient budgets. These are finite checks of projection traces. The huge start-up fan and $N$ iterations are treated symbolically.

The old uniform comparison $E(n-4)<p(n)<E(4n-2)$ for $n\ge6$ remains in force. [Report 550](550-crossover.md) improves the lower comparison to $E(n-3)$ for five specific inputs and locates exactly where this **expression** stops sufficing. Whether $p(n)$ eventually exceeds $E(n)$ is still open.
