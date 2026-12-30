# 536. Three strict drops in five moves

[Lean proof](../Church/FiveMoves.lean) · [Local repair at cost four](534-caps.md) · [Obstruction for the older path method](535-obstruction.md)

Take the 61-bit function

$$
P=\lambda m.m\,H\,m\,m\,m\,m,\qquad H=\lambda g a b y.y\,g\,g\,a\,b\,y.
$$

Supply a Church numeral $M=C_n$ separately and use full β-normalization without η. Write $X_0=M$, $X_{j+1}=H X_j$. At positive inputs the answer is the numeral of index $p(n)$. We want to know whether $p(n)$ eventually exceeds the [Buchholz diagonal](352-branches.md) $E(n)=F_{D_0 D_n0}(n)$.

The [ordered reserve proof](534-caps.md) gives an upper bound at $4n+4$. It pays four units per raw label. Could we just tune those four units down to one?

**Local obstruction.** Under the two test requirements below, every successive label costs at least four more units. The constant is attained by the local rules of 534. The tests concern allowed configurations of a proof system. They do not assert that a run from $P C_n$ visits either configuration.

## The five moves

Draw a tree by making the operator of an application the last child of its operand. At a positive head the replacement consists of two links of the decremented label followed by the residual third ancestor. At a zero head with two or more arguments, repeat the residual parent $n$ times. A zero with one argument is saved for later readout.

Take any $n\ge1$ and any tree $A$. With $U=X_1$, $V=X_2$, $X=V^{[n-1]}V$ and $Y=U^{[n-1]}U$, the next five **actual** moves are

~~~text
X₃ A M M
 M V V A M M
 V X A M M
 M U U X A M M
 U Y X A M M
 A M M Y X A M M
~~~

In particular the argument $A$ returns intact. The proof uses no pruning, choice of repetitions or hypothetical access to a sibling. The [Lean theorem `witness`](../Church/FiveMoves.lean) checks the five consecutive `Next` judgments, using $n+1$ to parameterize the positive bases. The saturated example of interest is $A=X_{k+1} M$, a zero root with one waiting child $C$ of label $k+1$.

## The assumptions on prices

A node receives a natural number called its price. A label $i$ has a charge $\ell(i)$. For a fixed integer $d\ge0$, suppose

* each child price is at most its parent's price plus $d$,
* the charge at a child is also at most its parent's price plus $d$,
* a positive expansion gives its first link a price **strictly below** those of the old parent and grandparent,
* the surviving intermediate nodes do not get a higher price on a zero repetition.

These are consequences of 534 with $d=3$, price $s_0$ and charge $\ell(i)=4i+3$ for positive $i$. They say nothing about the exact arithmetic of a repair. In particular a copied root may get a higher price.

Let $q=\ell(k+1)$, $p=\ell(k)$. Require that the system can handle both of the following local tests at the indicated price. This last requirement is important. A proof using a stricter invariant can exclude the indicated prices.

## Test 1. Hide the expensive label until the last move

Start the five moves with $A=C M$ as above. Write $b$ for the price of the first $M$ after $A$ in the starting line. This is the grandparent of the head. Allow $b+2d\le q$.

Let $j_1,j_2,j_3$ be the prices of the first links on the three positive moves. At the second positive move the parent of the head is the first link of the preceding expansion. Repetition may have left siblings but has preserved that parent. The same holds at the third positive move. Hence

$$
j_3<j_2<j_1<b .
$$

At the end, starting at the first new link, there are three edges to the copied $C$. They lead to the second link, the copied root of $A$ and then $C$ itself. The charge must be affordable there. We obtain

$$
b+2d\le q\le j_3+3d\le b-3+3d,
\qquad\text{so}\qquad d\ge3 .
$$

This explains the role of the two zero moves. They expose the next positive head without granting another edge of recovery.

## Test 2. Fire the expensive label immediately

Now start with $X_{k+1} M M M$, again allowing a grandparent price $b'$ with $b'+2d\le q$. The first new link has price $j<b'$ and its child, the second link, carries label $k$. Consequently

$$
 p\le j+d\le b'-1+d\le q-d-1.
$$

Combining both tests yields $\ell(k+1)-\ell(k)\ge4$. For a nonlinear charge the conclusion applies separately to every $k$ at which both tests are required.

## Why these prices are meaningful

At $d=3$ take $k\ge2$ and $q=4(k+1)+3$. Use flat triples with all three coordinates equal to the prices shown below.

| Local position | Waiting-child test | Immediate test |
|---|---:|---:|
| Third ancestor | $q-6$ | $q-6$ |
| Grandparent | $q-6$ | $q-6$ |
| Parent | $q-3$ | $q-3$ |
| Waiting child | $q$ | absent |
| Active leaf | $q$ | $q$ |

All edge, grandparent, charge and sibling requirements of the local update hold. The waiting child comes first, with the same price as the active leaf. The [admissibility lemma](../Church/FiveMoves.lean) checks these facts. At these prices equality holds in the final bound, since $p=q-4$. The local configurations need not be the specially initialized top layers of the full simulation.

A sharper comparison could restrict the actual reachable neighbourhoods, store a different kind of information about waiting work, or use a rank whose index is smaller than the largest price. The local result does not imply $p(n)$ has growth near $E(4n)$.

## Replay

~~~sh
lake build Church.FiveMoves
lake env leanchecker Church.FiveMoves
~~~

The formal statements separate the raw trace (`witness`), its integer consequences (`slack`, `step` and `four`) and the permitted flat assignments (`admissible`). Mapping the prices of an arbitrary proposed proof system onto these requirements is the mathematical argument above.
