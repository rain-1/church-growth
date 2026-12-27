# 339. Input eight terminates

**Theorem.** Under full β-normalization without η, $D\,C_8$ has a positive literal Church numeral as its normal form. The same holds for all five [65-bit relatives](321-domains.md) at eight.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

There are two stages to a reserve's life. At birth the small budget is exactly the grandparent's paint minus one. That gives information about the entire family under the grandparent. A copy can break the equality. But **the very copy that breaks it inserts five edges**, giving us five new bounds to use instead. This argument also gives a second proof at seven that does not use a searched table.

## The stronger tree theorem

Write $C_n=\lambda f x.f^{[n]}x$, $X_0=C_n$, $X_{a+1}=H X_a$. The application $X_n\,C_n\,C_n\,C_n$ starts at $000n$. An application appends its operator to the operand, and the active path goes to the last leaf. At zero repeat the residual parent as adjacent siblings any positive finite number of times, or at depth one save the outer application and delete just the zero. At a positive head a, read its trimmed third ancestor W with the last child removed. Replace a by the chain $a-1,a-1,W$. The copy moves five edges down.

Assume the following on a finite tree.

* The first three layers are zeros and every label is at most eight.
* Siblings have nonincreasing labels, allowing an isolated zero leaf before a larger label.
* Each eight has a zero parent and only zero proper descendants.

Then the tree calculation terminates. There is **no phase restriction** on labels through seven. Repetition counts need no common bound. The sibling condition holds after a decrease at the last sibling, any prefix copy and any repetition. Isolated zero leaves cannot grow children. No new eight can be created by decrement. An eight cannot itself be W, since the triggering descendant would be positive. Its parent in an earlier subtree is unchanged. Its zero descendants can only be removed or repeated. Thus the raw hypotheses persist.

## The gap invariant

Use the [uniform reserve lemma](338-bands.md) with $h=8$ and $L=10(h+1)^2$. It also works with any smaller bound h. Each raw position has an outer G and inner R. The only remaining obligation is to control the label of a head that reads a copy with an earlier child x having $G_x>R_x$. Call that child a gap. Its ceiling is

$$
K=\min\left(h,\left\lfloor(R_x+1)/L\right\rfloor\right).
$$

No surviving gap loses paint, so K can only grow. Use the following path names relative to the gap at depth d.

~~~text
offset   −8 −7 −6 −5 −4 −3 −2 −1  0  1  2  3
label     b  s  r  q  z  v  u  w  x  y  a  f
~~~

Letters also refer to the raw positions at their columns. A **right family** at a position consists of that occurrence and its later siblings, with their descendants. For example, all the y in the right family of w include y under an x *earlier* than the gap.

Maintain these conditions for every gap.

1. $1\le x<K$. The v itself, **all** u in v, all w in the tracked u and all x in that u have label at most K.
2. In the right family of x, all x and y labels are at most the gap's label, and all a and f labels are at most K.
3. In the right family of w, all y labels are at most $K+1$.
4. Either $R_u\le R_x+1$ (the **attached** case) or the following five further bounds hold (the **moved** case). In the latter case $d\ge8$.

| j | Ancestor at most $K+j$ | Right family | All labels in the indicated column at most $K+j$ |
|---:|:---:|:---:|:---:|
| 1 | z | w | y, already in condition 3 |
| 2 | q | u | x |
| 3 | r | v | w |
| 4 | s | z | u |
| 5 | b | q | v |

The family column always tests **grandchildren** of the chosen sibling roots. The upper bound immediately beyond the table is free, since $h\le8\le K+6$.

**Why this is sufficient.** A positive a reading w with the gap in the copy must act strictly to the right of that x. Condition 2 gives $a\le K$. Thus each such test passes using the invariant **before** the move. We can apply the simulation lemma and use its guaranteed paint bounds when proving the invariant **after** the move.

## Birth

A gap is born only at $L_1$, when the decreased head must keep a high inherited charge. Write D for the old label at x in this paragraph. Then $D\ge2$ and $x=D-1$. The amount spent is

$$
B=\min(G_{\rm head},G_w,R_w,G_u,R_u).
$$

The inherited charge at the new x is at least B, so the positive charge at D was greater than B and $G_w\ge R_w>B$. Since $G_u\ge R_u$, this forces **$B=R_u$**. We have $R_x=B-1$ and the new gap is attached.

The head's price includes $v,u,w,D$, giving $K\ge\max(v,u,w,D)$. The first recursive payment of note 338 applies to u's sibling list itself. Thus $R_u$ covers L times **every** u under v, including the earlier f's that enter the new copy. Also $R_u$ sees prices at distances one and two, hence all w and x below it. The new chain $x,x,v$ and the copied earlier f's give condition 2. At birth there are no later x or w under their respective parents. An older x is either at least D or an isolated zero leaf. For every y it carries, the three-edge payment gives $R_u\ge Ly$. This proves condition 3. No conditions on earlier ancestors are needed.

## While the gap waits

We check ordinary changes first, and then changes in which the copy itself carries the gap. A decrease is always at the rightmost leaf. No ancestor of the tracked gap can fire while it survives. A repeat can duplicate a whole family. Following any copy of the gap adds only copies of an already bounded list to its right. This explains why each row includes the entire named family. Deleting the last child never increases a maximum.

In condition 1 a decrease of w makes a new x smaller than w. Other decreases within those lists only decrease the respective labels. For condition 2, decreasing x produces a y equal to the new x, an a equal to v and some f's from v's children. Decreasing y makes $a=y_{\rm old}-1$ and $f=u$. Decreasing a makes $f=a_{\rm old}-1$. These all fit.

In condition 3 a decrease of x makes $y=x_{\rm old}-1$. A later w that fires imports $y=z$. In the attached case the price of this positive w is covered by $R_u$ and includes z as its third ancestor. Thus $Lz\le R_u\le R_x+1$ and $z\le K$. In the moved case row 1 gives $z\le K+1$ directly.

For the other four family bounds in the moved case, the following lists all ways to introduce a label in the tested column other than decreasing it in place. The first source is a copy from above. The second is the preceding column decreased by one.

| Tested | Copied by firing | Imported | Alternative source |
|:---:|:---:|:---:|:---:|
| x | u | q | $w-1$ |
| w | v | r | $u-1$ |
| u | z | s | $v-1$ |
| v | q | b | $z-1$ |

In each case the first source is covered by the ancestor in the same row. The second is covered by the next family bound, or by $h\le K+6$ in the last row. For example a w below a later u is within the right family of v. The extra unit allowed there disappears on decrement.

## The two transfers that can detach a gap

When W is exactly x the copied gap ends, since W is reset with equal paints. When W is strictly below x or outside the gap's subtree, only the changes just checked matter to the original gap. If W is v or higher, a copied u is either unchanged or receives the same floor as the entire subtree containing x. Hence $R_u\le R_x+1$ persists whenever it held. Trimming v or a higher list preserves conditions 1–3.

That leaves exactly two ways an attached gap can move beyond its grandparent's protection. Both add five edges and put it at depth at least eight. In these displays the right-hand letters on the second line are **old** occurrences. A prime indicates the trigger's branch.

~~~text
new columns     b  s  r  q  z   v    u   w
W = w           v  u  w  x' y'  a−1  a−1 w
W = u           v  u  w' x' y−1 y−1  u   w
~~~

**W = w.** The trigger a acts on the right of the gap. Hence $x',y'\le x$ and $a\le K$. In the new ancestry v and u are the two decreased labels. The new u has only the copied w, whose trimmed list preserves the x, y and right-side bounds. The row-2 and row-3 families therefore fit. The new z is the trigger's old y. Any earlier a sibling under that y had f children at most K by condition 2. These are precisely the other u's relevant to row 4. In row 5 the old $x'$ is the last child of the old w. All a below it, including under earlier y, were at most K by condition 2. The ancestor bounds follow directly from the display.

**W = u.** The trigger y lies under a later w in the tracked u. Thus $w',x'\le K$ and $y\le K+1$. The new v has the single copied u, retaining the tracked w and a prefix of its siblings. The new z is the last child of $x'$ and has just that v. This gives conditions 1–3 and rows 2–4. In row 5 the new q is the old $x'$ at the end of the last w. Besides the new $v=y-1$, we must bound **every child of every earlier y under that x**.

Here is the only use of the special restriction on eights beyond the generic raw bound. The triggering y is positive. Earlier y siblings are positive or isolated zero leaves. A positive y cannot have an eight child, and an isolated zero has no children. Thus all those children are at most seven, which is at most $K+5$. This proves the last row.

These two checks also work when the old gap had already moved. They establish the full table from conditions 1–3 alone.

## Further transfers of a moved gap

For completeness the remaining ancestor replacements are below. Entries not shown nearer x are retained, up to the trimming of the copied subtree. Primes again denote the branch of the head rather than the tracked branch.

| W | Trigger | New b | New s | New r | New q | New z |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| v | $x'$ | $v$ | $u'$ | $w'$ | $x'-1$ | $x'-1$ |
| z | $w'$ | $v'$ | $u'$ | $w'-1$ | $w'-1$ | z |
| q | $u'$ | $v'$ | $u'-1$ | $u'-1$ | q | z |
| r | $v'$ | $v'-1$ | $v'-1$ | r | q | z |
| s | $z'$ | $z'-1$ | s | r | q | z |

The triggering label is covered by the family row whose root is the sibling immediately below W. In the last line the global bound suffices. For example in the second line $w'\le K+3$ by row 3, $u'\le K+4$ by row 4 and $v'\le K+5$ by row 5. This verifies the ancestor columns. The copied W retains a prefix, and the two new chain positions each have one child. For row 2 the u family stays inside the old v. For row 3 either v stays inside z or the new z holds only the trimmed v. For row 4 the same argument applies to z inside q, and for row 5 to q inside r. If both root and parent in a row are new, the tested grandchildren lie in the retained prefix beneath the new chain and satisfy the old bound. Copies starting at b or higher preserve the entire displayed ancestry.

This exhausts the cases and proves the invariant. The initial minimum paint has no gaps. An infinite tree calculation would therefore give an infinite descent in the [well-founded ordered game](330-guard.md#a-terminating-game-with-room-to-rebuild). This proves the tree theorem.

## Church consequences

The path $0008$ meets the hypotheses, as do the extra numerical leaves allowed at each of its four positions. Restoring numerical applications gives a positive literal numeral by $C_k C_m=C_{m^k}$ for positive k and m. The [six core descriptions](334-six.md#why-copies-of-6-are-safe) therefore prove positive inputs through eight for all six programs. The zero answers remain the identity for D and $C_0$ for the five others. The first possible positive failure is nine.

Two parts of the [100-bit syntax census](321-domains.md#one-positive-domain-question-for-6082374-sources) advance at once.

* The 2,684,605 programs with one initial input leaf have height eight at input eight.
* At input two three leaves split over two or three initial iterators also give height eight by multiplying $2\cdot4$, $4\cdot2$ or $2\cdot2\cdot2$. There are **453,948** such sources, split as 302,632 and 151,316. A single three-leaf tree instead has index 16 in either association. The frontier tool now remembers the partition into initial iterators.

The same applications of positive numerals as in note 321 justify the extra arguments. These counts are by syntax. The theorem does not decide the positive-totality question.

## A lower bound with fifteen million digits

The [wave calculation](326-wave.md#a-growing-lower-bound-beyond-five) now applies unconditionally at eight. Waiting for the height-five pattern, then retaining eight repetitions at each split, gives a frame with at least

$$
N=7\cdot 8^8\cdot8^{8^8}
$$

earlier children. The lower bound N has **15,151,344 digits** and starts with 7063483967434453. The output index is at least 46 iterations of $x\mapsto 8^x$ starting from N, by the projection argument in that note. These digit counts concern the lower bound on the width of one frame.

Here is an exact integer interval calculation. The endpoints times $10^{\rm scale}$ enclose the partial product after each block of 4,096 doublings. Rounding down on the left and up on the right preserves the enclosure. The endpoints agree on the digit count and first sixteen digits.

~~~python
from hydra_wave import prefix, start
assert prefix(8) == start(8)
# Divide out exact powers of ten using integer interval arithmetic.
def width_prefix():
    lo = hi = 7*8**8*10**30
    scale = -30
    assert (3*8**8) % 4096 == 0
    factor = 1 << 4096
    for _ in range((3*8**8)//4096):
        lo, hi = lo*factor, hi*factor
        lo, hi = lo//10**1233, -(-hi//10**1233)
        scale += 1233
    return lo, hi, scale
lo, hi, scale = width_prefix()
print(len(str(lo))+scale, len(str(hi))+scale, str(lo)[:16], str(hi)[:16])
~~~

## A tight example and a limitation

The [replay](../hydra_bands.py) builds six zero ancestors above a w of label zero. Give w two children of label two. The first has two children of label two, each with a child of label seven. The second is a leaf. Use the following depth and repetition-count pairs, pruning to the specified active depth before each step.

~~~text
(7,1) (9,2) (8,1) (8,2) (7,1) (7,2) (7,1) (7,1) (8,1)
~~~

The gap at the first step has $K=2$. In the last step a y at depth eight copies its third ancestor u. The copied gap needs the moved case and the seven under an earlier y **attains** $K+5$. In a larger class with bound nine, replace both sevens by eights. The same nine steps violate row 5, with every earlier audit passing. This is a counterexample to preservation of these particular bounds in the larger tree class. The starting pattern is synthetic. We make no claim of reachability from D at nine or of divergence.

~~~sh
python3 hydra_bands.py
python3 hydra_frontier.py
python3 -m unittest test_hydra_bands test_hydra_seven
~~~

[Prover and replay](../hydra_bands.py) · [Regression tests](../test_hydra_bands.py) · [Frontier](../hydra_frontier.py)

The tests include all 32 repetition supports, the six cores at common multiplicity eight, the two tight examples and 7,500 moves on 1,500 generated saturated trees with no rejected starting states. The proof uses handwritten induction. The executable checker audits finite instances and replays moves in the older game. It does not evaluate the whole run or constitute a Lean formalization.
