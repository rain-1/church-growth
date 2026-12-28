# 363. Stretching the edges compares whole rays of hydras

For a fixed arity $d\ge2$ and copy count $c\ge1$, set

$$
 H_{d,c}\,g\,a_{d-1}\cdots a_1\,y
   =y\,\underbrace{g\ldots g}_c\,a_{d-1}\cdots a_1\,y .
$$

Write $A_{d,c}(h,n)$ for the index of the normal form of $H_{d,c}^{[h]}C_n$ applied to d copies of $C_n$, where $C_n=\lambda f x.f^{[n]}x$. Use full β-normalization without η and leave the function undefined on failure. The [tree machine](319-phase.md) handles this saturated expression. The non-erasure argument of [321](321-domains.md) and [361](361-j.md) applies for positive n.

**Dilation theorem.** Suppose $D>d$, $C/c=D/d$, and $n\ge2$. For every $h\ge0$, if $A_{D,C}(h,n)$ exists then $A_{d,c}(h,n)$ exists and

$$
 A_{d,c}(h,n)<A_{D,C}(h,n).
$$

More precisely if the smaller calculation saves k heads and the larger saves K, then

$$
 K\ge k+(n-1)(D-d).
$$

Thus failure at any one height and base propagates to all larger pairs on the same ray. The comparison does not assume that those larger pairs are total. Along the balanced ray $c=d$, [315](315-hydras.md) supplies totality and we obtain the strict chain

$$
 A_{2,2}(h,n)<A_{3,3}(h,n)<A_{4,4}(h,n)<A_{5,5}(h,n)<\cdots .
$$

The same height and the same numeral work at every position. In particular a lower bound for Patcail's three-copy program transfers to every larger balanced arity. On the two-copy program's ray, a successful $(6,4)$ answer must exceed the $(3,2)$ answer, but the comparison by itself supplies no proof of success at $(6,4)$.

## The periodic encoding

Let $g=\gcd(d,c)$. The ratio condition implies $(D,C)=b(d/g,c/g)$ with $b>g$ integral. Choose any g positive integer weights $w_0,\ldots,w_{g-1}$ summing to b, and repeat them periodically. Replace an edge from depth j to depth $j+1$ by a path of $w_j$ edges with $w_j-1$ unary zero spacers. All original nodes keep their labels, order and branching, including the root. The new depth is

$$
 f(j)=\sum_{a=0}^{j-1}w_a,\qquad
 f(j+d)=f(j)+D,\qquad f(j+c)=f(j)+C .
$$

The initial chain of d zeros followed by h becomes exactly the initial chain of D zeros followed by h. For instance, arity three with three copies embeds into arity four with four copies by repeating the weights $2,1,1$. Integer scaling of every edge would miss this comparison.

Call the smaller machine the guest and the larger machine the host. A projection may delete subtrees and lower labels. It preserves immediate edges between surviving nodes. We simulate each guest step with one or more genuine host moves interleaved with such projections. As in [361](361-j.md), if the unprojected host has a completed run, each move strictly decreases the remaining run length, and projections cannot increase it. Each deleted atom costs at least one saved host application by [strict pruning](355a-strict.md), whose mass argument applies to every arity. A projection never needs to erase a unary node while keeping its child.

## A positive head needs only one host move

Suppose the guest head has label $i>0$ at depth z. Its d-th ancestor is at depth $z-d$. The host head at $f(z)$ reads the corresponding node at $f(z)-D=f(z-d)$. Deleting the last child there removes the entire padded edge to the active branch. The remaining forest is exactly the encoding of the guest's residual forest.

The host move now inserts C links labelled $i-1$, followed by that residual ancestor. Keep the labels of the links at depths

$$
 f(z), f(z+1),\ldots,f(z+c-1)
$$

and lower the others to zero. The copied ancestor is at $f(z)+C=f(z+c)$. All its old edges use the correct weights because moving a subtree from depth $z-d$ to $z+c$ changes every depth by a multiple of g. This gives exactly the desired encoding, with the original waiting siblings also intact.

## A zero head pays for the spacers

A guest zero at depth z has $w_{z-1}-1$ incoming spacers. First remove these one at a time. The active zero repeats its immediate residual parent n times. This parent is a bare zero spacer. Keep one copy and delete the other $n-1$. There is again an active zero, one edge higher. Each such step earns $n-1$ units of deletion credit.

If $z=1$ the new zero is a direct child of the host root. Save it just as in the guest. If $z\ge2$ the guest now needs n sibling copies of its residual parent, including the whole incoming padding of that parent.

Use the lifting trick of [359](359-upper.md). While a spacer remains above the residual parent, fire the zero. Of the n resulting copies keep the first one intact and trim the second to a single zero, discarding the rest. The residual subtree now includes the next spacer, with a fresh zero trigger beside the intact copy. After $w_{z-2}-1$ such steps, fire one final time keeping all n copies. This reproduces the guest step with the correct padding, even when the parent has earlier children. The construction uses $n\ge2$.

## Count the forced excess

Assume the host run is finite. The simulation forces the guest to finish as well, since every guest step consumes at least one host move. Each guest save contributes a host save. Each zero move at depth z additionally contributes at least $(n-1)(w_{z-1}-1)$ units by pruning. These credits add by telescoping the remaining host save counts through all moves and projections.

The active depth starts at d and finishes at zero. Positive moves increase it. A zero move lowers it by at most one since a residual parent survives, or the move was a save from depth one. Therefore there must be at least one zero move at each depth $d,d-1,\ldots,1$. The forced excess is at least

$$
 (n-1)\sum_{j=0}^{d-1}(w_j-1)=(n-1)(D-d).
$$

The numeral readout $n^{n^k}$ is strictly increasing with k for the stated bases. This completes the proof.

## Why this exact construction stops at a ray

Suppose a fixed depth encoding f simulates every positive move with one host expansion, reads the very same ancestor, and places its residual copy at the encoded destination using only label changes. It must satisfy $f(j+d)-f(j)=D$ and $f(j+c)-f(j)=C$ at all sufficiently large j. Counting the same interval of length $\operatorname{lcm}(d,c)$ in these two ways forces $D/d=C/c$. So this method alone cannot compare $(3,2)$ with $(3,3)$, or transfer totality from either to $(4,2)$. It does not exclude other simulations.

## Replay

Run `python3 -O hydra_dilation.py` from the repository root. [The checker](../hydra_dilation.py) uses the existing raw transition rule and tests each projection for ordered tree inclusion. It covers arities 2 through 6, copy counts 1 through 5, bases 2 and 3, uniform and nonuniform weights, initial chains, active leaves with waiting branches and three pairs of small complete runs. The run checked 600 initial encodings and 4,200 further local steps. These are finite checks of a handwritten proof. They do not decide the remaining unbounded cases.
