# 321. Six programs with almost the same first failure

Use full β-normalization without η. A positive input succeeds if the result is a literal Church numeral $C_k=\lambda f x.f^{[k]}x$. Here are the six sources, with each abbreviation expanded when counting bits.

~~~text
H = λg a b y.y g g a b y

61  D = λm.m H m m m m
0001010101011000000000010101010110111101111011101101010101010

65  A = λm.m (m H m m m) m
00010110010101011000000000010101010110111101111011101101010101010

65  B = λm.m H m m (m m) m
00010101010110000000000101010101101111011110111011010101001101010

65  C = λm.m (m H m) m m m
00010101011001011000000000010101010110111101111011101101010101010

65  S = λm.m H (m m) m m m
00010101010110000000000101010101101111011110111011010011010101010

65  T = λm.m H m m m m m
00010101010101100000000001010101011011110111101110110101010101010
~~~

S doubles the seed. It was transcribed incorrectly in the original list in [note 317](317-census.md). The census was computed from trees. The corrected list above is tested against those trees, their BLC encodings and the named lambda expressions.

**Theorem.** D returns the identity at zero. The other five return $C_0$. On positive inputs each of the six has a domain of the form $1,\ldots,k-1$ with $k\ge5$, allowing $k=\infty$. At every later input there is no β-normal form. If D first fails at a finite K, then T first fails at K and each other program first fails at K or $K-1$. If D succeeds everywhere positive, all five relatives are strict Church functions.

We have not decided whether K is finite. Under the running-maximum score, these programs either all stop setting records after a finite input or all have unbounded records. In the latter case the number returned by D is at least n on input $n\ge2$ by the numeral readout. The five variants have the same elementary lower bound.

## Why an infinite tree calculation means failure

Use the [tree calculation](319-phase.md) with $d=3,c=2$. All numerical seeds and arguments are positive. Every application and every abstraction used on these inputs is non-erasing in the sense that all bound variables occur. This property is preserved by β reduction. A non-erasing term with a β-normal form admits no infinite β reduction. Here is a proof to make the use of this fact precise.

Suppose a single contraction gives a strongly normalizing term. Mark the redex in its predecessor, carrying marks through substitution including duplication. Project a marked term by contracting all marks recursively, starting inside, substituting the projected operand in the projected body. Projection commutes with ordinary capture-avoiding substitution. Contracting an unmarked redex induces at least one ordinary step on the projection. Indeed an enclosing mark can duplicate that step but cannot erase it, since the argument variable still occurs. A marked step leaves the projection unchanged.

There cannot be an infinite run of marked steps alone. For example count marks in the fully expanded substitution tree **retaining a unit for each marked substitution**. Explicitly give variables cost zero, add costs at ordinary application, pass cost through abstraction and give marked $(\lambda x.P)Q$ cost

$$1+c(P)+\mathrm{occ}_x(\overline P)c(Q),$$

where the bar is projection and occurrences are free. The substitution formula for this cost follows by induction after renaming bound variables fresh. A marked contraction loses one unit locally and at least one under any context, since projected occurrences are positive at each enclosing marked argument. Consequently an infinite reduction would give an infinite reduction of the projection. This proves inverse preservation of strong normalization. Work backwards from a normal form.

A positive or repeating zero tree move performs β contractions. A saved outer application simply shifts attention into its operand, and such shifts alone cannot continue forever in a finite tree. Thus a nonterminating tree calculation precludes any β-normal form. Conversely a terminating calculation constructs a literal numeral. The argument concerns full normalization. It makes no weak-head divergence claim.

## Pruning as a way to prove termination

A smaller tree is obtained by deleting child subtrees and decreasing labels or seed indices while preserving the root, retained edges and sibling order. If a larger saturated tree terminates, the smaller one terminates.

Induct on the larger tree's remaining moves. If its active leaf is unmatched, take one move there, retaining one copy of any repeated parent. If matched, it is also the smaller rightmost leaf. Two positive expansions preserve the comparison, since the trimmed ancestor in the smaller tree embeds in the larger one. Two zeros do the same, retaining the required number of copies or saving both outside applications. If only the larger head is positive, expanding it still covers the smaller zero by ignoring the new children. The single-root case is immediate. The comparison also works with a different positive numerical seed at each matched node, ordered in the same direction. Seeds are carried by the new chain when a label decreases.

This proves that success is downward closed in n for each program. The trees have fixed shapes, increasing numerical seeds and increasing atom labels. For T use $T\,C_n=(D\,C_n)\,C_n$ and non-erasure. At positive inputs an extra application of a successful numeral to another positive numeral always succeeds.

## The sandwich

Write $M=C_n$, $X_0=M$, $X_{j+1}=H X_j$. A, B and C are obtained from $X_n M M M$ by adding one zero child to a node at depth one, two or three respectively. S uses seed $M M=C_{n^n}$ instead of M. Hence for each of the five variants V,

$$
D(n+1)\text{ succeeds}\quad\Longrightarrow\quad
V(n)\text{ succeeds}\quad\Longrightarrow\quad
D(n)\text{ succeeds}.
$$

Here is the first implication. The case $n=1$ follows by direct β reduction. Start D at $n+1$ for $n\ge2$. Expand its head once. A zero appears over a chain of two n labels. Removing that zero leaves the depth-three n with $n+1$ children labelled n. Keep two of them and lower them to zero. Remove the last zero, making $n+1$ copies of the depth-three parent with one remaining zero child. Trim the last copy to a zero leaf and repeat its parent. Do the same at depth two. The result has $n+1$ children at depth one, n children per node at depths two and three, and one zero child under each depth-three n. All three of A, B, C embed. Pruning between genuine steps is sound in the direction in which we use the construction.

For S one must pay for a larger seed wherever an atom eventually reaches zero. Compare its $X_j$ to the ordinary atom of label $j+1$ on the larger side, carrying this offset through every positive expansion. When the smaller calculation needs the seed, its larger counterpart has one layer left. At the active position the larger 1 expands to W applied to two ordinary zeros. Prune W away, leaving the two zeros applied to each other, precisely the required doubled seed after reducing the numerical base from $n+1$ to n. In detail the smaller seed can be held as a suspended two-node expression until it is the active leaf. The larger atom then has at least three ancestors since these marked occurrences start at depth three and copying never decreases depth. After pruning the two-node expressions match by ordinary embedding. This simultaneous induction on the terminating larger trace also permits unmatched moves, as in the pruning argument. Suspended seeds in earlier siblings are copied along with their marks. This proves the sandwich.

## One positive-domain question for 6,082,374 sources

Every unresolved positive case for $H_{3,2}$ in the [100-bit grammar](317-census.md) has at least one initial left step. Those steps give a count $t(n)\ge n$ and the first right argument gives a numerical seed of index at least n. After three more right steps the raw tree is a chain with $X_t$ at depth three and possible extra zero children at each of those four nodes. Every remaining application combines positive numerals if the core succeeds. Failure of the core also persists by non-erasure. Thus this program succeeding at n implies D succeeds at n.

Conversely, fix n. Collapse each pure numeral subtree to its positive numerical index. Choose an input L for D larger than t, every numerical index, and the maximum number of children plus one. The construction above with $L-1$ in place of n covers the core except possibly for multiple zero children under $X_t$. To allow those, keep as many zero children as needed plus one before the first duplication. Thus D succeeding everywhere positive suffices. **Every one of these sources has the same positive-totality answer.** Their first failures need not be adjacent. The sharper one-input estimate was proved for the five displayed sources.

For a reproducible count let m be the number of input leaves and k the number in the initial left run. For j initial left steps and i subsequent steps beginning with the first right one, count the two lists of pure sibling trees by
$B(u,v)=v\binom{2u-v}{u}/(2u-v)$. This is the ordered binary forest count, obtained from the generating function $T=x+T^2$ by taking the coefficient of $x^u$ in $T^v$. Multiply $B(k,j) B(m-k,i)$ by $2^{i-1}-\sum_{s=0}^2\binom{i-1}s$ to enforce at least three more right steps. Sum over $j\ge1,i\ge4$ with $j\le k,i\le m-k,41+4m\le100$.

| Initial leaves | Sources | Proved inputs starting at 1 |
|---|---:|---:|
| One | 2,684,605 | 1–4 |
| Two | 1,283,260 | 1–2 |
| Three or more | 2,114,509 | 1 |

The first line uses the [phase](319-phase.md) and [window](320-window.md) certificates. The second uses the same theorem at height four because two leaves at input two give either $2^2$ or $2\cdot2$. At input one every such count is one. The last column is a proved lower bound on coverage.

~~~sh
python3 hydra_frontier.py
python3 -m unittest test_hydra_phase
~~~

[The checker](../hydra_frontier.py) identifies the boundary cases directly from the grammar. The tests compare the six programs to named lambda expressions, check the tree embeddings at small inputs, replay the seed step and reconcile the path counts with the earlier census. The mathematical arguments are handwritten.
