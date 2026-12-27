# 322. Six incompatible demands in one tree

The [height-four proof](320-window.md) broke at five on a cycle of six priority inequalities. Could the six causes ever be present together?

**If input five normalizes, they must be.** One tree in its deterministic calculation contains all six pending configurations, including the branches that the copy rule needs. We exhibit 60 nodes in that tree. These observations also rule out a repair that remembers up to seven raw ancestors and tests the inequalities only on actual moves.

**The normalization question remains open.** We can even run the 60-node pattern itself with a different seed. Every one of the six comparisons occurs and the run ends in 2,963 moves. [Note 323](323-frames.md) explains why.

## What we evaluate

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, $M=C_n$, $X_0=M$ and $X_{i+1}=H X_i$.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

At positive input n we study $D\,M=X_n\,M\,M\,M$ up to β conversion. In the [ordered tree](319-phase.md) an application appends the operator as last child of the operand. The root has depth zero. The initial path has labels $0,0,0,n$. Raw label zero represents a positive numeral, with numerical index n here. The active head is the rightmost leaf.

* At a zero head delete it and repeat the residual parent the number of times given by the index. At depth one save the outer numeral and remove the leaf.
* For a positive head b at depth d, remove the last child from a **copy** of the third ancestor, obtaining W. Replace b by a chain of two nodes labelled $b-1$ over W. All original ancestors stay in place.

Only the root remains at the end. [Note 321](321-domains.md) proves the equivalence between a finite calculation and success on positive inputs, using non-erasure.

## The waiting lemma

A pattern retains the root, labels, individual edges and order of siblings. It can ignore any number of extra child subtrees. In particular every retained node has the right depth and the right ancestral word. Matching a leaf of the pattern puts no restriction on the children it may have in the real tree.

**Lemma.** Suppose a pattern is present on a terminating run. Choose a nonroot node of the pattern with label a. Disregard its descendants and all later siblings along its path. For any $0\le b\le a$ we can wait for this node to be an active leaf of label b, then observe its move. The selected path and all retained earlier siblings survive until the observation. At a repeated parent we may retain any positive number of copies up to the actual count.

**Proof.** Track the chosen occurrence. The rightmost rule must first handle any later sibling and any children blocking the occurrence. Those moves leave the tracked path intact. If a zero duplicates a node on the path, follow its rightmost copy. Any earlier siblings on the path remain in order. Even a positive move reaching back into that path only **reads** the earlier branches to make a copy.

Until the chosen node is itself a leaf at the head, none of this removes it. Termination therefore forces exposure at a. If $a>b$, fire once. The replacement root at this position has label $a-1$. Repeat the argument there. At b, firing a positive head copies all the retained earlier children of the third ancestor in order. A zero gives at least the requested copies, or the same outer removal at depth one. This proves the lemma.

Consequently any finite list of such requests gives a subsequence of real moves, conditional on termination. A request can skip an arbitrarily large interval. Each request includes at least one move. An infinite list justified by an inductive invariant would prove divergence, since the finite remaining length would have to decrease forever.

## A reproducible snapshot

Begin with $0005$. Read the last digit of each command as b and all preceding digits as depth d. On the rightmost path of the retained pattern choose the node at depth d, wait for b and observe that one move. Keep five copies at every repetition.

~~~text
35 50 40 30 44 70 60 53 62 71 100 92 100
90 90 90 90 90 102 110 101 153 180 191
283 303 341 362 390 380 370 383 432
~~~

For example, after the first two commands the depth-three 4 has five children labelled 4. The next command waits for the last child to reach zero. The parent then occurs five times with four remaining children each. It is the availability of these earlier copies that makes the construction work.

After all 33 requests retain the following spine, with its first digit at depth zero.

~~~text
000432100300003220000200330022220400112201111011
~~~

Add the following unary branches immediately before the spine child at the indicated depths. Each string starts at the **child**. Use both branches at depth 12, from left to right.

| Depth | Earlier branches |
|---:|:---|
| 7 | 01 |
| 9 | 1 |
| 12 | 01, 033 |
| 17 | 01 |
| 35 | 11 |

This gives 48 spine nodes and 12 others. [The checker](../hydra_forcing.py) constructs the successive patterns by the raw tree rule and verifies this last inclusion by ordered matching. It scans children from the left for the earliest match for each requested subtree. Choosing the earliest possible match leaves every option open to the remaining siblings.

## Read the contradiction off the tree

A positive occurrence has a priority depending on its depth modulo five and its word of three ancestors followed by its label. We use only two requirements of [note 320](320-window.md).

1. The head strictly outranks every positive node among the two new chain nodes and the root of W.
2. Every positive grandchild of the trimmed ancestor has priority at least that of its copy. The same condition applies to deeper descendants when using longer histories.

The flexible rule for immediate children plays no role. For the second comparison the grandchild's depth increases by five. Its old first letter changes to $b-1$ while its remaining three letters stay fixed.

| Head depth | Head word | Compared depths | Required inequality |
|---:|:---:|:---:|:---|
| 15 | 0033 | 14 → 19 | $(4,0001)\ge(4,2001)$ |
| 19 | 2001 | 19 → 21 | $(4,2001)>(1,0002)$ |
| 21 | 0002 | 21 → 22 | $(1,0002)>(2,0011)$ |
| 38 | 0112 | 37 → 42 | $(2,0011)\ge(2,1011)$ |
| 47 | 1011 | 47 → 49 | $(2,1011)>(4,1001)$ |
| 10 | 0031 | 9 → 14 | $(4,1001)\ge(4,0001)$ |

For instance the depth-12 zero has an earlier 01 and then 033. Await the final 3 of 033. Its replacement puts two 2s over a copy of the zero with 01 still attached. The 1 in that earlier branch moves from depth 14 to 19. Its third ancestor changes from 0 to 2. That is the first row.

All six head positions already carry the listed labels. Only one can be active at a time. Apply the waiting lemma separately to each position in **the same** snapshot. Determinism puts every resulting observation on the same future trace if it ends. The order of the table follows the inequalities. Execution can follow a different order.

The chain gives $R(4,0001)\ge R(4,0001)+3$ for integer priorities. Even perfect knowledge of which steps occur cannot save this assignment rule. If the run is infinite it has no sound termination certificate in the first place. Thus either way this proof method cannot certify the input.

## Seven ancestors

For memory k, keep the last $k+1$ raw labels including the occurrence itself, padding by zeros on the root side. Retain the same phase and the two requirements above. A copied descendant at distance at least k from W has an unchanged word. The checker inspects only distances two through $k-1$ for weak edges.

The [nine scripts](../results/hydra-forcing7.txt) give a second cycle. Each line starts at the initial tree. For each line its last observed move supplies the corresponding comparison below. The nine observations need only share a terminating run. We make no simultaneous snapshot claim for this second example.

~~~text
(1,32200002) >  (2,22000011) >= (2,01000011) >= (2,01133011)
             >  (4,13301003) >  (4,13301002) >= (4,00200002)
             >  (4,00200001) >= (4,00322001) >  (1,32200002)
~~~

The checker builds a graph from the observed steps. For each strict edge it searches from the target for a path back to the source. It finds this cycle without needing the displayed words as input. A shorter memory can be viewed as a seven-ancestor priority that ignores initial letters. This excludes every such rule through seven. At eight these nine scripts alone give no contradiction. That leaves the eight-ancestor question open.

## Scope and controls

For any higher starting label, the first command simply waits for five. Extra zero children can be ignored. If numerical indices are at least five, each repeat in the script is available. Hence the obstruction applies for **every** $n\ge5$ to the saturated cores of D and its [five 65-bit relatives](321-domains.md). For the doubled seed the seed index is larger, and the final application in T can be left outside the core by non-erasure. More generally the same reasoning works on a saturated tree with such indices and a retained initial path $000h$ for $h\ge5$.

For a control, take the displayed 60-node tree **as the initial tree** with every numerical index one. Its real trace contains the six rows at moves 2318, 1581, 1568, 112, 1 and 2446 respectively, numbering from one. The final move is 2963. The next note proves termination with those indices and gives examples for arbitrary fixed memory. The control says nothing about whether the original run ever reaches its snapshot unconditionally.

~~~sh
python3 hydra_forcing.py
python3 -m unittest test_hydra_forcing
~~~

The discovery search varied the depth and requested label of forced observations, tracked cycles, and preferred patterns with more of the desired windows present. Removing commands while preserving the target shortened the witnesses. The proofs use the resulting fixed scripts and the waiting lemma. These are handwritten arguments with executable checks.
