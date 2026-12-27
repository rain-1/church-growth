# 329. The number of labels that need a reserve

A six-edge conflict moves up one level each time the input increases. This gives a linear lower bound on one measure of proof difficulty. At five the bound is sharp.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Apply D to $C_n=\lambda f x.f^{[n]}x$, using full β-normalization without η. Work on the ordered tree with initial path $000n$ and root depth zero. For comparison with [the original conflict](322-forcing.md), the first coordinate in each row below is **depth modulo five**. Subtract three modulo five for the phase convention of [the new prover](327-reserve.md).

## The proof system being measured

A table gives each positive occurrence a priority determined by its depth modulo five and its last m raw ancestors followed by its own raw label. We allow a fresh table for each input, even one chosen with knowledge of the entire run. On every positive activation we ask for just two conditions.

1. The old head strictly outranks each positive occurrence among the two new chain nodes and the exposed copy root.
2. On copying a grandchild or deeper descendant of the trimmed ancestor, require its new priority to be at most its old priority, **unless its raw label belongs to a set S**. The prover is free to handle those exceptions in any way it can justify.

These are deliberately weak requirements. Immediate children of the copy root are unrestricted. Even when the table happens to meet these conditions, a separate proof must justify any exceptions. The new prover uses $S=\{1\}$ with m equal to three.

**Theorem.** If the calculation at $n\ge5$ terminates and a table with $m=3$ meets those two conditions on the actual moves, then

$$
\{1,\ldots,n-4\}\subseteq S.
$$

Moreover each required label needs an exception at depth congruent to 2 or 4 modulo five. With any memory $3\le m\le7$, a set S confined to labels below $n-4$ is impossible.

For an actual termination proof the hypothesis of termination is automatic. This is a lower bound on the number of different raw labels requiring special treatment within this system. It gives no lower bound for arbitrary proofs or their verification time. At $n=5$ [note 327](327-reserve.md) proves termination with exactly one exceptional label. At six one needs at least labels 1 and 2 for memory three. Whether the calculation at six terminates remains open.

## A snapshot that moves with the input

Use $0\le j\le n-5$. Wait for the starting height to reach $5+j$ and keep just the path to it. We use the [waiting lemma](322-forcing.md). On a terminating run, an occurrence retained in a rooted pattern must eventually be exposed at any requested smaller or equal label. Select the rightmost copy each time a zero repeats a parent. Earlier siblings remain available in order. Thus finitely many observations, including choices of earlier branches to inspect, can be prescribed by keeping only a subpattern. We retain five copies when the index is at least five.

Read the last digit of each command as b and all preceding digits as the depth. For a positive b wait for **$b+j$** there and observe its move. For a zero wait for **zero**, whatever j is.

~~~text
35 50 40 30 44 70 60 53 62 71 100 92 100
90 90 90 90 90 102 110 101 153 180 191
283 303 341 362 390 380 370 383 432
~~~

Keep this spine after the requests, written at $j=0$.

~~~text
000432100300003220000200330022220400112201111011
~~~

Add j to every spine letter **except** at depths $0,1,2,26,27,32$. Add j to every letter in the following earlier branches. Each word starts at the child of the specified spine node.

| Depth | Earlier branches, left to right |
|---:|:---|
| 7 | 01 |
| 9 | 1 |
| 12 | 01, 033 |
| 17 | 01 |
| 35 | 11 |

This still uses just 60 nodes. A zero in the displayed pattern can have two different origins. An initial numerical argument stays zero. A zero produced by activating a 1 in the base calculation becomes j. The distinction is what makes the replay work.

**Why two projections suffice.** Before each request every retained label is constant zero or $a+j$ for a nonnegative a. This holds initially. A positive request feasible at $j=0$ necessarily acts at a node of the second kind. The requested inequality therefore holds for all j. It creates two labels $(b-1)+j$ and copies unchanged labels. A zero request is always allowed at the selected depth and we keep the same number of copies. The retained shapes and the choices of branches are consequently independent of j.

The [checker](../hydra_lift.py) runs the commands at zero and one and zips corresponding nodes into pairs. These pairs distinguish the two kinds of zero and determine each affine label. It checks a **single ordered embedding of pairs**, forcing both projections to use the same nodes. This verifies the pattern for all j by the preceding induction.

## Reading off the obstruction

Add j to every letter in the words below, keeping the residues unchanged. On the spine and its earlier branches the six observations give exactly the following demands if $1+j$ is outside S.

| Trigger depth | Old or triggering window | Required comparison | New window |
|---:|---|:---:|---|
| 15 | (4,0001) | ≥ | (4,2001) |
| 19 | (4,2001) | > | (1,0002) |
| 21 | (1,0002) | > | (2,0011) |
| 38 | (2,0011) | ≥ | (2,1011) |
| 47 | (2,1011) | > | (4,1001) |
| 10 | (4,1001) | ≥ | (4,0001) |

For example, the trigger at depth 15 has label $3+j$. The first branch at depth 12 ends at a grandchild $1+j$. The trigger puts two copies of $2+j$ over the trimmed ancestor. The grandchild's first remembered ancestor changes from j to $2+j$. This supplies the first row.

All three weak comparisons concern the label $1+j$. At least one must fail because the demands form a cycle with a strict edge. Each observation follows by waiting separately from that same snapshot. Determinism puts them on the same future execution if it terminates. The table therefore needs the exception at $1+j$. Vary j to obtain the whole interval. The snapshots for different j need not coincide.

## Longer memories

Apply the same translation to the [nine scripts](../results/hydra-forcing7.txt). For seven ancestors the resulting cycle, again displaying the letters before adding j, is

~~~text
(1,32200002) >  (2,22000011) >= (2,01000011) >= (2,01133011)
             >  (4,13301003) >  (4,13301002) >= (4,00200002)
             >  (4,00200001) >= (4,00322001) >  (1,32200002)
~~~

The checker keeps only edges with exactly the same observation and source and target paths at both projections, and with every letter of both words increasing by one. The argument for arbitrary j is therefore unchanged. Every weak comparison concerns a label at least $1+j$. Set $j=n-5$. Taking shorter suffixes preserves the comparisons, or one can replay the shorter cycles computed by the checker. The weak rows at memory seven need not all concern the same label, so this part gives a lower bound on the largest exception.

The same lower bounds hold for the six saturated cores of [note 321](321-domains.md) at input n. Extra branches may be dropped and their numerical indices are at least n. All conclusions beyond the proved domain are conditional obstructions to a proof method, with no divergence inference.

## Checks

~~~sh
python3 hydra_lift.py
python3 -m unittest test_hydra_lift
~~~

The tests also replay the translated pattern directly at offsets 2, 10 and 1,000 and the longer comparisons at offset 14. They are controls for the affine argument.
