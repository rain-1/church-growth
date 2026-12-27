# 326. A 2,189-digit sibling count

Here is a finite stretch of the actual input-five calculation, independent of how it ends. The convention is full β-normalization without η, with raw combinator steps counted as in [note 319](319-phase.md).

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Put $M=C_5=\lambda f x.f^{[5]}x$, $X_0=M$, $X_{i+1}=H X_i$. Start the count at $X_5\,M\,M\,M$, with root depth zero. The initial evaluation of $D\,M$ to this form is outside the count.

**Theorem.** After 19,577 moves the head is a zero at depth 46, and beside it wait 62,520 earlier children. Later, at an exactly specified step with 2,188 decimal digits, the head is a 1 at depth 47 and its third ancestor has

$$
12\,500\cdot 5^{3125}
$$

earlier children, all rooted at 2. That count starts with 238876574743184 and has 2,189 digits. The very next move copies every one of them.

We count occurrences in the unfolded tree. A compact representation can share copies. These are intermediate widths and costs, with no numerical output claim.

## The entry point

A node is labelled by its subscript i. At a positive head b replace it by the path $b-1,b-1$ over a copy of the third ancestor stripped of its last child. A zero at the depths we use disappears and its residual parent repeats five times. Follow the rightmost leaf.

The first 30 moves can be checked directly. The subtree at depth 43 on the active path is then

~~~text
depth 43    0
            |
depth 44    0
            |
depth 45    2
            |
depth 46    1
          / | | | \
depth 47  1 1 1 1 1
~~~

These are the complete child lists in this subtree. Older ancestors will not be read during the stretch we count. Let the common index be a general $n\ge2$ for the calculation starting at this diagram, and let the width of the bottom row be $m\ge2$. The depth numbers will still refer to the diagram.

## One leaf and its zero forest

Until the first depth-46 zero is consumed, a depth-47 atom 1 reads the empty depth-44 zero, and a depth-46 atom 1 reads the empty depth-43 zero. Each such atom turns into a path of three zeros.

The deepest zero disappears, leaving a zero with n children labelled zero. Denote the latter tree with i children by $Z_i$. If we follow one copy of the external parent at each return, clearing $Z_i$ costs

$$
S_0=1,\qquad S_i=1+nS_{i-1}.
$$

Indeed the first deletion makes n copies of $Z_{i-1}$. There are $n^i$ deletions at the root depth of these copies. Each such deletion leaves $n-1$ other copies of the external parent waiting on the left. Define

$$
Q=n^n,\qquad J=2+S_n=2+\frac{n^{n+1}-1}{n-1}.
$$

Thus a 1 costs J moves to get past on the rightmost continuation. It leaves $(n-1)Q$ waiting copies of its parent. The two extra moves were the expansion and the deepest zero deletion.

## First return

Clear all m original bottom atoms along the rightmost continuation. The $m(n-1)Q$ waiting copies at depth 46 all have root 1. Now the exposed 1 at depth 46 expands. Its deepest zero disappears. The n remaining zero children are removed from the rightmost copy one by one, adding $n(n-1)$ earlier siblings with root zero. Stop before consuming the depth-46 zero itself.

For $n=m=5$ this takes

$$
30+mJ+2+n=19\,577
$$

moves from the initial tree. The 62,500 earlier ones and 20 earlier zeros are checked against the direct run by [the replay](../hydra_wave.py).

## All branches of the last bottom atom

Now count from the diagram again. Follow the rightmost continuation past $m-1$ bottom atoms. The last original bottom atom on this path is special. No unprocessed original bottom atoms remain to its left **inside the current depth-46 parent**. We can therefore finish the entire family that this atom produces before touching a waiting depth-46 sibling from the preceding atom.

After two moves the last atom has become $Z_n$. Each of its Q root-depth deletions copies the depth-46 parent n times. On every resulting path the remaining zero forest is identical at that split. Consequently there are

$$
P=n^Q
$$

visits to the bare 1 at depth 46. Each reads the same depth-43 zero and costs J to clear, with Q depth-46 zero deletions. The changes to depth 44 do not affect these visits. The only other moves in this family are on zero labels.

Each depth-46 zero deletion adds $n-1$ earlier copies of the depth-45 parent under the depth-44 zero. That parent stays labelled 2. We have therefore added exactly

$$
(n-1)QP
$$

such children. The next waiting depth-46 sibling is the final extra copy left at the preceding bottom atom's last root-depth deletion. It is a 1 with one remaining child 1. Thus the active head is at depth 47. Its expansion reads precisely the depth-44 zero with those $(n-1)QP$ earlier children. This proves the claimed width on substituting five.

## At which move?

Index the Q root-depth removals of $Z_n$ on one path by $k=0,\ldots,Q-1$. The number of internal removals immediately preceding removal k is

$$
\sum_{i=1}^{n} [n^i\mid k].
$$

For $k=0$ all n summands contribute. To see the formula, unfold $Z_i$ into n successive copies of $Z_{i-1}$. A removal opening a group of $n^i$ terminal visits occurs at the first visit of each such group. This argument also works for composite n.

Before the kth removal there have been k splits along that path. There are $n^k$ copies of this portion of work. Including the terminal move by taking $i=0$, the cost of the entire zero forest down to the bare 1 visits is

$$
\sum_{k=0}^{Q-1}n^k\sum_{i=0}^{n}[n^i\mid k]
=\sum_{i=0}^{n}\frac{P-1}{n^{n^i}-1}.
$$

Each fraction is an integer geometric sum. Add the opening two moves, the bare visits, and the work up to the last original bottom atom. The second checkpoint on the actual run comes after exactly

$$
30+(m-1)J+2+\sum_{i=0}^{n}\frac{P-1}{n^{n^i}-1}+PJ
\quad(n=m=5)
$$

moves. This number starts with 746871559764019.

During these moves the only zeros at depths congruent to 4 modulo five are at depth 49 and duplicate a pure parent at depth 48. The [guard of note 325](325-boundary.md) has therefore still not fired. We know the first impure copy at that boundary occurs finitely far **beyond** this checkpoint. The theorem leaves open the computation after that copy.

## A growing lower bound beyond five

Let $n\ge5$ and consider the saturated core of any of the [six programs](321-domains.md) at input n. If it terminates, it must reach a frame at depth 44 with at least

$$
N=(n-1)n^n n^{n^n}
$$

earlier children at depth 45. The step formula above with $m=n$ is a lower bound on the number of moves in the terminating core. A divergent core has infinite length, with no width assertion.

To prove this, use the [waiting lemma](322-forcing.md). Keep a path of three zeros and the atom of height n. Await its activation at five. Observe the first 29 moves of the height-five calculation, keeping five copies whenever a zero repeats a parent. The 30th move consumes a zero at depth 48. This time keep **n** copies. We have exactly the diagram as a pattern with width n. All numerical indices available in the larger tree are at least n, so the entire finite calculation just proved can be followed as a subsequence, keeping n copies at every repetition. The exact equality at input five for D used no waiting assumption. For larger inputs the formula uses symbolic powers and need never be expanded.

One can also read a conditional output bound from this frame. Keep the path from the root to it and N earlier children, trim those children to leaves, lower every raw label to zero and use numerical index n throughout. By the [embedding comparison](321-domains.md) with ordered saved powers as in [note 316](316-projection.md), this only lowers the answer. The frame alone then reads $C_n^{[N]}C_n$, with index $n^{n^N}$. Each of its 44 ancestors applies the result to $C_n$, sending the index z to $n^z$. Restoring any saved outer powers and the extra final application for T preserves the lower bound. This deliberately discards all the positive labels in those enormous waiting families.

## Checks

~~~sh
python3 hydra_wave.py
python3 -m unittest test_hydra_frames.Wave
~~~

The first checkpoint uses direct tree steps. For the second checkpoint we evaluate the formulas with integer arithmetic. The tests execute the whole calculation on the diagram for index two and widths two through seven, checking the exact move, active head and multiplicity. For example $n=m=2$ takes 176 moves from the diagram and gives 64 earlier children. No run of 2,188-digit length was executed.
