# 341. Input nine, the displaced counterexample and 6,087,049 positive domains

**Theorem.** Under full β-normalization without η, the following six programs return a positive literal Church numeral on **every positive input**. D returns the identity at zero, and A, B, C, S and T return $C_0$ there. Thus the five 65-bit programs are strict Church functions. There is no first positive failure.

~~~text
H = λg a b y.y g g a b y
D = λm.m H m m m m
A = λm.m (m H m m m) m
B = λm.m H m m (m m) m
C = λm.m (m H m) m m m
S = λm.m H (m m) m m m
T = λm.m H m m m m m

D in BLC
0001010101011000000000010101010110111101111011101101010101010
~~~

Write $C_n=\lambda f x.f^{[n]}x$, $X_0=C_n$, $X_{a+1}=H X_a$. D at a positive input starts with $X_n C_n C_n C_n$. Use the [all-height proof](340-paths.md) with $d=3$. The [other five cores](321-domains.md#the-sandwich) insert extra numeral leaves, replace the seed by $C_n C_n=C_{n^n}$, or add one more application to $C_n$. The tree theorem permits arbitrary positive numerical leaves, any positive seed and any positive finite multiplicities. Applications of positive numerals give positive numerals. Direct substitution at zero gives the stated boundary answers. [The BLC strings for all six](321-domains.md) and their ordinary expressions are compared by the tests.

## Can the obstruction at nine occur?

There are three different questions here. The exact tree from [note 339](339-eight.md#a-tight-example-and-a-limitation) is impossible on D at nine. Its local pattern **does** occur deeper down. And the amount of credit attached to the pattern depends on its history.

Recall the raw rule. The root has depth zero, a label a denotes $X_a$, and application appends the operator to the operand. At the rightmost leaf delete a zero and repeat its residual parent nine times, except at depth one where we save the outer application. A positive a inserts the two labels $a-1,a-1$ over a copy of the third ancestor without its last child. Copied vertices move down five levels.

### The original depth is impossible

The example has a zero w at depth 6. Its earlier child 2 has two children labelled 2, each with a child 8. The later child of w is a 2. Thus it requires an eight at depth 9 with a two as parent.

The first move on D changes the path $0009$ to $000880$. All subsequent labels are at most eight. Every eight at depth $4\bmod 5$ has an eight parent and every proper descendant of that eight is labelled zero. At the first move this holds. No subsequent decrement creates an eight. Repetition and copying within an earlier subtree preserve both properties. Such an eight cannot itself be the root of a trimmed copy, since that would require a positive descendant. A parent cannot fire with the eight still present, and operations in an all-zero forest preserve it. This proves the invariant. In particular it excludes even an ordered subpattern at the stated depth.

### The same fork occurs at depth 15

Use the [waiting lemma](322-forcing.md#the-waiting-lemma). Retain the root, edges, labels and sibling order, allowing extra children. To observe a move at a chosen position discard its descendants and any later siblings along the path in the pattern. In the actual calculation follow the rightmost copy whenever an ancestor repeats. No intervening step can remove the position before it acts. Since we have proved termination, it must be exposed, and we can wait through the decrements there down to any chosen smaller label. A zero lets us retain any number of copies from one to nine.

Starting with $0009$, read the last digit of each request as the label to await and the preceding digits as the depth. Retain nine copies at zeros in this first part.

~~~text
39 50 46 55 64 91 113 140 130 120 131
~~~

Some checkpoints on the retained rightmost path are

| After request | Labels from depth zero | What has been retained |
|---|---|---|
| 50 | 00088 | Eight earlier children labelled 8 at depth 4 |
| 64 | 0008543388 | A copy of the depth-3 eight with earlier children |
| 91 | 000854338003 | A 3 below two zeros |
| 113 | 000854338002288 | An eight below two twos |
| 120 | 000854338002288 | The intervening zeros have repeated three successive parents |
| 131 | 00085433800220002288 | The repeated branches have entered a copy |

Select the stem $000854338002200$ at depths 0 through 14. It leads to this exact ordered **pattern**.

~~~text
depth 15       0
              / \
depth 16     2   2
            / \
depth 17   2   2
           |   |
depth 18   8   8
~~~

Continue with the following nine observations. The last row gives how many copies to retain at zeros.

~~~text
depth     16  18  17  17  16  16  16  16  17
label      2   0   1   0   1   0   1   0   2
retain     -   2   -   2   -   2   -   1   -
~~~

The last 2 reads its third ancestor at depth 14. A copy of the old branch at depth 16 appears at depth 21. This is the same transfer that broke the fifth bound in the synthetic example. These twenty observations occur as a subsequence. Neither their spacing nor absence of extra siblings is asserted.

### Why the paint matters

Give the retained pattern fresh minimum paint under the old $h=9$ rules. Prune to each requested leaf, using just the listed multiplicities. The [replay](../hydra_nine.py) reproduces the failure at depth 21. The reserve has $K=2$ and the earlier eight exceeds $K+5=7$. The new path proof handles this very same experiment.

Here is the first step of the new calculation on that pruned pattern. From depth 14 the earlier eight at depth 18 is four edges down. It contributes $10\cdot8-3\cdot4=68$. From w it contributes 71, and from the active 2 it contributes $80-4-9=67$. These are the three field maxima. After scaling by ten the required inner paints are 680, 710 and 670. The inherited charge raises the last outer to 703. We spend 680, leaving the decreased head with outer 702 and inner 679. Even at birth the reserve has already accounted for the distant eight.

There is also a useful **negative** result about carrying the old paint along the actual observations. Suppose the old compiler of [note 338](338-bands.md) has remained valid through these moves. Look just after request 120, before waiting for 131. The eight at depth 13 is a child of the two at depth 12 and a grandchild of the two at depth 11. Both inner paints at 11 and 12 cover its price, hence are at least $8L$ with $L=1000$. They cannot decrease while we wait for this eight to act at one. Both ancestors stay in place, or are repeated with their paints.

When the one fires at depth 13 its outer paint is at least $8L-9+1$ by inheritance. Thus the spent minimum is at least $8L-8$ and the new second link at depth 14 has inner paint at least $8L-9$. It keeps that paint while we wait for the first 2 at depth 16. If this 2 creates a gap, the spent minimum is exactly the grandparent's inner paint by the [birth argument](339-eight.md#birth). The new ceiling is therefore at least $\lfloor(8L-9)/L\rfloor=7$, and surviving copies of the gap cannot lose credit.

So this particular way of producing the fork cannot produce the old **cheap** gap with it. The finite replay starts over from a pruned tree and loses that information. This does not decide whether some different history breaks the legacy auditor on D at nine. The all-height proof requires no hypothesis about that auditor.

## A 369,693,110-digit lower bound on a width

The [wave argument](326-wave.md#a-growing-lower-bound-beyond-five) is now unconditional for every $n\ge5$ on all six programs. In particular at nine put $Q=9^9=387420489$. A frame at depth 44 has at least

$$
N=8Q\,9^Q
$$

earlier children. The integer N has **369,693,110 digits**, starting with **1326914471814096**. If the answer is $C_k$, then $k\ge E^{[46]}(N)$ with $E(x)=9^x$.

Here is the calculation in outline. Wait for the head of height five and follow its 30-step pattern, retaining nine copies at the last split. In the last bottom atom's family each path crosses Q zero deletions at the atom's depth, each making nine copies. This gives $9^Q$ visits to a bare one, each of which contributes Q more zero deletions one level up. Each leaves eight earlier copies waiting. The lower bound on k follows by retaining just the path and those children, erasing other branches and lowering the retained labels to zero. This projection gives two exponentiations at the frame and another 44 above it.

The code uses repeated squaring with intervals $[l,u]10^s$. After each multiplication divide out a power of ten, rounding the lower endpoint down and the upper one up. At 48 significant digits the final endpoints for the width bound are

~~~text
132691447181409603432636830832414887586183296896 × 10^369693062
132691447181409603432636830832414887586196590922 × 10^369693062
~~~

Both certify the stated digit count and leading digits. This counts a lower bound on the width of one intermediate tree. The growth rate of the output function relative to ordinal hierarchies remains to be determined.

## Reopening the 100-bit catalogue

The grammar of [note 317](317-census.md) has one distinguished leaf $H_{d,c}$ and otherwise only the input variable m, all under one outer binder. Here $d\ge3$ and $H_{d,c}\,g\,a_{d-1}\cdots a_1\,y=y\,g^{(c)}\,a_{d-1}\cdots a_1\,y$ where the superscript means c consecutive arguments g. This is a count by syntax in that grammar.

For $c=d-1$, follow the path from the marked leaf to the outer binder on a positive input. Pure input subtrees have positive numeral values. An initial run of operators on the left composes powers, so the first right argument gives $X_t$ for some positive t and a positive seed. Subsequent applications on the left add numerical children, while each application on the right makes a new numerical root. After d more right arguments this is a saturated tree, whatever t was. [Note 340](340-paths.md) applies, and the remaining applications combine positive numerals. This decides the entire previously open positive class with $c=d-1$ at every bit length. The existing zero calculation decides strictness independently.

Here is the change through 100 bits, calculated by the marked-path recurrence and checked against every row of the previous ledger.

| Operator | Newly strict | Newly positive everywhere above zero, identity at zero | Total settled |
|---|---:|---:|---:|
| $H_{3,2}$ | 2,102,080 | 3,980,294 | 6,082,374 |
| $H_{4,3}$ | 1,942 | 2,733 | 4,675 |
| **Total** | **2,104,022** | **3,983,027** | **6,087,049** |

Of 938,793,689 sources, 610,253,317 have the wrong shape at positive inputs, 110,375,825 are strict and 218,038,424 are numerical at every positive input with identity at zero. The open positive count falls from **6,213,172 to 126,123**. Of these, 49,214 pass the zero test and 76,909 fail it. There are 125,971 with $H_{4,2}$ and 152 with $H_{5,2}$.

The first positive-domain holdout is now a **76-bit strictness candidate** in the grammar. It has a numeral at zero.

~~~text
J g a b c y = y g g a b c y
λm.m J m m m m m
0001010101010110000000000001010101010110111110111110111101110110101010101010
~~~

For this next term the obstruction to the same path proof is precise. With two copies and four ancestors, the first link would need one upward step to cost strictly more than two down steps and three upward steps to cost strictly less than two down steps. An increasing upward cost cannot do this. That comparison leaves the actual domain open.

## Reproduction

~~~sh
python3 hydra_nine.py
python3 hydra_frontier.py
python3 hydra_programs.py --census 100 --audit 84
python3 -m unittest test_hydra_paths test_hydra_programs test_hydra_phase test_hydra_bands
~~~

[Pattern and interval calculation](../hydra_nine.py) · [Path proof compiler](../hydra_paths.py) · [Updated classifier](../hydra_programs.py) · [New ledger](../results/hydra-programs.csv) · [Archived ledger](../results/hydra-programs-317.csv) · [Regression tests](../test_hydra_paths.py)

The tests replay prefixes for all 32 repetition supports at nine and all six starting shapes at common multiplicity nine. They check the old and new proofs on the projected fork, compare small width intervals with exact integers, regenerate the ledger and reconcile the changed columns. The separate 84-bit enumeration is the earlier control for $c\ge d$. The all-input result is a handwritten proof. These finite checks neither formalize it in Lean nor run the full input-nine computation.
