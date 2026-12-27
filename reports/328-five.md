# 328. What follows now that five terminates

The question was whether the enormous intermediate configuration in [note 326](326-wave.md) ever produces an answer. At five it does. We can now give a lower bound on that answer, and force the simultaneous snapshot in [note 322](322-forcing.md) without a termination hypothesis.

Use full β-normalization without η and $C_n=\lambda f x.f^{[n]}x$. Here are the six terms, with [encodings and domains](321-domains.md).

~~~text
H = λg a b y.y g g a b y
D = λm.m H m m m m
A = λm.m (m H m m m) m
B = λm.m H m m (m m) m
C = λm.m (m H m) m m m
S = λm.m H (m m) m m m
T = λm.m H m m m m m
~~~

**Theorem.** On $C_5$ every one of these programs returns a literal Church numeral $C_k$. With $E(x)=5^x$ and $N=12\,500\cdot 5^{3125}$, every result satisfies

$$
k\ \ge\ E^{[44]}\left(5^{5^N}\right)= E^{[46]}(N).
$$

The brackets mean iteration. This bound is deliberately conservative.

## Why all six have an answer

For D, the core is $X_5\,M\,M\,M$ with $M=C_5$, $X_0=M$ and $X_{i+1}=H X_i$. The raw tree is the path 0005. In A, B and C an extra zero child is attached to a parent at depth one, two or three respectively. All obey the [height-five theorem](327-reserve.md). In S the seed is $M M=C_{5^5}$. That theorem allows arbitrary positive seeds. T applies D's answer once more to M, which preserves numericality and can only increase the stated bound.

The same argument covers inputs one through four by decreasing the starting height. Thus any first positive failure of any of the six is at least six. D still returns the identity at zero, while the other five return $C_0$.

## How to get the output bound

For D, note 326 counts N earlier children waiting under a depth-44 node. They all have root label 2. For the other five cores the waiting argument there forces at least that many, since the index at every repetition is at least five. Termination now supplies the hypothesis of that argument.

Retain the path down to that node, trim N earlier children to leaves and discard other branches. Lower all retained labels to zero and indices to five. The pruning comparison in [note 321](321-domains.md) with the numerical readout of [note 316](316-projection.md) can only decrease the answer. In more detail, following matched heads preserves the embedded tree, retaining just the required copies at a zero. A matched saved power has at least the smaller index, and any extra saved powers are nondecreasing. All indices are positive.

The depth-44 frame now reads $M^{[N]}M$. Left application of M maps index z to $z^5$. Starting at five, N iterations give $5^{5^N}$. Each of the 44 remaining ancestors instead applies the accumulated numeral to M on the right, mapping z to $5^z$. This proves the bound.

For D the step count through the second checkpoint from note 326 remains an exact intermediate count. The new proof gives neither the exact final answer nor the final number of raw moves. These lengths also differ from counts of individual β contractions.

## The conflict is real

The waiting lemma from note 322 now applies to the actual input-five computation. Its 60-node pattern really must occur as an ordered subpattern, and the nine observations for the seven-ancestor contradiction must also occur. The latter need not share one snapshot. Thus the old window test fails even on an execution we know terminates. The new proof succeeds with just three ancestral labels in the table because it changes how priorities are paid for during a copy.

## Scope through 100 bits

The marked grammar of [note 321](321-domains.md) has 2,684,605 open two-copy programs with just one input leaf in their initial left run. For each of them the initial height at input n is exactly n. Collapsing the input-only subterms gives arbitrary positive seeds, extra numerical branches and possibly additional final applications to positive numerals. The proof covers all those programs on inputs one through five. One argument covers all 2,684,605 programs. The programs with two initial leaves retain the old lower bound of two inputs, and those with more retain one. These counts do not answer totality.

~~~sh
python3 hydra_frontier.py
python3 hydra_forcing.py
python3 hydra_wave.py
python3 -m unittest test_hydra_reserve test_hydra_phase test_hydra_forcing test_hydra_frames
~~~

The [frontier tool](../hydra_frontier.py) now checks the new table before reporting the improved prefix. The forcing and counting scripts still check the finite witnesses and arithmetic separately.
