# 372. Equal cycle types, different exponential heights

Here are two 68-bit programs with the same arity, the same copy count and the same cycle type. Both use $P=\lambda m.m\,H\,m\,m\,m\,m\,m$.

~~~text
H₂ g a b c y = y g b a c y
H₃ g a b c y = y g c b a y
~~~

Both permutations are single transpositions. The second program's normal form eventually exceeds the first program's even when the first is allowed **any fixed polynomial increase in its input**. Both normalize on every Church input. Neither returns a numeral beyond input one. These are one-copy relatives of arity four. The [open three-copy swap](369-copies.md) has the same bit budget and arity three.

Use full β-normalization without η and measure **unshared BLC bits**. Write $e_0(x)=x$, $e_{j+1}(x)=2^{e_j(x)}$. On input $C_n$ write $S(n)$ for the size of the resulting normal form.

**Theorem.** For every one-copy permutation accepted by the [countdown theorem](367-countdown.md), let s be the smallest position other than 1 in the cycle containing position 1. There is a constant k depending only on the permutation such that eventually

$$
                 e_s(n)\ \le\ S(n)\ \le\ e_s(n^k).
$$

Thus every distinct s determines a strict order, also for running maxima. The theorem allows ties and crossings within a level. All levels here are elementary. This separates growth under polynomial changes of input, without claiming different transfinite indices.

At any fixed $d\ge4$ the transpositions $(1,s)$ for $2\le s\le d-1$ realize all $d-2$ heights at the same bit cost. One can tell them apart by looking at the **positions** in the cycle. Its length is always two.

## Counting the sweeps exactly

Recall the setup of [367](367-countdown.md). With $d-1$ slots, f sends an old position to its new one. The cycle of 1 has length $\ell>1$. Positions $2,\ldots,s-1$ belong to disjoint orbits of $f^\ell$. The base and starting height here both equal n. At each checkpoint the spine is

$$
               M\,M\,D_1\ldots D_{d-1}\,M,\qquad M=C_n.
$$

While the first $i-1$ slots are M, the prefix before slot i is a numeral of index $Q_i$, with $Q_1=n^n$, $Q_{i+1}=n^{Q_i}$. The first occupied slot i below s emits $Q_i-1$ copies of itself into the next position and starts a descent. An i-event includes that restart and all resulting lower-slot work. An i-sweep processes all the i-events until slot i too is empty. Let $L_i$ count events in the initial i-sweep, after the preceding sweeps and before any higher events. It excludes later repetitions inside higher sweeps.

The digit counter at level one gives

$$
 L_1=n^{\lfloor(n-1)/\ell\rfloor}-1.
$$

Index each event by the number j of events **remaining**, including that event. Let $\delta_i(j)$ count the rotations during this event. Write $\nu_b(j)$ for the largest r such that $b^r$ divides j. Then

$$
 \delta_1(j)=\ell(1+\nu_n(j)),\qquad
 \Gamma_i(j)=\sum_{u=1}^{j}\delta_i(u).
$$

The second expression counts rotations from this event to the end of its sweep. For $i+1<s$, list in increasing order the indices $j_1,\ldots,j_p$ for which $\Gamma_i(j)$ is divisible by the cycle length of position $i+1$ under f. These are exactly the frames that rotate back into the active position. The entire next level is given by

$$
 L_{i+1}=Q_i^p-1,\qquad
 \delta_{i+1}(u)=\Gamma_i\!\left(j_{1+\nu_{Q_i}(u)}\right)
 \quad(1\le u\le L_{i+1}).
$$

To prove this, use the replay of a saved argument in 367. Initially each of the p eligible frames appears $Q_i-1$ times, lowest index on top. Popping frame $j_r$ costs $\Gamma_i(j_r)$ rotations. It restores exactly $Q_i-1$ copies of every eligible frame of lower index, with the lowest on top. This is a base-$Q_i$ countdown with p digits, even when some of the original indices were skipped. At value u it acts at the lowest nonzero digit. If $p=0$ the sweep is empty.

In particular $L_{i+1}\le Q_i^{L_i}-1$, with equality for the transpositions above since all intermediate positions are fixed. For examples with height and base varied independently as in 367, at base two and height three the order $(1,4)$ has successive lengths $1,3,4095$. At base two and height five the order $(1,3)$ with slot two fixed gives $3,63$. Putting slot two on a separate three-cycle gives $3,3$ instead. Of the rotations $2,6,8$ only six returns the frame.

## Bounding the normal form

For fixed i, $Q_i$ and $L_i$ are bounded by $e_i(n^{O(1)})$. The initial bounds follow directly. For the inductive step take a binary logarithm and use $\log_2(L_{i+1}+1)\le L_i\log_2 Q_i$. Products and fixed sums at a given positive exponential height are absorbed by increasing the polynomial at the top.

The total number of restarts including all nested work is at most

$$
                    \prod_{i=1}^{s-1}(1+L_i)-1.
$$

Indeed every higher event replays at most a suffix of the preceding sweep. The first step diverts a push, and the rest of the lower work follows the same sequence. Counting the higher event itself as one extra step gives this product bound by induction. A skipped frame never lengthens a sweep.

Count symbols in the unshared checkpoint data, treating each $X_j$ as one symbol. The first descent writes $O(n^2)$ wrappers. Each restart copies one slot at most $Q_{s-1}$ times and adds $O(n^2)$ wrappers, since all exposed labels are at most n. The constant may depend on d. Thus the binary logarithm of the final checkpoint size is bounded by

$$
 O\left(\prod_{i<s}(1+L_i)\cdot\log_2(Q_{s-1}+n^2)\right)
       \le e_{s-1}(n^{O(1)}).
$$

For all $n\ge\ell$ the first occupied slot at the end is s. The last numerical prefix iterates that slot $Q_s$ times. Its outermost operator has exactly one supplied argument before iteration. The trailing operands still leave $s-1$ binders. By the grammar in 367 every operator is underapplied. Each supplied argument appears **exactly once** in the neutral body. Opening the wrappers therefore preserves every inserted copy, and there are at least $Q_s$ symbols in the unshared normal form. Conversely expanding any atomic $X_j$ costs only $O(n)$ bits for fixed d, since one copy of the preceding level is used and $j\le n$. Multiplying the checkpoint bound by $O(n)Q_s$ suffices. Together with $Q_s\ge e_s(n)$ this proves the theorem.

For two heights $s<r$, $e_r(n)$ eventually exceeds $e_s(p(n))$ for every fixed polynomial p. The same upper bound, enlarged to absorb a finite prefix, controls each running maximum. The lower bound holds already at the current input.

## Atlas and replay

The [earlier permutation table](../results/hydra-permutations.csv) already contains the required statistic in the column `return_slot`. Its 113 applications through 100 bits split as follows.

| Exponential height | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|
| Programs | 76 | 25 | 8 | 4 |

[The comparator](../hydra_tiers.py) recognizes the sufficient condition, compares distinct heights, and computes exact sweep lengths within a user-specified expansion budget. A budget overflow has no bearing on the proof. [Tests](../test_hydra_tiers.py) compare the rotation arithmetic to explicit stack replay, including two independent moving stacks. The bounds are handwritten.

~~~sh
python3 hydra_tiers.py
python3 -m unittest test_hydra_tiers
~~~
