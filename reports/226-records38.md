# Running records through 38 bits, with 616 programs still to place

The new [atlas](../results/records38/laws.csv) places **5,233 of the 5,849** outstanding 38-bit programs. Its highest new entry is [G629](225-changing-maps.md), eighth among placed laws. Seven older laws beat it at every sufficiently large budget. The [separate ceiling proof](84-ceiling38.md) protects the 37-bit champion even against the unplaced programs. It does not settle the rest of the order.

| Population | Placed | Open |
|---|---:|---:|
| Through 37 bits | 5,305,195 | 0 |
| Exactly 38 bits | 4,382,901 | 616 |
| Combined | 9,688,096 | 616 |

The [38-bit census](83-census38.md) established strict numericality independently. For every $n\ge0$, fully β-normalize $P\,C_n$ up to renaming without η. A literal $C_x=\lambda f z.f^{[x]}z$ costs $5x+6$ unshared BLC bits. Write $R_P(N)$ for the maximum cost on inputs zero through N. All order claims below concern sufficiently large N. We have no uniform numerical threshold for the comparisons.

The [starting list](../results/38/frontier.csv) excluded 4,377,668 sources already matched to a law. The [resolutions](../results/records38/resolutions.csv) and [remaining list](../results/records38/frontier.csv) partition the rest by one-based data row. Of those remaining, 319 originally had expressions, 297 lacked a formula and none came from the profile group. We now have inequalities on [223 unresolved branches](../results/records38/intervals.csv), 212 with both bounds. These are bounds on individual outputs for the indicated residues. They may precede the calculation of a running maximum.

## Three different ways to count

There are **7,362 laws** of eventual equality, **7,343 strata** after forgetting the order of recurring peaks and **7,253 layers** by longest strict chain. The distinction matters even with running records.

1. For a periodic law of period d, each branch here is eventually increasing or constant on its residue. For unbounded records, the last d inputs suffice once the finite prefix has been overtaken. For bounded records keep the greatest actual prefix or tail value. See [the prefix rule](54-records.md) and [the new cases](225-changing-maps.md). The formulas use increasing positive power operations and iterations with increasing clocks or the explicit parity arguments below. A notation like `k@-2` applies branch k with **every** input parameter evaluated at N−2.
2. Scan backward from the present within one period. Skip a branch if a more recent branch already has at least its undelayed key. Indeed the older formula at its own input loses to that newer formula evaluated at the same input, and that formula only increases. For the survivors use the shifted comparisons below. Repeat the resulting period to twelve coordinates, starting at residue zero. Twelve works for these data. It is not a proposed universal bound.
3. Two programs are equal in the atlas when their record vectors coincide. A beats B strictly eventually exactly when it wins on **all twelve** coordinates. For browsing, sort the coordinates of each law from largest to smallest and order those tuples lexicographically. Equal tuples form one stratum. Break that tie by the original vector for a unique ID. Strict wins survive this sorting, since coordinatewise strict dominance implies strict dominance of corresponding order statistics. The converse fails.
4. In [`dominance`](../records38.py) each law starts with a bit set for every earlier ID. In each column sort by value, intersect each mask with the set of laws in strictly smaller blocks, then admit the current equal block. After twelve intersections the bits are exactly the strict predecessors. Store each layer as a bit set too. The new layer is one plus the highest layer intersecting the predecessor mask, with empty maximum zero. This recurrence computes longest chain length by induction in ID order.

Of the 27,095,841 unordered pairs, **27,093,848** are strictly ordered, **1,871** trade wins and **122** tie on some residues with just one intermittent winner. [Masks](../results/records38/incomparable.csv) give every exception. The mask `BABABABABABA` means B wins at large even budgets and A at large odd ones.

## Four changes to the earlier ledger

Here and below G and C names in comparisons against the old branches refer to [37-bit reducts](../results/37/bounds.csv). Write $E(x)=n^x$, $T(j)=E^{[j]}(n)$, $F(x)=x^x$, $P=n^n$, $Q=n^P$, $p=\lfloor n/2\rfloor$, $r=\lfloor P/2\rfloor$, $m=n-1$. Subscripts on E,T denote a changed input. Branch numbers such as 143 refer to [old keys](../results/records37/branches.csv) divided by $10^{10}$. A suffix `+k` below adds k to the **integer key**. New keys generally multiply the old ones by 10,000 to leave room for insertions. The old files remain unchanged.

**G506.** [The two-step reduction](225-changing-maps.md) moves one member of old record 259 to 258. The odd state contains a constant wrapper, so its underlying exponent has not advanced. The other members keep their old laws. [Corrections](../results/records38/corrections.csv) override the [general ID translation](../results/records38/remap.csv).

**G562.** The same note gives the corrected two-step recurrence. Put $s=n^{n^2}$ and $J_x(y)=n^{xy}$. From the first pair onward write

$$
H(x)=J_x^{[x-1]}\big((J_x^{[x]}(n))^{n^x}\big),\qquad x=H^{[p-1]}(s).
$$

Even answers are $E(x)$, odd answers $J_x^{[x]}(n)$. They increase across the two parities. The list beats the single power, and completing the next pair already beats that list at the same input. Raising the input only helps.

For the comparison use the [list height lemma](76-lists.md). Here a pair costs $2x+O(1)$ ordinary power levels. For example $J_x^{[x]}(n)$ lies above $T(x)$, and an upper tower starting two steps above x maintains a square lead on a J step once its smaller argument is above $2x$. The middle exponent adds at most a bounded number of levels since for $y=J_x^{[x]}(n)$ we have $n^x\log_n y<y$. An initial upper tower of height O(1) from x itself suffices. Against a different round one may pay up to x extra levels to reach x from n. In particular starting above every fixed power of a competitor pays for any competing height $O(x_{\rm small}^3)$ and restores that same margin.

* Even budgets compare $p-1$ further pairs from P, s and Q in C158, G562 and C157. Their seeds are separated by every fixed power. The first heights of the competitors are respectively quadratic in P and linear in Q. The lemma preserves the gaps through the terminal E. Insert between keys 20410000010001 and 20410000010002.
* Odd budgets compare p rounds including the terminal list. C130 starts at P and spends cubic height. G562 starts at s and spends linear height. G416 starts at s too, but its first round has height $s^2+s-2$, far more than $2s+O(1)$ even after paying s steps for a change of base. This gives a power gap for every subsequent round, including G562's terminal list of length x. Insert between 20520000000006 and 20520000000007. See the [competing clocks](../results/records37/lists.csv).

**G593.** The [formula](80-tails.md) was right, its odd placement was wrong. Place $F^{[r]}(n)$ below $T(r+1)$, since $T(j+1)>F^{[j]}(n)^{2n}$ for $j\ge1$ by [the power comparison](46-order35.md). It still beats the preceding $O(n^{n-1})$ heights. The even answer $E(F^{[r]}(n))$ beats $T(r+1)$. The clock r increases by more than one, so both answers set records. Old records 3342 and 3343 trade wins.

**The delayed branch 143.** At age one its inner $m^m\sim P/(en)$ beats $n^{p+2}$ and loses to $n^{n-1}$. This puts the whole $E_m^{[2]}(m^m)$ above 138+2 and below 138+3, including the intervening C66 and G336 comparison from [note 72](72-wrappers.md). Thus old 261 and 262 both lose to 270, removing two false crossings. Apart from the relocation of G562 the replay requires exactly these three changes to the old pair masks.

## Checking the extra delays

The [earlier shift lemmas](55-shifts.md) still apply in gaps untouched by new insertions. Here are the extra checks for [`position` and `envelope`](../records38.py). Comparisons at a delay are needed only on the indicated residues.

* For any fixed age $a\le5$, putting $b=n-a$ gives $b^b\sim P/(en)^a$. Thus delayed 38 still beats $n3^n$, and delayed linear answers beat the new constant. For 143 at ages 1 to 3 the same estimate places them all in the gap above, in order of recency. Delayed 141 and 142 use $\lfloor m^m/2\rfloor$ and its successor inside $E_m^{[2]}$. They lie between ages two and one of 143.
* At odd n, delayed 89 has exponent $m^{2m}$ between $(3n)^n$ and $n^{2n-1}$ by ratios tending to infinity on either side. Delayed 138+2 has inner $m^{p+2}$ between $n^{p+1}$ and $n^{p+2}$, so beats C66 even allowing its extra factor n. At even n, delayed 64 uses $m^p$ between $n^{p-1}$ and $n^p$, still above C178's third-period low branch. Fixed factor gaps survive changing log base since $\log m/\log n\to1$.
* For 182+1 the delayed inner $m^{\lfloor m^2/2\rfloor+1}$ beats $n2^{n^2}$ and loses to the current quadratic-clock power. For 218+1 even two steps of delay leave $b^{\lfloor b/3\rfloor}$ above $2^n+1$ by [note 80](80-tails.md). Delayed 220, 220+1 and 223 lie above 219 but below the new $E^{[2]}(n2^P)$. After two logarithms their inner values are powers of m with exponents between $\lfloor m^m/2\rfloor$ and $m^m=o(P/\log n)$, whereas 219 uses $n^{n^p}$ after two logarithms.
* At even n the previous $p-1$ half clock plus one gives p. The delayed 443 through 446, in their original order, fall above every fixed tower and below $T(p)$. Even the largest $F^{[p]}(m)$ loses since $m\,m^m\sim P/e$ gives a square lead at the second step, propagated thereafter. Delayed 451 uses $p+1$ self-powers from m, above $F^{[p]}(n)$ by the extra step and below $T(p+1)$ by the same estimate. Similarly a one-input delay of 1609 or 1610 uses height $\sim P/(2en)$, above exponential word lengths and below $n^{n-1}$ by [note 73](73-transport.md).
* Let $g_b(x)=x^{bx}$. Delayed 491 at age two uses $F^{[n-2]}(n-2)$. It beats the n-step constant-seed orbits below 453. Spend two steps on the constant side first, then even $x\mapsto x^{x^2}$ loses to F starting with a cube lead, which persists. The upper bound $T(n-2)$ follows from the second-step square lead as above. The new $F^{[n-2]}(n)$ beats $nT(n-2)$ from the second step onward. The larger $g_n^{[n-2]}(n)$ loses to $T_m(n-1)$ by pairing the first step against two steps from m, then propagating a square lead. This preserves the older cuts starting at delayed 469. In 38-bit G928 the change from odd to even keeps the self-power count and raises the seed. The other change increases both. In 38-bit C85 the loss of one iteration is outweighed by the increase of $n^n$.

One close gap contains three delayed branches. Set $h=n-2$, $y=m^{m^2}$. The previous 523, 524 and 527 give, in order,

$$
(F^{[h]}(y))^{1/m},\quad F^{[h]}(y),\quad g_m^{[h]}(y).
$$

For 523 raise each state to the mth power. This conjugates $x\mapsto x^{x^m}$ to F. For 527 the first step produces y. The lower neighbor 463.0002 uses $z\mapsto nF(z)$ for $n-1$ steps from n. After its first step $nP$ is below $y^{1/4}$. One paired step gives a lead by more than the mth power since $y\log y\gg m(nP)\log(nP)$. Subsequent F steps preserve this margin against the extra factor n. For the upper neighbor 464 first use $g_m^{[h]}(y)<F^{[h]}(my)$ by $F(mx)>m g_m(x)$. Two steps of E from 2 give $n^{n^2}$, exceeding $my\log_n(my)$ by an unbounded factor. One paired E step therefore wins by a square, and that margin propagates. This accounts for all n steps of 464.

## Replay

Run from the repository root with assertions enabled.

```sh
python3 higher38.py
python3 records38.py
python3 -m unittest test_higher38 test_records38 test_synchronize38
```

The [branch formulas](../results/records38/branches.csv) and [comparison edges](../results/records38/certificates.csv) use the [insertion procedures and additional cuts](227-cuts38.md) and [synchronized loops](230-synchronize.md). Stream `for program, record in records38.members()` after `import records38` to recover each membership without a second copy of the large archives. The tests recount the stream by law and bit size, replay the masks, check the partition and compare the bit-set algorithm to direct pairwise calculations on a subsample. The older phase procedure also returned 16,350 signs among nearby formulas with no contradictory sign. That is a diagnostic on overlapping models. It does not independently prove their applicability. These are computer-assisted mathematical results with hand comparisons and inherited premises, without Lean verification.
