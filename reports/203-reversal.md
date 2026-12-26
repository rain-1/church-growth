# A finite induction on a moving pair of heights

Ten previously conditional programs in the [39 and 40 bit ledger](../results/ordinal40.csv) always return literal Church numerals. Use full β-normalization without η, $M=C_n$, $R a b=b a$, $I a=a$, $Z=C_0$, $K a b=a$. Put $X_0=M,\ X_{i+1}=R X_i$ and $Q(a)=a(K M)M$. Brackets denote composition powers. This is the complete list of tail calculations for $n\ge2$.

| Size and case | Expression |
|---|---|
| 39.139 | $b I Z$ |
| 39.224 and 40.158 | $b b M$ |
| 40.152 | $X_n^{[n]}p$ |
| 40.540 | Start at $X_{2n-1}$, repeat $y\mapsto y M y$ another $n-1$ times, then apply to M |
| 40.553 | $X_{n-1}(X_{n-1} M)M$ |
| 40.717 | $Q(p)$ |
| 40.722 | $Q(X_{n^2} M)$ |
| 40.723 | $Q(X_{n^n} M)$ |
| 40.724 | $Q(b M)$ |

Here $b=X_n M$ and $p=X_n^{[n]}M$. For 540 the first update on $R^{[n]}$ gives $X_n(R^{[n]})=R^{[n]}X_{n-1}=X_{2n-1}$. In 553, $X_n$ passes $X_{n-1}$ to the doubling operation. The two clocks in 722 and 723 are $M(M R)$ and $(M M)R$. The [source matcher](../strict_reversal.py) expands R in place and checks zero and one separately by full β-reduction.

The engine below proves the required **unbounded** calculations, with [two supplementary lemmas](204-reset.md) and [the odd branch of 540](205-odd.md). Inspect or replay it in [reversal_table.py](../reversal_table.py).

## Blocks

Use the [depth lemma](51-depth.md). A pair $(0,k)$ denotes $C_k$, $k\ge2$. A pair $(i,k)$ with $i>0$ denotes $X_i^{[k]}$ with $k\ge1$. Positive powers of an append have a single leading binder and a variable head with arguments. On an operand $(j,l)$ a numeral returns $(0,l^k)$ if j is zero and $(j,lk)$ otherwise. For $i>0$ repeat

$$ B\longmapsto B X_{i-1} $$

k times. This terminates by induction on the sorted pair of heights, largest first. The first recursive call changes $(i,j)$ to $(j,i-1)$. Any positive-height operator produces a result strictly below the maximum. Indeed, if the right argument was lower to start with then the first append involves two lower blocks. Otherwise it uses the positive right block on a lower argument. Subsequent copies act on lower blocks. This also proves that each recursive application requested during a repetition has a smaller sorted pair.

Keep indices and counts below 12 exact and use $12+(k\bmod12)$ thereafter. Products and powers respect this coding. Modulo three or four, a unit has period dividing two, and two copies of a nonunit already vanish at the corresponding prime power. Once a pair repeats in a trajectory we can use its period if the count is small, or if the preperiod is at most 12 and the period divides 12. Otherwise decline. The same test applies to appending I, Z or $K M$. A numeral applied to any of these gives that same argument. In a positive power, one append on I gives the child, one on Z gives I, and one on $K M$ gives M.

## Discover a formula, then check its induction step

A variable height $(i)$ stands for $i+3t$ with $t\ge0$. Both moving heights in a pair share t. The count codes are fixed. The search tries to prove the result height is constant or moves by the same increment. Here is the full algorithm.

1. For a call with no variable height, use the terminating block evaluator.
2. Otherwise translate all moving heights by the same multiple d of three so that the largest moving height is in $24,25,26$. Flat heights must be at most that large. Require every moving height to stay positive. Put this normalized row on a work list.
3. Compute the result of that row at $t=0,1$ with the ordinary block evaluator. Require a common count code and either equal heights or a rise of three. Translate the proposed output back by subtracting d from a moving height. If the original call starts earlier than the normalized row, check **each** missing initial value concretely.
4. For every row reached by the search, advance its moving arguments by three. Unfold one application by the block rules, using the same prediction procedure on every recursive call. Demand exact equality with the prediction on the advanced pair. Process every new row introduced, even by a cycle check. A resource limit or failed comparison withholds the proof.

Step 3 gives the base, and step 4 gives a proof simultaneously for all rows by induction on the **actual sorted heights**. Translation never authorizes induction at a larger actual pair. A normalized schema is being instantiated at the smaller pair required by the recursion. The period shortcut is valid for each t because the trajectory revisits the very same symbolic pair. The two samples are only a way of guessing the formula. The independent step check is crucial.

## Covering all inputs

Audit inputs two through 23 separately. For $24\le n_0<36$ use a single proof for $n=n_0+12s$. Replace a growing height starting at h by $h+3t$, covering all larger heights of the same residue. Heights tied by an offset use the same t. Independent calculations can use different t. For $n^2$ from six onward and $n^n$ from four onward, start at 30 plus the residue modulo three. These residues are fixed on each progression by parity and divisibility by three. All references to the input numeral itself use the count code. In residue eight we additionally restrict moving heights to at most $n^n$ and use [note 204](204-reset.md). Every actual top expression respects this restriction.

For 540, even inputs on the tail except residue eight reach an abstract fixed point after one further update. The checker verifies the next update, then reads out at M. In residue eight each update drops three levels until zero, verified on the first step, every positive multiple of three below 24 and the entire progression starting at 24. Since $2n-1$ is divisible by three in this branch and $3(n-1)\ge2n-1$, a numeral is reached in time. Later steps preserve it. For odd inputs from nine use [note 205](205-odd.md). Smaller cases use concrete block trajectories.

```sh
python3 reversal_table.py
python3 -m unittest test_census41_finish
```

The replay generates 852 induction rows across the 34 input classes, counting repeated rows in different classes separately. This proves universal numericality with the mathematical arguments above. It does not give a closed form for the enormous output indices.
