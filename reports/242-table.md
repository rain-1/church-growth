# A finite proof through height 32,768 and four more normalizing programs

**Row 38 returns literal Church numerals through input 32,768.** The [new checker](../feedback_table.cpp) proves this by a finite application table with unbounded counts. It also checks the [neighbour conjecture](241-neighbours.md) independently of the final output test. The uniform strictness question remains open.

Use $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{i+1}b=(b X_i)((X_i b) X_i)$, full β-normalization without η and brackets for composition powers. The [source audit](../feedback_family.py) finds exactly five members of the grammar in [the open ledger](../results/strict42-next.csv). Here are all five β-simplifications.

| Bits | Row | Applied to M | Proved numerical through input |
|---:|---:|---|---:|
| 42 | 38 | $(X_n M)((M X_n)M)$ | 32,768 |
| 43 | 392 | $(M X_n)M$ | 32,768 |
| 43 | 762 | $X_{n^n} M$ for positive n | 5 |
| 43 | 789 | $(X_n M)M$ | 32,768 |
| 43 | 912 | $(X_n M)((M X_n)M)$ | 32,768 |

**All five have a full normal form on every Church input** by [the block argument](239-feedback.md). This extends the earlier normalization result for the 42-bit program. Inputs zero and one are checked separately on all five original sources. In row 762 the actual height clock is $M M$, so it would be unsafe to substitute an arithmetic convention for $0^0$. The finite proof for that row uses the seed argument below. No row has been marked universally numerical in the census.

## A table with just two multiplicities

First take $n\ge H\ge2$ and consider heights through H. Numerical blocks have index at least n with n's parity. A positive-height operator is either one copy of $X_i$ or a composition of at least n copies with count parity equal to that of n. Every application gives a long count. At a positive operator the height drops below the maximum. These facts are proved in [note 239](239-feedback.md).

At each new maximum m, first compute a single $X_m$ on every lower block. This takes four lookups at smaller maxima. Then compute long powers on those operands. Finally, in increasing order of $i=1,\ldots,m$, compute single and long actions of $X_i$ on height m. The single call needs the two directions of the pair $(i-1,m)$, already available, and applications of their results. For $i=1$, the numerical child can preserve m, so one further call on the child uses the known numerical column at m. The table checks the strict drop and the parity of the answer at every single step.

To execute a long power, after the first step keep just the current height. All further states have long counts. If the next height equals the present or the previous one, the trajectory has entered a cycle of length one or two. When the current position k is at most m, every permitted long count is at least k. Select the current state for matching parity and the next state otherwise. This is valid for every represented count by induction on the single transitions. A missing dependency or a longer cycle gives no answer. The checker requires no missing cells, a numerical result for every $X_i N$ on a numerical block N, and both diagonal entries $X_i X_i$ and $X_i(X_i^{[q]})$ numerical for long q.

## A stronger seed lemma

**The numerical column at heights through H actually holds for $n\ge2$ with $H\le n^n$.** This is why we can use the table at height 3,125 with seed five. We must justify any use of an iteration shortcut where the count could now be just n.

Call a count at least $n^n$ of n's parity strong. Every application to a block by a **positive-height** operator produces a strong count even with the smaller seed. To prove this, use the same staged height induction as in note 239. In any application of blocks a numerical result has strong index. For a numerical operator and numerical operand this follows from exponentiation. For a positive operator consider a single copy and write

$$Y=X_{i-1},\quad U=B Y,\quad V=Y B,\quad W=V Y,\qquad X_i B=U W.$$

If U is numerical its index is strong because it was itself produced by application. Thus $U W$ has strong count whether it multiplies or exponentiates. If U is positive, the smaller application yields a strong count by induction. Repeating single actions retains the bound. Here the induction concerns the actual finite terms, before any use of the table.

Transfer the table in increasing order of the maximum height m. Interpret positive long blocks as strong and the numerical column as any numerical index at least n with n's parity. First prove that $X_m$ acts numerically on **every** such numeral $C_k$. For $m=1$ this is direct. Otherwise,

$$X_m C_k=Y^{[k]}((Y C_k)Y),\qquad Y=X_{m-1}.$$

By the lower column, $Y C_k$ is numerical, and by the preceding count lemma its index is strong. The argument to $Y^{[k]}$ is therefore a strong power of Y. The first copy of Y gives a numeral by the lower diagonal. The remaining copies act numerically. **This step works even with only k copies**, so no large-count shortcut was used on a short count.

To transfer the remaining entries, a single $X_1$ on a positive block B gives $B M(M B M)$. Both parts are numerical by the columns just established, including the column at m. The table also gives height zero here. For $i>1$ and B positive, both Y and B are positive, so U and V have strong counts. Then W also has strong count, either by positive action or because V is a strong numeral. All positive intermediate blocks passed as long therefore meet the actual iteration threshold H. The table's single steps and period skips follow in the same order as before, giving the required diagonals at m. This proves the transfer. Applying it with $H=n^n$ handles row 762 up to five. Six would already require height 46,656 by this method.

## What was measured

For each even z from 2 through 32,766, both count parities gave the same height r for $X_z X_{z+1}$. It was $z-5$ for multiples of six and $z-1$ otherwise. The table also verified $X_z$ on a long block at r returns height r. These are precisely the two checks for the [sufficient neighbour condition](241-neighbours.md) in the original regime $n\ge H$. We have no proof of that pattern at every height.

| Count parity | Largest step at cycle detection | Two-cycle detections | Unresolved | Stored pairs |
|---|---:|---:|---:|---:|
| Even | 5,608 | 16 | 0 | 4,383,055 |
| Odd | 244 | 127 | 0 | 7,732,623 |

The checker compresses the table after **computing** each new layer. For each pair of height residues modulo six and each pair of flags, it reads a sample at $120\le i<126,\ 150\le j<156$. It predicts zero, an offset from i for nonzero results below 135, or an offset from j otherwise. A chunk of 32 consecutive smaller heights can be discarded only when both argument orders and all flag choices agree exactly with this formula. Future calls can reconstruct every discarded entry. A bad prediction only costs memory.

The exceptions have a striking distribution. Among pairs with **both heights at least 160**, the even table had no exceptions. In the odd table 455,334 unordered pairs had at least one exception. The nearest had height difference **523**. Thus a prediction fitted on a six-by-six square can look perfect near the diagonal and still fail far away. This observation is bounded by the scan. The formula has no unverified role in the proof.

## Reproduction

```sh
python3 feedback_family.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic feedback_table.cpp -o /tmp/feedback-table
/tmp/feedback-table 32768
python3 -m unittest test_feedback42 test_feedback_table
```

The tests compare every cell through 180 to the independently implemented [set-valued evaluator](../feedback42.py) under both count parities, including the first compressed layers. The C++ checker also passed address and undefined-behavior checks through 1,024. The mathematics is handwritten with computational checks. There is no proof-assistant verification.
