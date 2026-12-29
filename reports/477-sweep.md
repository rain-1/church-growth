# 477. All thirty 57-bit candidates settled

**28 normalize below w218. Two reach a lambda but have no full normal form.** None beats the [published 61-bit program](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions), so none beats [our stronger 61-bit witness](383-triple.md) either.

The [updated table](../results/review57.tsv) preserves the row numbers of the [352 original residuals](../results/orders60.tsv) from [464](464-orders.md). Each row includes the BLC literal, its status and the report identifier. A blank length means this table makes no exact size claim. Throughout we score unshared BLC syntax after full β-normalization without η. The table combines handwritten mathematics with computational checks. No Lean certificate is claimed.

## What this rules out

Let $M=\lambda f x.f(f x)$. Form $T=\lambda g f y.t$ with t any of the 120 permutations and binary bracketings of g, f, y, M. Among closed programs **through 57 bits** that can expose any such T by a sequence of closed β-contractions, none beats w218. This combines the new table with the backwards argument and the previous eliminations in 464. The restriction on the history concerns only which sources the search covers. Full normalization of the selected programs permits arbitrary β-contractions.

The restriction matters. A program may use a repeated parameter, assemble an operator using open redexes or implement a different rule altogether. For instance [the 51-bit program](466-ladder.md) repeats its last parameter. We have no exhaustive result for unrestricted 57-bit programs.

## Where the proofs came from

Every remaining source is $(\lambda x.x x)L$. The first column counts data rows from one, omitting the TSV header.

| Rows | L | Reason |
|---|---|---|
| 1, 3, 7, 8 | $\lambda x.x(x T)$ | [Cache variable-headed results by their behavior](471-first.md) |
| 2 | same | [Exclude one exceptional result shape before the last two calls](471b-second.md) |
| 4, 6 | same | [Simulate Melo and Flip with extra binders](471-first.md) |
| 5 | same | [Decrease a multiset, allow one reset, then decrease again](472b-multiset.md) |
| 9–12, 14 | same | [Merge rigid variables while retaining exact node counts](472-second.md) |
| 13, 15 | same | [Reduce compositions by nesting depth](472-second.md) |
| 16, 17 | $\lambda x.x(T x)$ | [Turn the result into powers of neutral terms](473-third.md) |
| 18–23 | $\lambda x.x T x$ | [Close continuation stages and compare numerical iterations](473-third.md) |
| 24–26, 28, 30 | same | [Compute lengths by counting the effects of new binders](474-lengths.md) |
| 27, 29 | same | [Find an infinite family of repeated subproblems](475-growth.md) |

Two pairs capture the range of behaviors. Rows 2 and 18 use **the same operator** $T g f y=y(f g)M$. One wrapper leads to a finite tower of stages. The other needs an invariant on which results those stages can return. In rows 26 and 28 rebracketing $f(g M y)$ to $f(g M)y$ changes fifteen doublings into fifteen squarings. The resulting bit lengths are $20+5\cdot2^{31}$ and $19+5\cdot2^{524288}$.

## How much transfers automatically?

[Backward occurrence counting](476-weights.md) gives exact lengths on nine of these thirty and 112 of the other 322 programs. It does not need a recognizer for T. The counts below are relative to the **original residual table**.

| Bits | Before | Exact lengths by 476 | Additional normalizations | No full normal form | Still open |
|---:|---:|---:|---:|---:|---:|
| 57 | 30 | 9 | 19 | 2 | 0 |
| 58 | 44 | 17 | 0 | 0 | 27 |
| 59 | 107 | 31 | 0 | 0 | 76 |
| 60 | 171 | 64 | 0 | 0 | 107 |
| **Total** | **352** | **121** | **19** | **2** | **210** |

## Replay

From the repository root, with Python 3.15.3 in the recorded run,

~~~sh
for f in first57 continuation57 second57 fifth57 third57 last57
do
    python3 -BO "$f.py" || exit 1
done
python3 -BO -m unittest -v test_weight57 test_short60
python3 -BO weight57.py > /tmp/weight57.tsv
diff -u results/weight57.tsv /tmp/weight57.tsv
python3 -BO review57.py > /tmp/review57.tsv
diff -u results/review57.tsv /tmp/review57.tsv
~~~

[Recorded output](477-replay.txt) · [Weighted results](../results/weight57.tsv) · [Combined table](../results/review57.tsv)

The [table builder](../review57.py) checks coverage, joins the saved scores and records the handwritten conclusions by row. It does not check the mathematical inductions. To repeat the original selection, use [464](464-orders.md#replay). To list only the outstanding BLC sources use the following command.

~~~sh
awk -F '\t' '$5=="unknown"{print $1, $2, $4}' results/review57.tsv
~~~
