# Counting letters in a word applied to itself

Take full β-normal forms without η on Church inputs M=Cₙ. Score Cₖ by its unshared 5k+6 bits. We compare the greatest score through budget n on the tail. Two programs in [the frontier](../results/37/frontier.csv), rows 3046 and 3047, differ by the direction of one composition.

    C106    0001010110000110100000011100111101010
    C107    0001010110000110100000011110011101010

    A b f = b (M f)             B b f = M (b f)
    W₀ = A or B                 Wᵢ₊₁ = Wᵢ Wᵢ
    answer = Wₙ M

[Note 65](65-census37.md) proves numericality. Here is a way to compare the outputs **without constructing even the third word**. On the tail C106 lies between branches 508 and 508.0001 of [the previous edition](../results/final36/branches.csv), with branch keys divided by a million. C107 beats branch 512 and loses even to the new row 2563 just below 513.

## A weighted count

Take n large. Write W as a composition word, leftmost letter on the outside. On a word argument M repeats the word n times, A appends M, B prepends M. On a numeral with index x, M gives index xⁿ and A,B both give nx. Write a for the number of A or B letters, m for the number of M's, and

    r(W) = sum over non-M letters of n^(number of M's to the left).

Apply W to W, processing operators right to left. Every original letter gets copied n^m times. Every newly introduced M gets copied by precisely the M's to its left. Hence

    a' = a n^m                  m' = m n^m + r(W).

On input M the index is n^(n^m+r(W)), since in logarithms the operators multiply by n or add one. The same formula for r appears in **two different computations**. The counts alone need not determine the next r. Fortunately after the first step a≤m, permanently. Thus

    n^m ≤ m' ≤ 2m n^m,           0 ≤ r ≤ m n^m.

In the A case the first two words are AM and (AM)ⁿ M. In the B case they are MB and (MMB)ⁿ. Put P=n^n. Reading off the weights gives

    A    m₃ = (n²+n)P + 1+n+…+n^(n−1)
    B    m₃ = (2n+1)P² + n²+n⁴+…+n^(2n−2).

## Synchronizing the towers

Compare m₄ with the **second** ordinary iterate from n. The logarithm base n of m₄ lies between m₃ and m₃+logₙ(2m₃). The lower and upper comparison logarithms are

| Word | Lower | Upper |
|---|---:|---:|
| A | (n+1)(nP+1) | n³P |
| B | (2n+1)P² | 4nP² |

For A the lower map is y ↦ y·y^y. The upper takes its first step to P and then uses y ↦ y^(n²y). For B the lower is y ↦ (ny)^y and row 2563 uses y ↦ (y²)^y until a final base n power. These are exact logarithms. The short geometric tails above decide both lower comparisons. Even the smaller log difference dwarfs the logarithm of the larger log.

Here is the propagation detail. The gaps at m₄ give more than a factor of the **square of the smaller logarithm** in the values themselves. At large y every remaining single update is between n^y and n^(10n² y logₙ y), including the bounds on m', the penultimate step n^m+r, and the final base n power. A ratio exceeding (10n² logₙ y)² with y the smaller value therefore buys a square lead on the next step, which persists. After m₄ there are n−4 further count updates and two output steps, precisely n−2. The argument works for any common number of self-applications at least four, with the corresponding number of ordinary steps. The word operations are monotone in the input and extending the substitution preserves the earlier word as a subsequence. Thus the increasing bounds also apply to running records.

## Another exact change of variable

Rows 561 and 582 have map g(x)=x n^(x²). Put A(y)=y^(y²) in this paragraph only. Then

    g(y √logₙ y) = A(y) √logₙ A(y).

Indeed the extra exponential factor on the left equals A(y) and the square root on the right contributes y √logₙ y. The substitution fixes n. Consequently these rows are exactly the A orbit multiplied by the square root of its logarithm. They beat branch 543, which multiplies by n. They lose to 544 because A(y)²=F(y²), F(z)=z^z, and 544 starts F at n².

## Check

Run `python3 records37.py` and `python3 -m unittest test_records37` on goblin. The [ledger](../cuts37.py) attaches these arguments to the pinned rows. The word inequalities and conjugacy are hand proofs. No inference that arbitrary words can be sorted by these two counts is needed.
