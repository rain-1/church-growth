# A tower seeded by its own builder

At rank **208255933** the [41-bit frontier](../results/41/frontier.csv) has

```text
00010100010110101001100000010110110111010
λm.(λb.b b b) (m (λa c.c a m)) m
```

This is strictly numerical and eventually bounded by a fixed $F_{\omega^j}$ of [note 167](167-landmarks.md). We use full β-normalization without η on $M=C_n$. Write $T a b=b\,a\,M$, $U=M T$, $X_i=T^{[i]}U$, with brackets counting iterations.

At zero U is I and the result $U U U M$ is M. Suppose $n\ge1$. The crucial simplification is

$$U U U M=X_n U M=(U X_{n-1}) M M=X_{2n-1} M M.$$

Let Y contain the positive numerals and be closed under T and positive composition powers. This is a class of [height blocks](170-blocks.md). The body $b\,a\,M$ passes the marked-body test, so Y is closed under application. Moreover every Y sends every positive numeral to a positive numeral. For $T B$ on $C_v$ this follows from $C_v B M=B^{[v]}M$ by induction. Positive powers preserve the assertion.

Every $X_i$ maps Y to Y. This is immediate for U. Suppose it holds for $X_i$ and take $V\in Y$. Then $X_{i+1}V=V X_i M$. For numerical V this is a finite iterate of $X_i$ on M. Otherwise $V=(T B)^{[p]}$ for some positive p. The first copy acting on $X_i$ gives $X_i B M\in Y$. All remaining copies and the trailing M stay in Y by closure. Hence $X_{2n-1}M$ lies in Y and the last M gives a numeral. This includes input one, where exponentiation of positive numeral indices still holds by β.

Each $X_i$ is implemented by a first-order routine on coded Y blocks. Its update uses just the previous routine, counted loops and the height calculation, so the [budget lemma](169-words.md) gives the promised bound. No sharp growth comparison is asserted.

To check the source and the mark, run

```python
from blocks_bound import named, descending
from blc import encode
from ranges import rank
source = named(r"\m.(\b.b b b) (m (\a\c.c a m)) m")
assert rank(encode(source)) == 208255933
assert descending(((0, 1), 2))
```
