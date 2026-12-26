# A constant table and two clocks hidden by a diagonal

These three 41-bit ranks are in the [original frontier](../results/41/frontier.csv). Use full β-normalization without η and write $M=C_n$, $I x=x$, $Z=C_0$, $K a b=a$ and $D a=a\,a$. Each program is $D F$ with its own F. Brackets count composition powers.

## A whole square of zeroes

At rank **221778995**, `01000110100000010101101100000001001110110`, put

$$J=K Z,\qquad F a b=b\,a\,J\,(a a),\qquad U=F F.$$

The answer is **always zero**. Define $X_0=J$ and $X_{i+1}=F X_i$. The original call gives $U M=M F J U=X_n U$.

For all $i,j\ge0$, $X_i X_j=Z$. Induct first by the maximum of the two indices, then the sum. At zero on the left we have $J X_j=Z$. Otherwise

$$X_i X_j=X_j X_{i-1} J (X_{i-1} X_{i-1})=Z J Z=Z.$$

The first pair has smaller sum without increasing the maximum. The diagonal has strictly smaller maximum. Now for $i\ge1$,

$$X_i F=F X_{i-1} J Z=X_i J Z=I,\qquad U X_i=X_i F J U=Z.$$

For $n\ge2$ the answer $X_n U=U X_{n-1} J Z$ is Z. For $n=1$, $U J=J F J U=U$, whence $X_1 U=U J Z=U Z=Z$. For zero $X_0 U=J U=Z$ directly.

## Two hidden clocks

For these two programs write $X_0=M$, $X_{i+1}=F X_i$ and take $n\ge2$. Both admit the [height bound](170-blocks.md). Their indices, whenever numerical, are eventually bounded by some fixed $F_{\omega^j}$ of [note 167](167-landmarks.md). This is sufficient to exclude a strict program from the race above all fixed rows. It leaves universal literal numericality open.

**221763933**, `01000110100000010001011101010010111010110`. After one internal β contraction $F a b=b\,(a b a)\,(a b a)$. Here $a b a$ receives mark 1 in the height test, so both applications involving the two copies are allowed. The answer is

$$F F M=M B B=B^{[n]}B,\qquad B=F M F=F (M F M)(M F M)=X_{n+1}X_n.$$

The clock gives an ordinary loop of block applications.

**221780940**, `01000110100000010001100110011011100111010`. Here $F a b=(a b)^{[3]}a$. Each $a b$ has mark 2 but its argument in the iterated application has mark 0 or 1. Thus this builder passes as well. Put $A=F M$. Since $A b=(M b)^{[3]}M=b^{[3n]}M$, we get

$$F F M=A^{[3]}F=A(A(X_{3n})).$$

Each remaining call of A iterates an already constructed block exactly $3n$ times starting at M. Again this requires only the height calculation, despite the free-standing self-application in the source.

The same calculation works for any fixed positive r in $F a b=(a b)^{[r]}a$. The first call of A on F gives $X_{rn}$ and the remaining $r-1$ calls each iterate the incoming block rn times on M. The [automatic rule](../race41.py) learns r from the application tree, optionally simplifying the argument of a diagonal before duplicating it.

## Replay

The following checks tie the displayed equations to the source ranks and check the two height-test premises and five small examples. The uniform conclusions use the mathematical arguments above.

```python
from blocks_bound import descending, named
from blc import encode
from ranges import rank
from ait_replay import output
f = named(r"D (\a\b.(\c.b c c) (a b a))")
g = named(r"D (\a\b.b a (\c.Z) (a a))")
h = named(r"D (\a\b.(\c.c (c (c a))) (a b))")
assert [rank(encode(u)) for u in (f, g, h)] == [221763933, 221778995, 221780940]
assert descending(named(r"\a\b.b (a b a) (a b a)")[0][0])
assert descending(named(r"\a\b.a b (a b (a b a))")[0][0])
assert [output(g, n) for n in range(5)] == [0] * 5
```
