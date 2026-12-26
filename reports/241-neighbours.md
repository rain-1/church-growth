# Row 38 reduces to a question about two neighbours

The first open 42-bit program in [the strict census](240-census.md) has rank 307089819 and source `000100010110110100000010110110010111010110`. With $M=C_n=\lambda f x.f^{[n]}x$, write

$$X_0=M,\quad X_{i+1}b=(b X_i)((X_i b)X_i),\quad P(M)=(X_n M)((M X_n)M).$$

Use full β-normalization up to α-renaming, without η. Brackets mean repeated unary action. [Note 239](239-feedback.md) proves normalization everywhere. Our remaining question asks whether the result is literally a Church numeral everywhere. The answers at zero and one are zero and one. Fix $n\ge2$.

**New reduction.** It suffices to show that for every even $z\ge2$ with $z+2\le n$, starting at $X_{z+1}$ and repeatedly applying $X_z$, the height stops changing by step n. We do not need the stable height or any actual count. The proof below also works up to a separate bound $H\le n$ using just neighbours with $z+2\le H$.

## Conventions and conjecture

A block is a numeral of index at least n at height zero, or $X_i^{[p]}$ at height $i>0$. Use counts 1 or **long** counts, the latter at least n and of the parity of n. Numeral indices have that parity as well. A numeral N below means any such numeral. Use the block representation produced by the application calculation in note 239. We impose no uniqueness condition on representations.

The rule for the application of two blocks produces a long block. A numeral on the left preserves the height on the right, multiplying a positive block's count or exponentiating a numeral's index. Any positive operator strictly lowers the maximum of the two heights. The parity of the output height is $(1-a)b$, with a and b the height parities on the left and right respectively. These rules hold independently of numericality. In particular **any long power of a positive level i sends any block of height at most H below i**. Until the height is below i each step strictly decreases it, and from then on it stays below i.

Put $Z=X_z$, $Y=X_{z+1}$. The sufficient conjecture for each even z in range is

$$d(Z^{[q]}Y)=d(Z^{[q+1]}Y)\qquad(q\ge n).$$

The [finite calculation](242-table.md) tests a particularly simple strengthening. It finds height $z-5$ if six divides z and $z-1$ otherwise, after just **one** step. One more step on every long block of that resulting height preserves it. This proves stabilization by induction in each checked case. The general formula remains a conjecture.

## The simultaneous induction

We will establish all three statements at each positive height i up to H, for both single and long p.

1. **Numerical column.** $X_i N$ is numerical.
2. **Predecessor.** $X_i(X_{i-1}^{[p]})$ has height $i-1$.
3. **Diagonal.** $X_i(X_i^{[p]})$ is numerical.

For these arguments a composition power of a numeral stays numerical since composition multiplies indices. At level one $X_1 N=N M(M N M)$ proves the first two claims. For $B=X_1^{[p]}$, $B M$ and $M B M=B^{[n]}M$ are numerical by the first, proving the diagonal.

At a new level $i>1$ put $Y=X_{i-1}$. The numerical column follows from

$$X_i C_k=Y^{[k]}((Y C_k)Y).$$

The inner $Y C_k$ is numerical. Thus the argument to the k copies is a long power of Y. Its first encounter with Y uses the lower diagonal, and every remaining copy acts on a numeral.

For $B=Y^{[p]}$ we get $X_i B=(B Y)((Y B)Y)$. Both $B Y$ and $Y B$ are numerical by the lower diagonal and column. Hence the result is another positive power of Y. In particular arbitrarily many applications of $X_i$ preserve this predecessor height.

### Two tools for the diagonal

**Even powers.** For even $e>0$ whose numerical column holds, a long power of $X_e$ sends every even-height operand to a numeral. To see the key extra decrease, let B be a long block of positive even height j. The first factor in

$$X_e B=(B X_{e-1})((X_{e-1}B)X_{e-1})$$

is odd by the parity law, hence positive. Its height is below j by long iteration. Since it too is long, applying it to the second factor produces a height strictly below its own. In particular $X_e B$ has even height strictly below j. Starting even from a single block, one step gives a long even block of height at most $H-1$. There are at least $H-1$ remaining steps. At zero use the numerical column.

**Odd operators on even operands.** Let $r>0$ be odd and B even in height. Then $X_r B$ is numerical or has height $r-1$, provided the even powers used below have the preceding property. Indeed with $T=X_{r-1}$ the three factors $B T$, $T B$ and $(T B)T$ all have even height. If either of the first two has positive height it is a long even power. When $B T$ is positive it finishes the whole call numerically. When only $T B$ is positive it sends T to a numeral and the remaining numeral acts numerically. If both are numerical, the output has T's height. For $r=1$ the final result is numerical whenever B maps numerals to numerals, by $X_1 B=B M(M B M)$. Once the first step yields one of these two answers, the numerical column and predecessor at r keep that **same height** at every further step.

### The diagonal at i

Take $B=X_i^{[p]}$. In $X_i B=(B Y)((Y B)Y)$ the left factor has height $i-1$ by the predecessor, with a long count.

If i is odd, this is a positive even level for $i>1$. The argument has even height by parity. The even-powers lemma finishes the proof using only the lower numerical columns.

Now let i be even. At $i=2$, $Y B=X_1 B=B M(M B M)$ is numerical by the column at two just proved. At $i>2$ apply the odd-operator lemma to $Y B$. The even powers used in that lemma have heights strictly below i because they come from applications of positive blocks with maximum at most i. Thus all required columns are available. If $Y B$ is numerical, $(Y B)Y$ is a power of Y, and the lower diagonal and column finish the proof.

In the remaining case let $z=i-2$ and $Z=X_z$. We have reduced the problem to a long power of Y on

$$R=Z^{[q]}Y,\qquad q\text{ long}.$$

Here R is odd by parity and below z by long iteration. We need only prove that the first Y sends R to a numeral. Expand once,

$$Y R=(R Z)((Z R) Z).$$

If $R Z$ is positive, it is long and even and acts on an even argument. The even-powers lemma applies. Otherwise **use the conjecture exactly here**. R and $Z R$ have the same odd height r. The odd-operator lemma says the height of $X_r^{[s]}Z$ is independent of every positive s, since the first answer is either numerical or at predecessor height. Thus $(Z R) Z$ is numerical just like $R Z$. This completes the induction.

Taking $H=n$ proves the desired strictness conditionally. Both $X_n M$ and $X_n^{[n]}M$ would be numerals, so their application would be numerical too. A failure of the conjecture would invalidate this route alone.

## Why the starting point matters

At $z=24$ and $n\ge25$, applying $X_{24}$ to a long block of height one gives height three and applying it to a long block of height three gives one. These two table entries hold for both count parities. The stronger proposal that *every* odd starting block eventually reaches a fixed height is therefore false. Starting at $X_{25}$ gives 19 and stays at 19 in the checked calculation.

See [the checker and exact finite limits](242-table.md). This is a handwritten reduction to an open statement. No row has been removed from the strict frontier on the strength of the conjecture.
