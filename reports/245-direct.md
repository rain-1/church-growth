# A failure has to recover before it can hurt row 38

[Row 38](239-feedback.md) is the 42-bit program `000100010110110100000010110110010111010110`. On $M=C_n=\lambda f x.f^{[n]}x$ it computes

$$X_0=M,\qquad X_{i+1}b=(b X_i)((X_i b)X_i),\qquad
P(M)=(X_n M)((M X_n)M).$$

Use full β-normalization without η. Brackets mean iteration by composition. The program always has a normal form. Whether it is always a literal Church numeral is still open. Inputs zero and one give zero and one by reduction.

Here is an alternative sufficient condition to [neighbour stabilization](241-neighbours.md). It allows a lower diagonal to give a **nonnumerical answer forever**. The dangerous event is a later return to numericality.

## The one-way condition

Fix $n\ge2$ and $2\le H\le n$. For each positive even $e\le H-2$, write $E=X_e$. Look at one sequence, indexed by the powers $s\in\{1,n,n^2,n^3,\ldots\}$,

$$D_e(s)=E(E^{[s]}).$$

**Theorem.** Suppose for every such e, whenever $D_e(s)$ is nonnumerical then $D_e(t)$ is nonnumerical for every larger t in the sequence. Then $X_i$ sends every numeral whose index is a positive power of n to another such numeral, for $0\le i\le H$.

Taking $H=n$ suffices for row 38, because both $X_n M$ and $X_n^{[n]}M$ are then numerals. In particular any actual counterexample would require a pair $s<t$ witnessing failure and recovery at a single even level. The theorem does not require the odd diagonals to be numerical.

## The extra datum is the count

As in [the application proof](239-feedback.md), a block of positive height i is $X_i^{[p]}$. A height-zero block is a numeral $C_p$. Restrict counts p to powers of n, with 1 allowed only at positive height. A long count means $p\ge n$. In particular every long count has the parity of n. Application returns a block with long count. A numeral on the left preserves the height of the operand. A positive left height strictly lowers the maximum of the two heights. Output height parity is $(1-a)b$ on height parities a and b. Positive height means a one-binder normal form, so the numericality test here is exact.

We use a strengthening. **The count of an application is at least both input counts, and strictly exceeds both if the operator has positive height.** This concerns the constructed representation. No uniqueness of counts is needed.

For a numeral $C_p$ on $C_q$ the result count is $q^p$. On a positive block of count q it is $pq$. These are powers of n and give the claimed bounds, allowing equality in the second formula when $q=1$. For a single $X_i$ on B write $Y=X_{i-1}$, $U=B Y$, $V=Y B$, $W=V Y$. Then $U W$ is the answer. Use the same staged height induction as in note 239. The calls producing U, V, W and the final call all have smaller sorted pairs of heights. U has count at least that of B. Both U and W have long counts, so the final call strictly increases U's count even when U is numerical. Closure under powers of n follows at the same time. To repeat a single operator p times, the count increases strictly at every step and finishes above p and above the original operand count. As in the original proof, establish single calls at each new maximum on all lower operands first, then their powers, before considering the opposite direction.

## Two consequences of height parity

Induct on i to prove the numerical columns claimed in the theorem. Two tools from [note 241](241-neighbours.md) need only columns already proved.

* A long power of a positive even level e whose column holds sends every even operand to height zero. Indeed any long power of level j takes an operand of height at most H below j, since each step above or at j strictly decreases the height. For B long of positive even height j, the block $B X_{e-1}$ is odd, long and below j. Applying it in $X_e B$ takes the result strictly below that already smaller height. Even from a single block the first step yields an even long block below H. At most $H-1$ further steps suffice, and the column keeps zero fixed.
* For $C=X_{e+1}$ with e positive even, on an even block B of height at most e, $C B$ is numerical or a long power of E. In $(B E)((E B)E)$ all intermediate heights are even. A positive $B E$ finishes numerically by the first tool. If only $E B$ is positive, it sends E to a numeral and the outer numeral acts numerically. If both are numerical, the result has height e. All needed columns are at or below e.

## Why an unsuccessful diagonal helps

The base at zero is arithmetic. $X_1 N=N M(M N M)$ is numerical for a numeral N in the class. At level two, with $Y=X_1$, $Y^{[k]}$ on a positive power of Y is numerical for $k\ge1$. Indeed $Y(Y^{[s]})=(Y^{[s]}M)(M Y^{[s]}M)$ is numerical by the column at one. Thus $X_2 C_k=Y^{[k]}((Y C_k)Y)$ is numerical.

At an odd level $e+1>1$ the previous even column already gives the result. For $C=X_{e+1}$,

$$C C_k=E^{[k]}((E C_k)E)$$

is an even long power acting on an even operand. This uses the first tool.

At the next even level $e+2$ first compute the action of C on the predecessor powers.

$$C(E^{[s]})=(E^{[s]}E)(D_e(s)E).$$

If the diagonal is numerical, the second factor has height e and the first factor is numerical by the even-power tool for long s, or by the diagonal itself at $s=1$. Thus C preserves predecessor height. If the diagonal is nonnumerical it is even and long, so the second factor is numerical. The first is numerical for long s and at $s=1$ it is the failed diagonal, which also sends the numerical second factor to a numeral. Therefore **C leaves predecessor height for zero exactly at a failed diagonal**.

Now

$$X_{e+2} C_k=C^{[k]}((C C_k)C)=C^{[k]}(C^{[p]})$$

with p long by the odd column. Its first step produces

$$B=C(C^{[p]})=A((E C^{[p]})E),\qquad A=C^{[p]}E.$$

The right operand is even by the parity law. If A is still a long power of E, B is numerical by the even-power tool. Otherwise the trajectory producing A must have left predecessor height at some failed $D_e(s)$. Every later step on that trajectory preserves numericality. By strict count increase A has count larger than s, and so does B. The height of B is even and at most e by strict decrease of the maximum.

One more C on B either gives a numeral or gives $E^{[t]}$ with $t>s$ by the second tool and strict count increase. In the latter case the one-way hypothesis says $D_e(t)$ still fails. Therefore the next C returns a numeral. We have used at most three copies, and $k\ge n\ge e+2\ge4$. Remaining copies preserve numericality. This finishes the induction.

## Recovery would have to be very late

The theorem still holds if we impose the one-way condition only for

$$t\ge n^{n s}.$$

Indeed let d be the count of the failed diagonal $D_e(s)$. Since $d>s$ and both are powers of n, $d\ge ns$. That failed diagonal is a positive block, so $D_e(s)E$ executes d single positive actions starting at count one. Each strictly increases the count, hence increases it by a factor of at least n. The resulting count is at least $n^d$. This result is an operand of $C(E^{[s]})$, so the bound passes to that answer, then to A and B, and finally to the t in the proof. Thus if row 38 ever fails, at some lower even level an unsuccessful diagonal at s must become successful at some $t\ge n^{ns}$. This does not preclude earlier changes as well.

## What is checked

The [small checker](../direct38.py) overapproximates the two cases $s=1$ and $s\ge n$ using the [set-valued block evaluator](../feedback42.py). It accepts a diagonal if every long answer has positive height regardless of the singleton answer, or if both kinds always give zero. This finite sufficient test cannot see a threshold inside the long class. Splitting by parity of n proves the condition through $H=180$ in the regression run. Forgetting parity first becomes inconclusive at $e=128$, returning the set $\{0,126\}$ for both singleton and long counts. The larger [finite table](242-table.md) checked the stronger all-numerical diagonal statement in its range.

```sh
python3 direct38.py --limit 180
python3 -m unittest test_direct38
```

The count argument and implication are handwritten mathematical results. The tests do not establish the one-way hypothesis at unbounded height, and no new strict decision follows yet.
