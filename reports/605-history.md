# 605. When two unfinished histories meet

A single operator can pass its entire history as arguments. Here the history starts with a function that **builds** histories. [Rank 9493113](../results/round597/open.csv) asks what happens when the builder is applied to itself.

~~~text
000101000110100110000001011101011010
P m = (λa.a a) (m T) m
T a b = a b a
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under lambdas, without η. Only a literal $C_j$ earns j. Keep the highest index through cutoff N, initially $-1$.

**Result.** This program has no full normal form on any odd input from seven. On the entire tail its successful scores are below $L^{[2]}(n)$, where $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md). Thus the running record eventually loses even to [B](479-rounds.md). The [interpreter](../history605.py) gives a decision procedure with unbounded resources in the mathematical model. It handles positive clocks and seeds. Exhausting its fuel, size budget or Python recursion limit gives no verdict.

## A history with no outer bound on its height

At zero $C_0 T=I$ and $I I C_0=C_0$. For the remaining cases fix a positive clock h. Write $F=\lambda z.T^{[h]}z$ and $X_i=T^{[i]}F$, so $X_0=F$. At $h=n$ the program gives $X_n M$. For any w,

$$
X_i w=F w\,X_0\cdots X_{i-1}
     =(T^{[h]}w)\,F\,X_1\cdots X_{i-1}\qquad(i\ge1).
$$

Expanding the first h constructors gives $w F\,w\,(T w)\cdots(T^{[h-1]}w)$ before the remaining operands. In particular $X_k F$ for $k\ge1$ has a reduct containing $X_h F$. The latter reproduces itself after a positive number of contractions. Thus

$$\boxed{X_i (X_k^{[p]})\text{ has no full normal form for }i,k,p\ge1.}$$

Indeed $w F$ with $w=X_k^{[p]}$ contains $X_k F$. The whole language used here is nonerasing, so an infinite subreduction rules out full normalization by [note 224](224-relay.md#why-an-eager-execution-can-refute-full-normalization). Each use of a power as an operand means the abstraction waiting for its argument, allowing a bare operator at count one. All operators used in this convention are abstractions.

## Evaluating the remaining cases

A **datum** is a positive numeral or a positive composition power of $T A$ for a previously constructed datum A. Call the latter a level. The height is zero for numerals and one plus the child's height for a level. A suspension is $X_i^{[p]}$ with $i\ge1$. Keep $F^{[p]}$ separate.

1. **Data on data.** A numeral exponentiates a numeral or repeats a power. A single level acts by $(T A)b=(A b)A$. By induction on the sorted height pair, a level of height i on data of height j gives data of height at most $\max(i-1,j)$. Indeed the first call uses heights $(i-1,j)$ and the second uses $(\mathrm{height}(A b),i-1)$, with $\mathrm{height}(A b)\le\max(i-1,j)$. Both sorted pairs are strictly smaller. This also proves the claimed output bound, using the numeral rule when the intermediate height is zero. Repetitions stay in data.
2. **Data and F.** A power of F creates hp new levels over its argument. A numeral on F gives a power of F. A positive level on F gives data. Descend to the child in $(T A)F=(A F)A$. Either possible result for $A F$ acts on A to give data. Further repetitions use rule 1.
3. **A suspension acting on data.** Induct on the index i, proving this direction first. The displayed history starts with a positive level $T^{[h]}w$ applied to F, giving data by rule 2. Supply $X_1,\ldots,X_{i-1}$ successively by the lower-index rules. If a suspension meets the next positive history, the boxed loop applies. Thus a single call gives data, a suspension of index **strictly below i**, or divergence. Iterate it p times. A suspension returned before the last call also collides.
4. **Data acting on a suspension of index i.** A numeral multiplies the count and leaves index i unchanged. A positive level either gives data, strictly lowers i or diverges. Indeed, descend the left child to compute $A X_i^{[p]}$ in $(T A)(X_i^{[p]})$. Apply that result to A by rules 1 or 3. All further repetitions use data or an index below i. Thus only the **first** descent down the child chain can keep i unchanged.

These rules cover every needed product. Data at positive height normalize to one binder before a variable head, as do the suspensions. To see this, expand on a neutral variable z. Each $T A$ on z appends A after $A z$, starting with a numeral on z supplied with its first child argument. The resulting body has a variable head. The $X_i z$ expansion above starts with $z F$ and adds normalizing payloads by induction on i. Repeating on a neutral input preserves this property. Thus a non-colliding result scores exactly when the result is numerical.

## Cost of changing levels

Measure expanded data and all counts in unary. At maximum height d ordinary application has at most $(d+1)^2$ sorted stages. Each stage is a bounded scan of smaller products with elementary overhead. By [the explicit height estimate](294-words.md), an eventual $F_{\omega+1}$ bound suffices at starting size x, including d. Rule 2 uses one descent to the bottom followed by applications, copying and counted scans on data. It therefore fits under $F_{\omega+c}$ for a fixed c.

For rules 3 and 4 maintain a common bound for all lower indices. Rule 3 needs at most x steps per history and x repetitions when x also bounds i, h and p. Rule 4 visits at most x ancestors on the **one** unchanged-index descent. At each ancestor it uses a call of rule 3 or ordinary application, then lower-index calls or ordinary applications for at most the original stored count. Thus each additional index needs only a fixed number of nested counted loops over earlier routines. One successor over a majorant g pays for x calls starting at x, since it is $g^{[x]}(x)$. A fixed number of successors covers these loops and copying uniformly in i. A common upper bound is therefore $F_{\omega+c(i+1)}(x)$ with c enlarged by a fixed amount.

For the original program $h=i=n$. Even allowing independent clocks made from products of pure input trees and a separate pure numeral tree as seed, all initial sizes and $c(h+1)$ are primitive recursive in n. Hence $z=L(n)$ eventually exceeds them. By increasing the input and the finite row index, the final size is below $F_{\omega+z}(z)=L^{[2]}(n)$. Monotonicity and a finite prefix give the record bound. The arbitrary integer lengths of data created during this calculation are covered by the loop estimates.

## Why the odd inputs fail

For the source itself let $Y_j=T^{[j]}M$ and take odd $n\ge7$. Then

$$X_1 M=Y_n F=Y_{n^2}\,Y_1\cdots Y_{n-1}.$$

Use [the history table of note 148](148-history.md) for Y. Write zero for a numeral and j for a long odd power of $Y_j$. The successive levels after consuming $Y_1$ through $Y_6$ are

$$0,\ 2,\ 1,\ 0,\ 5,\ 0.$$

The first call is in a constant zero row. From 2, the first application to $Y_3$ gives 1 which is fixed. A long power of $Y_1$ on $Y_4$ goes through a power of $Y_3$ to a numeral. At 5 the argument $Y_6$ gives zero on the first step, alternating with 2 for an odd number of calls. Each further pair gives an odd level at least seven followed by zero by the constant rows. Thus $X_1 M$ is numerical, $X_2 M$ is a power of $X_1$, and $X_3 M$ collides with $X_2$. Every subsequent expression retains the collision.

Run **python3 -B -m unittest test_returns602**. The checks include small data applications, actual history collisions, budget refusals and odd prefix levels. The growth estimate and the termination proof for the unbounded algorithm are handwritten. This argument makes no assertion about which even inputs score.
