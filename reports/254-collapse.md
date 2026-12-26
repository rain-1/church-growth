# An unbounded stack becomes a four-value table

Let $K x y=x$, $C_p=\lambda f x.f^{[p]}x$ and

$$X_0=K,\qquad X_{i+1}b=b X_i b b.$$

**For every $p\ge2$ and $i\ge5$, $X_i C_p$ is a literal numeral.** The bound five is sharp. At $p=11$ the fourth level still has one wrapper. Use full β-normalization without η and brackets for composition powers. This gives a finite induction for [42-bit rows 103, 145 and 305](../results/strict42-round4.csv). A related rule handles 304.

## Start with the unbounded part

Use states $(j,p)=K^{[j]}C_p$. At every level $i\ge1$ a positive depth j evolves under $X_i$ by

$$1\mapsto0,\qquad 2\mapsto2,\qquad j\mapsto j-3\quad(j\ge3).$$

Indeed the first argument $X_{i-1}$ is discarded. At one the remaining expression is $C_p(K C_p)(K C_p)=C_p$. At two it is $C_p(K(K C_p))=K(K C_p)$. Higher stacks simply discard three arguments.

On the bottom $X_1 C_p=K^{[p-1]}C_p$. The numerical input to $X_2$ therefore requires p steps of this unbounded reset machine, followed by one operand $C_p$.

* If $p=3s$ the depth hits two and stays there. The last operand leaves depth one.
* If $p=3s+1$, the trajectory from zero has period $s+1$. The clock stops two steps before a return to zero. For $s\ge2$ this gives six, hence five after the final operand. At $p=4$ the trajectory lands on zero.
* If $p=3s+2$, the period is $s+2$ since the descent reaches one before zero. The clock stops four steps before a return. For $s\ge3$ this gives ten, hence nine after the last operand. At $p=2,5,8$ the depths before that operand are respectively zero, one and zero.

In the last two cases a landing on zero changes the bottom to $C_{p^p}$ by the final application. In every other case it stays $C_p$. This proves the complete second row. Its depth belongs to $\{0,1,5,9\}$ independently of p.

## Let the machine find the cutoff

Store every index below 12 exactly, larger ones as $12+(p\bmod12)$. Products and positive powers respect this coding by [the arithmetic lemma](203-reversal.md). Each row has only 22 input codes. To advance a row at p, iterate its transition from $(0,p)$ for p steps, using the positive-depth rule above between visits to zero. The transition at zero uses the **current** bottom code. When the original clock is large, certify a transient of at most 12 and a period dividing 12 before skipping. An unsuccessful skip gives no proof.

With resulting state $(j,q)$ the final operand $C_p$ gives $(j-1,q)$ if $j>0$, otherwise $(0,p^q)$. This proves the next row by finite induction. [The implementation](../collapse42.py) stops when the maximum is zero.

| Level | Maximum remaining depth |
|---:|---:|
| 1 | Unbounded |
| 2 | 9 |
| 3 | 8 |
| 4 | 1 |
| 5 | 0 |

Once every numerical input returns a numeral of index at least two, any number of iterations preserves that class. So the next level also has this property, proving the unbounded conclusion. The fourth level at eleven witnesses sharpness by containing $K C_{11}$, whose normal form has three binders.

## Applying the cutoff

Set $M=C_n$. The three programs give $X_n(M M)$, $X_n^{[n]}M$, and $X_n M M$ respectively. For n from two to four, the table is used directly, including any outer power and the extra operand. For $n\ge5$ every clock made from M has index at least five. Arbitrarily many additional numerical operands then preserve the result. Zero and one are checked separately on the original terms.

Row 304 has $Y_0=K$ and $Y_{i+1}b=b(b Y_i b)$. Every positive level simply pops one wrapper on a nonempty stack. On a numeral, $Y_1 C_p=K^{[p]}C_p$, so $Y_1^{[p]} C_p=K C_p$. Thus $Y_2 C_p=C_p(K C_p)=K C_p$. From level two the class of stacks of depth at most one is preserved by iteration, and a numeral on the left preserves this bound. This yields $Y_n M M$ numerical for every $n\ge2$.

Run `python3 -m unittest test_round4_42.RoundFour.test_collapse`. The test compares the second row to direct stack trajectories through 999 and checks the four maxima. The unbounded conclusion relies on the period proof and the closed numerical class. No claim is made for a different starting operator without a new base calculation.
