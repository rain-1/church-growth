# 674. A tower of operators can act on just three states

[The 79 challengers](../results/size670/rivals.csv) · [Parameterized rules and checks](../words674.py) · [The race](670-square.md)

Take rows 26–53 among the **32-bit** entries of the linked file, counting from one. All 28 have primitive recursive ceilings on unshared BLC size of the full normal-order β-normal form at free Church input $M=C_n$, with no η. Thus they all lose even to the Ackermann diagonal on a tail. This is a stronger result than needed against P on even inputs and J on odd inputs.

Work at $n\ge2$. Write $K a b=a$, $R a b=b a$, $D a=a a$, $I a=a$, $T a=a(K a)$. Write $K^j a$ for j unused binders. Any positive numeral applied to a constant function preserves it. A positive numeral on another numeral exponentiates its index, $C_x C_y=C_{y^x}$ for positive x and y.

The main iterator has count $r=n$ or $n^2$. For rows 26–52 any fixed application trees of M may replace the clocks above the update, with arbitrary positive nesting. A pure M tree is a numeral of primitive recursive index by exponentiation. Nested clocks acting on a fixed step multiply the repetition counts. Thus r remains primitive recursive and at least two. The checker matches the remaining syntax exactly. We only need a primitive recursive bound for each fixed source. Row 53 is matched directly.

## Freeze the argument before growing the tower

**48.** This program looks capable of repeatedly applying an entire previous level of the hierarchy.

~~~text
λm.m (λa b.b a (λc.b)) m m
~~~

Set $X_0=M$, $X_{i+1}b=b X_i(K b)$. The answer is $X_r M$. Set $q_j=K^j M$ for $j=0,1,2$. On these three arguments,

$$X_{i+1}q_0=X_i^{[n]}q_1,\qquad
X_{i+1}q_1=q_2,\qquad X_{i+1}q_2=q_0.$$

The second equation reduces to $M(K^2 M)=K^2 M$ and the third simply peels. At level zero only $q_1$ is needed and M fixes it. Thus the first table is $(1,2,0)$ and every later table is a map on the same three points. To construct the next table, take the nth power of the preceding table at 1 and append the entries 2 and 0. No application of $M$ to itself ever needs to be evaluated. This gives linear output size despite the nest of calls.

**53.** Put $V t a=a t a(K a)$. The source is $(\lambda m.m m)V$. Its value on M is $M V M(K M)$. After any positive number of iterations the last call is $V x(K M)=M(K M)(K^2 M)=M$, independent of x.

**49, 50.** From $X_0=M$ take $X_{i+1}b=X_i b(K b)$ or $b(K b)X_i$. Read on M. The first gives $M M$ followed by r copies of $K M$, alternating $K M$ and M. The second gives M immediately.

**31, 39, 40, 47.** T swaps M and $K M$. In 31 the update $X\mapsto X T M$ from M sends $C_s$ to $T^{[s]}M$, and sends $K M$ to $M M$. The three possibilities close. In 39 supply $r+1$ copies of M to T. After the first two we reach M, then use exponentiation. In 40 iterate $X\mapsto M X$ from T, giving the composition power $T^{[n^r]}$ on final M. In 47 the update $X_{i+1} b=X_i(T b)$ from M yields $M(T^{[r]}M)$ on final M.

## A single extra argument can stop all subsequent growth

**26.** From M the update is $X'=K(X D X)$. Write $Z=M D M$. This is a positive numeral computed by n successive self-applications beginning at M. Each exponentiation is primitive recursive and so is the counted loop. The successive states are $K Z,K^2 Z,K Z,\ldots$ since $Z(K Z)=K Z$.

**28 and 32.** In both cases $X'=X(K(B X))$ from M. The two choices are $B x c=c(c x)$ and $B x c=c x$. Both have $B x(K y)=y$. The first two states are $K(B M)$ and $B M$. From any state $X=B x$ the next one is $B X$. Read the levels by inserting the preceding normal form in a fixed neutral body under one binder, with exactly one copy per level.

**33 and 52.** Supply $K X$ or $K^2 X$ to X, starting at M. For 33 the actual argument is $\lambda b c.X c$. By induction X exposes an abstraction, so its inner binder reduces to X by β. Each update from M builds the indicated number of wrappers, then each further update strips one until M returns.

**34.** Here $X'=X(R(K X))$ from M. The first result is an appender of n copies of $K M$. The second supplies $R(K X)$ to that appender. This new head on $K M$ yields M, leaving $n-1$ copies of $K M$ and hence M or $K M$. From $K M$ a step gives M. All intermediate forms have explicit primitive recursive readout.

**38, 41–43.** In 38 supply $r+1$ copies of M to R. The first two give $M M$. In 41 and 42 square $K^2 M$ or $K^2 I$ r times. Each square removes a wrapper until M or I is reached. Then use numerical squaring or $I I=I$, followed by the final M. In 43 supply $r+1$ copies of M to K, obtaining M after two operands. All remaining numerical applications have primitive recursive cost.

## Read the composition under a binder

**44 and 46.** The updates are $X_{i+1} b=b(b Y_i)$ where $Y_i=X_i$ or $K X_i$ respectively. Start at $K M$ or M. Each positive level sends a normalized neutral b to a neutral of at most twice its node count plus the size of the stored payload and a fixed overhead. Reading the level itself on a fresh variable therefore costs one copy of the preceding level plus fixed syntax. The final $X_r M=M(M Y_{r-1})$ is an $n^2$-fold composition on a fresh variable. In 44 the neutral estimate iterates directly. In 46 the constant stays fixed. Count every copy and restore the binder.

**45 and 51.** From $K M$ or M replace X by $R X$ or $R(K X)$ respectively. In 45 the last M gives $M X_{r-1}$, read by attaching the payload to a fresh head n times. In 51 it gives $M(K X_{r-1})=K X_{r-1}$. These nests have primitive recursive size.

## The remaining shells

**27, 29, 30, 35–37.** Use the [shell calculus](285-word-budget.md#shells) with [full β readout](657-readout.md). Its operations are application, composition and adding unused binders, on shells $K^d(\lambda b.K^j(A b))$ with A identity or a numeral of index at least two. Each costs primitive recursive arithmetic in its data. The expression with $j=0$ contracts to A by β since A is an abstraction. K is the identity shell with $j=1$.

From M the updates in the indicated order are

$$
X(K(K\circ X)),\quad X(K\circ X\circ K),\quad X(M\circ K\circ K),\quad
X(X\circ K),\quad X M K,\quad X K M .
$$

Composition is ordinary unary composition. For example in 29 the operand on b is the constant returning $X(K b)$. In 30 it is $M(K^2 b)$. The closed shells are invariant, and the number of steps is primitive recursive. Reading the last shell uses only explicit binders and numeral printing. Across the whole proof, a primitive recursive node bound also bounds BLC size, since each unary index in a closed term costs at most the number of nodes plus one.

## Scope and replay

Run **python3 -B words674.py**. The script checks all 28 matches, an additional clock pattern, a rejection and small full-size predictions for nine orbits. The size tests are finite checks. The unbounded inductions are handwritten. The proof bounds output size and makes no claim that a particular reduction strategy uses few contractions.
