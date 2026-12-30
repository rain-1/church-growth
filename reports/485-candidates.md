# 485. A projection counter and the 35-bit candidates

The [earlier shortlist](../results/round482/next35.csv) consists of 13 unrestricted holdouts with no exhibited failure of totality. [Three more](../results/round482/total.csv) of the same size had a wide bound good enough to lose to D, but no proof of losing to B. The arguments below give exact numerical domains on twelve of the thirteen and on one wide row. All their records through N are at most N. These exclusions therefore hold in **both** races.

Each input is the Church numeral $M=C_n=\lambda f x.f^{[n]}x$, and only a literal $C_k$ in full normal-order β-normal form without η scores k. Missing scores leave the running maximum unchanged. Ranks are zero-based among the closed BLC terms of size 35. We use $K x y=x$, $I x=x$, $D x=x x$ and $R x y=y x$. Brackets denote iteration, or a list of consecutive operands as in $a[b]_j=a\,b\ldots b$. Unapplied $A^{[j]}$ denotes the abstraction $\lambda t.A^{[j]}t$. A one-fold power of a known abstraction reduces to the same term by β.

| Rank | Hits | Score there | Argument |
|---:|---|---:|---|
| 4037259 | Only 0 | 0 | Closed grammar |
| 4037262 | Only 0 | 0 | Projection counter |
| 4061488 | None | | Projection counter |
| 4069716 | None | | Projection counter |
| 5036679 | Only 0 | 0 | Closed grammar |
| 5036683 | Only 0 | 0 | Fixed appender |
| 5036830 | Only 0 | 0 | Closed grammar |
| 5036834 | Only 0 | 0 | Projection counter |
| 5037008 | Multiples of ten | n | Five-cycle |
| 5037272 | Only 0 | 0 | Projection counter |
| 5041805 | Only 0 | 0 | A spare stack |
| 5466698 | None | | Constant product |
| 5466914 | 1 and positive multiples of three | 0 | Three-cycle |

The [checker](../candidates35.py) gives ordinary source expressions and matches each BLC to its rank and ledger. We suppress the final application to M in discussing source operators.

## Five answers from the same two counters

Take $n\ge1$. Use the projection
$$P_{i,j}=K^{[i]}(\lambda x.K^{[j]}x),\qquad i\ge0,\quad j\ge1.$$
This ignores i inputs, then remembers the next input and ignores another j. It cannot be numerical. Three binders already exclude every numeral, and the sole two-binder case is K. The three updates D, T and V have a common counter rule on every projection.

$$
\begin{aligned}
S(a)b &= a(K b),\\
D(a)&=a a,\\
T(a)&=a(S(a)),\\
V(a)&=a(\lambda b.a(K^{[2]}b)b).
\end{aligned}
$$

With $i>0$ the update just removes one ignored input. At i zero, both $S(P_{0,j})$ and the operand in V reduce to $P_{0,j+1}$. Thus T and V give $P_{j,j+1}$, whereas D gives $P_{j,j}$. The first counter falls by one until zero, then restarts from the second. The second can increase only by one, and only at a restart. In particular all three preserve the class. The distinction between D and the other two matters if one also wants the **exact** output.

* **5037272** gives $V^{[n]}M$. Positive composition powers fix a constant function. Thus $M(K^{[2]}b)b=K b$ and the first step gives $M K=P_{0,n}$.
* **5036834** updates $x\mapsto x(\lambda b.x(S(b)))$ from M. Write $L b=M(S(b))$. The first state is $X=L^{[n]}$ and the second is $X B$, where $B b=X(S(b))$. Since L fixes $K b$, so does X and then B. Thus $S(B)=K$ and $L B=P_{0,n}$. Each further L sends $P_{0,j}$ to $P_{0,n(j+1)}$ by multiplying composition counts. Hence $X B=P_{0,w}$ for some $w\ge n$. The third update gives $K^{[w]}(\lambda b.K^{[w]}(S(b)))$ and there are only $n-3$ further updates to remove one binder each. At one the answer $L=\lambda b c.b(K c)$ is a miss.
* **4037262** gives $D^{[n]}A$ with $A a=M(S(a))$. For every b, $S(K b)=K b$ and $A(K b)=K b$. Hence $S(A)=K$ and $A A=P_{0,n}$, again reaching the counters in one step.
* **4069716 and 4061488** give $T^{[n]}T$ and $T(T^{[n]})$. Since $T(K b)=b$, we have $S(T)=I$, $T T=T I=K$. More generally $S(T^{[r]})$ reduces to $T^{[r-1]}$ for $r\ge1$, interpreting exponent zero as I. Consequently
  $T(T^{[r]})=T^{[r]}(T^{[r-1]})$.
  Each such replacement spends one pending call and adds r, while the seed exponent drops by one. At seed exponent one there is still a pending call, so the calculation reaches $T T=K$. This is a finite triangular expansion followed by the same counter.

At zero the first three rows in this list give $C_0$. The last two give T and K respectively.

## When ruling out the answer costs less than normalizing

For $n\ge1$ put
$$
A a b=b[K a]_n,\quad U a b=b(K a),\quad P a b=b(K a)a.
$$

Consider arbitrary applications built out of A, U and P, also allowing a wrapper $K t$ around any expression t. Unlike K itself this wrapper is a unary operation in the grammar. At the head, discard one operand for a wrapper, or supply two operands for one of the three generators. All replacements stay in the grammar. These replacements implement actual head contractions, so a terminating head calculation ends with a wrapper, a bare generator or a generator with one operand.

None of these can be numerical. A bare generator has body headed by the inner variable with at least one operand. With one argument it has a single initial lambda and neutral body. A wrapper $K t$ ignores its first variable, so only zero could be possible, requiring t to normalize to I. No expression in the grammar normalizes to I. A generator with one operand has a nonempty argument list under its binder, a bare generator has two binders and a wrapper ignores its binder.

* **4037259** computes $D^{[n]}A$ because the seed applied to a is $M(\lambda b.b(K a))$. Squaring builds a pure application tree.
* **5036679** appends P to M n times. At one the answer reduces to P. The second step, when present, gives $P^{[n]}P$, after which the remaining P operands again give a pure tree.

For **5036830** the update is $x\mapsto x(\lambda b.x(U b))$. Its first value from M is $A^{[n]}$. At one this is an ordinary appender generator. For $n\ge2$ add the following terms to the grammar,
$$Y_j b=A^{[n]}(U^{[j]} b),\qquad j\ge1.$$
One operand suffices to unfold any of them back into the grammar. A bare $Y_j$ has two leading binders, with the inner variable applied to n operands, excluding I and all numerals. The second value is $A^{[n]}Y_1$, now a grammar expression.

Suppose x is in the extended grammar. If its head computation fails, so does the next update. Otherwise we may reduce x to its final head shape. If this is $Y_j$, the next operand is $Y_{j+1}$. If x is $K t$, the next operand is $K t$. For $x=A t$, the next operand is a constant function because
$$x(U b)=(U b)[K t]_n=(K t)(K b)[K t]_{n-1}=t[K t]_{n-1}.$$
For $x=U t$ the corresponding constant value is t. For $x=P t$ it is $t t$. All such constant functions are wrappers in the grammar. The only other shapes would be **bare** A, U or P. To exclude them for this orbit use the subgrammar with **only** the unary constructors $A t$ and $U t$, wrappers, $Y_j$ and binary application. The starting expression $A^{[n]}Y_1$ is in that subgrammar and the displayed rules preserve it. Hence no update can give a numeral. At zero all three programs give $C_0$.

For these three arguments the numerical verdict is unconditional. We do not infer full normalization from the shape of the outer binders.

## Two equations that consume their own result

**5036683.** Apply $P b c=b(K c)b$ repeatedly as a trailing operand of M. Put $U_i=P^{[i]}P$. We have
$$
U_1 c=c(K c),\qquad U_2 c=c U_1,\qquad U_{i+1}c=c U_i\quad(i\ge2).
$$
Indeed $U_{i+1} c=U_i(K c)U_i$ and for $i\ge2$ the induction hypothesis gives $U_i(K c)=c$. The same follows at $i=1$ from the first calculation. For $n\ge2$ the second state is $U_n$. Then $U_n P=P U_{n-1}=U_n$, so it is fixed. At one the answer is P and at zero $C_0$.

**5041805.** Let $P b c d=d b$ and update $a\mapsto a M P$. For $n\ge2$ the first state is the composition power $P^{[h]}$ with $h=n^n$, the second is $R(P^{[h-1]}M)$. One further update sends $R(P^{[k]}M)$ to $(P^{[k]}M)^{[n]}P=R(P^{[k-1]}M)$ since $P^{[k]}M$ is constant for $k\ge1$. Thus there are far more levels available than the remaining $n-2$ steps. The answer has one leading lambda. At zero and one it is $C_0$ and P respectively. This sharpens one of the three wide bounds.

## A five-cycle on even inputs and a fixed point on odd inputs

**5037008.** Put $T_a b=b a(K^{[2]}b)$ and $X_{i+1}=X_i T_{X_i}$ from $X_0=M$. For $n\ge1$ abbreviate $T=T_M$, $Y=T_{X_1}$, so $X_1=T^{[n]}$ and $X_2=T^{[n]}Y$. Two ignored binders suffice to cancel T, since $T(K^{[2]}b)=b$.

The decisive calculation is
$$
T Y=M X_1(K^{[2]}M)(K^{[2]}Y)
    =T^{[n^2-1]}M(K^{[2]}Y).
$$
Indeed $M X_1$ iterates T exactly $n^2$ times. Its first call strips the two ignored binders. Now $T M=C_{n^n}(K^{[2]}M)=K^{[2]}M$, giving a two-cycle from M. Hence $T Y=K M$ for even n and $T Y=K^{[2]}Y$ for odd n.

* At even n, T exchanges $K M$ and $K^{[3]}M$. There are $n-1$ more T calls, giving $X_2=K^{[3]}M$. The next three updates discard one wrapper each and return exactly to M.
* At odd n, T exchanges Y and $K^{[2]}Y$. Thus $X_2=K^{[2]}Y$, $X_3=K Y$, $X_4=Y$. The next update gives
  $Y T_Y=X_1 Y(K^{[2]}X_1)(K^{[2]}T_Y)=X_2(K^{[2]}X_1)(K^{[2]}T_Y)=Y$.

All intermediate expressions normalize. In particular $T^{[n]}$ appends operands to its fresh variable repeatedly, retaining a neutral head under one binder, and Y also has a single binder with variable head. The wrappers cannot give zero because their contents never give I. Thus the output $X_n$ is numerical only on even inputs divisible by five, where it is M. Input zero agrees.

## Two self-applications

Both programs have the form $T T M$. We give the exact small products used to read their answers.

### A constant product table

For **5466698**, $T m a=m(a m)K$. Write $P=M T$, $Y_i=T^{[i]}K$. Then
$$T T M=P(K P)K=(T^{[n]}(K P))K=P[K]_n.$$
The last equality uses $T(K x)=K(x K)$ at each step. For $n\ge1$ this gives $Y_n[K]_{n-1}$. The key identity is

$$
Y_i Y_j=K K \qquad(i\ge1,\ j\ge0).
$$

First unfold $Y_i x=x Y_{i-1}\cdots Y_0[K]_{i-1}$ by induction. Prove the identity by induction on $i+j$.

* For $j=0$, $Y_1 K=K K$, $Y_2 K=Y_1 K$, and at $i\ge3$ the expansion begins with $Y_{i-1}Y_{i-3}$, giving $K K$ by induction. There remain $Y_{i-4},\ldots,Y_0$ when $i\ge4$, followed by $i-1$ K operands. At three or four these give $K K$ directly. At $i\ge5$ the result is $Y_{i-4}K[K]_4$ since $K K$ absorbs the first operand and leaves K. This again gives $K K$ by induction and $(K K)K K=K K$.
* For $j>0$, start with $Y_j Y_{i-1}$, giving $K K$ by induction. At one and two the remaining operands give $K K$ directly. At $i\ge3$ the result is $Y_{i-2}K[K]_2$ by the same calculation, so induction applies.

The answers at zero and one are I and $Y_1$. From two on they alternate between $K K$ on even n and K on odd n. None scores.

### A three-cycle with unbounded payload

For **5466914**, $T m a=a m I(K m)$, $Y_i=T^{[i]}I$. The result is $Y_n(K T)$. At zero this is $K T$. For positive n it is
$$T I(K Y_{n-1})=Y_{n-1}I(K I).$$

Write $Z_i=Y_i I$, so $Z_0=I$ and $Z_{i+1}=Z_i(K Y_i)$. In addition $Y_{i+1}(K V)=V I(K Y_i)$. Directly $Z_1=K I$ and $Z_2=I$. If $Z_j=I$ for $j\ge2$ then
$$
Z_{j+1}=K Y_j,\qquad Z_{j+2}=Y_j,\qquad
Z_{j+3}=Y_j(K Y_{j+2})=Z_{j+2}(K Y_{j-1})=Z_j=I.
$$

Every $Y_i$ normalizes, with a nonempty variable-headed body under one binder for $i>0$. At inputs one and two the answer is $K I=C_0$ and I respectively. Thereafter the $Z_j=I$ phase gives $C_0$ at every positive multiple of three. The other phases give $Y_j$ and $Y_j(K I)=K Y_{j-1}$, both misses since $j\ge2$.

## Replay and limits

Run `python3 candidates35.py` in the repository root. The script checks the named sources, ledger and zero-based ranks, a finite selection of direct β reductions, and small instances of the product identities. The infinite claims are the handwritten inductions above. There is no inference of nontermination from a timeout, and no assertion that the whole 35-bit race has been decided.
