# 481. Fifteen answers on the 35-bit shortlist

The 35-bit search in [note 302](302-census.md) left 107 unrestricted candidates. Of those, [28 had no demonstrated failure of totality](../results/partial37/next35.csv). Here are **fifteen exact numerical domains** from those 28. Each running record through N is at most N. This removes these rows even from the unrestricted race.

Take $M=C_n=\lambda f x.f^{[n]}x$, where brackets denote iteration. Apply each closed program to M and use full normal-order β-normalization without η. Only a literal $C_k$ scores k. A miss may be a wrong shape or a divergence. We use $I x=x$, $K x y=x$, $D x=x x$, $R b c=c b$. An unapplied positive composition power $P^{[j]}$ denotes $\lambda t.P^{[j]}t$. We use the notation only where the corresponding abstraction is supplied or obtained by β. Let $[u]_j$ after a term denote j consecutive operands u.

In the table, letters name the functions in the sections below. The ranks are zero-based at size 35. The [checker](../shortlist35.py) constructs every closed BLC source from ordinary notation and compares it with both the census and the rank enumerator.

| Rank | Expression after input | Hits and scores |
|---:|---|---|
| 4594194 | $M\,(\lambda a.M(a R))\,(K M)$ | 1 at 1 |
| 4594715 | $M\,(\lambda a.M a R)\,(K M)$ | 1 at 1 |
| 5199727 | $M\,(\lambda a.a(a R))\,M\,M$ | None |
| 5200156 | $M\,(\lambda a.a a R)\,M\,M$ | None |
| 5169788 | $M\,H\,I\,M$ | n at every even n |
| 4707035 | $M\,(\lambda a.a(H a))\,I$ | 1 at the positive multiples of four |
| 4706286 | $M\,(\lambda a b.a a b(K b))\,I$ | None |
| 5036643 | $M\,(\lambda a.a(\lambda b c.a c(K c)))\,M$ | 0 at 0 |
| 5036625 | $M\,(\lambda a.a P)\,M$ | 0 at 0 |
| 5048872 | $M\,(\lambda a.a W a)\,M$ | 0 at 0 |
| 5029547 | $M\,(\lambda a b c.a(a c)b)\,M$ | 0 at 0 |
| 5029627 | $M\,(\lambda a b c.a a c b)\,M$ | 0 at 0 |
| 4440164 | $M\,(\lambda a b.b a b)\,M\,D$ | None |
| 5037073 | $M\,(\lambda a.a(\lambda b.a M(b b)))\,M$ | 0 at 0 |
| 5041462 | $M\,(\lambda a.a a(\lambda b c.b(c c)))\,M$ | 0 at 0 |

Here $H a b c=a c b$, $P b c=b c(K b)$ and $W b c d=b c$. The two occurrences of $K M$ in the table are written $\lambda a.m$ under the original binder. Similarly $K b$ in the source stands for a single unused binder around b. These abbreviations describe the reductions, with no extra cost in bits.

## Four reversal programs

The [32-bit champion](https://github.com/rain-1/lambweh/blob/f622a9ee977e35bddd14d5e2062c49e4c8250f7d/reports/278-champion.md) uses reversal stacks above a numeral. Here the base can be **the reversal itself**. Define

$$
X_i(B)=R^{[i]}B,\qquad U_i=X_i(R),\qquad P_h=\lambda t.R^{[h]}t.
$$

Every $X_i(B)$ for $i>0$ sends y to $y X_{i-1}(B)$. In particular $X_i(B) R=X_i(B)$ and $X_i(B) X_i(B)=B B$, the latter by cancelling pairs. At the special base R the whole multiplication table is

$$
U_i U_j=\begin{cases}
U_{i-j}&i>j,\\
U_{j-i+1}&i\le j .
\end{cases}
$$

The result always has positive index. Any positive composition power of a positive $U_i$ normalizes with a single leading lambda because it appends repeated operands to the bound variable. A power $P_h$ of R itself, $h>0$, has two initial lambdas but body $b\,u$ with b the **inner** variable. This excludes every numeral, including zero. All these terms normalize by expanding a finite stack under a fresh binder.

Take $n\ge2$.

* **4594194.** From $K M$ the first two updates give $C_{n^n}$ and $P_{n\cdot n^n}$. Every later update takes a positive composition power of some $U_i$, allowing $i=0$, to a positive power of some $U_j$ with $j>0$. Indeed the operand R first reduces the old power to a positive $U_j$.
* **4594715.** The first two updates give M and $P_{n^n}$. The next gives $U_{n\cdot n^n}$, since the update is $a^{[n]}R$. The multiplication table keeps every later result in positive U.
* **5199727.** The first update on M gives $P_{n^2}$, the second on $P_h$ gives $X_{2h}(R)$. The update sends any positive $X_i(R)$ to $R R=U_1$. Thus the final operand M receives some $U_{i-1}$, leaving a nonnumerical power.
* **5200156.** The first update gives $P_{n^n}$. Write $h=n^n$. The second gives
  $P_h P_h R=X_h(P_h)R=X_h(P_h)$.
  That stack is now fixed because its square reduces to $P_h P_h$. The final application is $M X_{h-1}(P_h)$, a positive power of an appender since $h>1$.

At zero the first two rows give $K C_0$, the last two I. At one the first two give $C_1$, the last two $R C_1$.

## A four-phase distinction that η would erase

Set $E=\lambda b c.b c=C_1$. For **5169788** the sequence from I under H goes to R, then E, then R, and alternates forever. The last operand M therefore gives M on even inputs, including zero, and $R M$ on odd inputs.

For **4707035** use $a\mapsto a(H a)$. The sequence from I becomes

$$
R,\quad R E,\quad \lambda c.c E E,\quad E,\quad R,\ldots
$$

For the third arrow after reaching R, the expression is $H(\lambda c.c E E)\,E\,E=E E E E=E$. Of these four only E is numerical. I at input zero is a different normal form.

## Counting ignored arguments backwards

Two apparently recursive applications terminate because each fresh copy of the ignored argument contains one more binder. For **4706286** put $X_i b=b[K b]_i$. Thus $X_0=I$. For $1\le d\le i$,

$$
X_i(K^{[d]} X_i)=X_i[K^{[d+1]}X_i]_{i-d}=X_i.
$$

At $d=i$ no operands remain. Descending in d, every trailing operand in the middle expression uses the very next case already established. Hence $X_i X_i=X_i$ too, since its expansion supplies i copies of $K X_i$ to $X_i$. This includes i zero directly. The update now gives exactly $X_{i+1}$ and the final $X_n$ has only one initial lambda.

For **5036643** fix $n\ge1$ and put

$$
V_i c=(c^{[n]}(K c))[K c]_{i-1}\qquad(i\ge1).
$$

For the same range $1\le d\le i$ we again have
$V_i(K^{[d]} V_i)=V_i[K^{[d+1]}V_i]_{i-d}=V_i$.
Indeed the first n applications of a constant function return its constant value, cancelling the first binder. The remaining $i-1$ operands carry out the same downward induction. Now the step takes M to $K V_1$, then to $V_1$. From $V_i$ it supplies $K V_{i+1}$ to $V_i$, giving $V_{i+1}[K^{[2]}V_{i+1}]_{i-1}=V_{i+1}$. These terms normalize without scoring. The first state has two lambdas but the inner variable heads a nonempty application. Later states have one lambda. At zero the result is $C_0$.

### A second triangular calculation

For **5036625**, let $U_0=P$ and $U_{i+1}=P U_i$. For every $i\ge1$,

$$
U_i z=P z\,(K U_0)\cdots(K U_{i-1}),\qquad
U_i(K^{[2]}X)=X\,(K U_1)\cdots(K U_{i-1}).
$$

The second identity follows by using $P(K^{[2]}X)(K U_0)=X$. Put $B_i=U_i(K^{[2]}U_i)$. Then $B_1=U_1$ and for $i>1$,

$$
B_i=U_i(K U_1)\cdots(K U_{i-1})=U_1 .
$$

Indeed $U_i(K U_1)$ reduces to $U_1(K^{[2]}U_1)(K U_1)\cdots(K U_{i-1})$. The initial value is $B_1$, and $U_1(K U_j)=B_j$ for every $j\ge1$. Induct on i, using only smaller j in both lists.

The first two states from M are the composition power $P^{[n]}$ and $U_n$. To get the third use $U_n P=U_1(K P)(K U_1)\cdots(K U_{n-1})$. The first two operands give $K P$ then P. The next gives $P(K U_2)=K B_2=K U_1$, the next $U_1$, and all subsequent operands preserve $U_1$. At $n=3$ this stops on $K U_1$. At $n\ge4$ it reaches $U_1$ and the remaining updates cycle through $K P,P,U_1$. Each $U_i$ for positive i has a normal form with one leading lambda by its displayed expansion, since the fresh variable heads $P z(K U_0)$. The other states are nonnumerical too. At zero, one and two the results are respectively $C_0,P,U_2$.

### Five spare binders

For **5048872**, set $A=M W$. The step $a\mapsto a W a$ reaches $W^{[n]}M$, then $K^{[n-1]}A$ because $(W^{[j]}t)y=K^{[j]}(t y)$. Each subsequent update removes two outer K binders while at least two are present.

* For odd $n\ge5$ we reach A after $2+(n-1)/2$ steps. The next update gives $K^{[n]}(W A)$. The remaining $(n-5)/2$ steps leave five K binders.
* For even $n\ge4$ we reach $K A$ after $1+n/2$ steps. The next gives $A(K A)=K^{[n+1]}A$. The remaining $n/2-2$ steps again leave five.

All payloads normalize by the W formula. At inputs zero through three the respective answers are $C_0$, $W C_1$, $K A$ and A. For these positive inputs every answer has at least three leading lambdas.

## Looking only at the two outer variables

Any reduction to $\lambda b c.c\,u\ldots$ excludes a numeral, as does a reduction to $\lambda b c.b^{[p]}(\lambda z.u)$ for positive p. The rigid variable heads persist during normalization. These tests are valid even if u diverges.

For **5029547** the first update on $M$, $n\ge1$, gives $V b c=c^{[p]}b$ with $p=n^2$. The second gives $b^{[p]}(V c)$, leaving an abstraction at the innermost argument. The update $a(a c)b$ interchanges the patterns
$$
b^{[p]}(\lambda z.u),\qquad c^{[p]}(\lambda z.v)
$$
under the two initial binders. From the second it is direct substitution. From the first pattern the result starts with p iterations of $a c$. Exposing just the outermost of these produces $c^{[p]}$ applied to an abstraction, independently of the payload. This proves exclusion for every positive n. We leave the normalization of the hidden payloads undecided.

For **5029627** the first update gives $V b c=c^{[p]}b$ with $p=n^n$. The second gives $(c^{[p]}V)b$. If a has body $(c^{[p]}V)\,u_1\cdots u_j\,b$ with closed normalizable operands, the update $a a c b$ inserts precisely one further operand a before b. Thus every such stage normalizes and misses. Both programs return $C_0$ at zero.

## When the only possible answer is a binary tree

For **4440164** put $X_0=M$, $X_{i+1}b=b X_i b$. The result is $X_n D$. A block at rank i is a positive composition power of $X_i$. At rank zero treat the single copy M as a block too. For $n\ge1$, a block applied to a block preserves the rank of the **right** operand. Indeed a single M takes a power. A single positive $X_i$ applied to a rank-j block Y gives $(Y X_{i-1})Y$. Both applications use smaller rank sums and the first returns rank $i-1$. Iterating the single-copy result proves closure of blocks, as in [note 51](51-depth.md#changing-one-application-changes-the-induction).

Now every $X_i$ maps a positive composition power of D to another such power. This holds for M directly. For $i>0$ the term $D^{[q]}X_{i-1}$ has rank $i-1$, by applying the preceding rank theorem to each self-application. Hence
$$
X_i(D^{[q]})=(D^{[q]}X_{i-1})(D^{[q]})
$$
is a positive power of D by induction. On a fresh variable such a power produces a finite binary tree under one binder, with no numerical score. At zero the result is I, again a miss.

## Two latent head divergences

In each case the second update has no full normal form, because applying it to **any** operand produces no weak head normal form. All updates from the third onward lack even a weak head. We may contract finite redexes before exhibiting the forced head call since a term with a weak head normal form retains one under reduction, by confluence.

**5037073.** For $n\ge2$ write $L_p b=C_p(b b)$. The first update gives $L_p^{[n]}$ for $p=n^n$. This maps any positive numeral to another by exponentiation. In particular its value at M is some $C_q$ with $q>0$. Thus the second update gives $L_p^{[n]}L_q$. Now
$$
(L_q L_q)t\longrightarrow_\beta^* (L_q L_q)^{[q]}t.
$$
This repeats a head call with a new operand, forever. The same calculation shows that $L_p L_q$ applied to anything must make such a call. Further surrounding $L_p$ preserve the obstruction, since $L_p u$ applied to an argument demands $u u$ on an argument. All subsequent updates require the previous result on an operand.

**5041462.** Here put $P b c=b(c c)$, so $(P^{[h]}t)y=t(D^{[h]}y)$. The first update gives $P^{[h]}$ with $h=n^n$. The second gives $P^{[h]}(D^{[h]}P)$. But $U=P P$ satisfies $U U=P(U U)$, so $(U U)t$ demands $(U U)(t t)$ by head reductions. This never ends. Since $D^{[2]}P=U U$, already $D^{[3]}P$ diverges at weak head. Here $h\ge4$. Hence applying the second result to any operand forces divergence. The remaining self-applications preserve it.

At zero both programs return $C_0$. At one they give $L_1$ and P respectively. Both normalize to nonnumerical forms.

## Replay and limits

Run `python3 shortlist35.py` from the repository root. The script compares source terms to their archived BLC and independent ranks, performs direct reductions at zero and one for all rows, and checks longer prefixes for selected rows. It also checks the reversal table, the four-phase orbit and two triangular identities on small instances. Its printed profiles are predictions from the mathematical arguments above. No finite trace is used to establish a tail.

These fifteen entries reduce the old 28 to [13](../results/round482/next35.csv) and the 107 to 92. [Note 482](482-odd.md) collects the updated comparison. They do not yield a maximum at 35 bits. In particular a bounded numerical record by itself says nothing about the possible size of a nonnumerical normal form.
