# 599. The duplicator that waits until sixteen

**At 36 bits one program returns its input at 0, 4 and 11.** On the other thirteen inputs below sixteen it returns a normal form of the wrong shape. From sixteen onward it diverges before weak head. We can read the entire transition from a calculation on pairs of small integers. The long delay is caused by **unused binders**.

This note settles all eleven [remaining unrestricted comparisons](../results/round597/open.csv) whose ranks exceed ten million at 36 bits, plus a [wide bound](../results/round597/total36.csv). All twelve records fall eventually below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md). One actually builds a hierarchy. The others together score at just six input-program pairs, counting repeated zeros.

Use full normal-order β reduction including under lambdas, without η. Only a literal $C_t=\lambda f x.f^{[t]}x$ scores t. The running maximum starts at $-1$. Supply $M=C_n$ for free. Write $K a b=a$, $I a=a$, $R a b=b a$. Brackets in a superscript mean iteration. Write $u[v]_k$ for u with k successive operands v. In the first nine rows the closed program is $(\lambda x.x x)H$. The next two use $(\lambda x.x(x x))H$, and the last uses $(\lambda x.x x x)H$. H always has the displayed body under $\lambda a b$ except at 10183816 where it has just $\lambda a$. The notation $K^d z$ abbreviates d unused binders around z.

| Rank | Body | All numerical scores as input ↦ index |
|---:|---|---|
| 10177271 | $a(a b a a)$ | None |
| 10179541 | $b a b(a I)$ | None |
| 10179720 | $a(b a)(K^2 b)$ | 0 ↦ 0, 4 ↦ 4, 11 ↦ 11 |
| 10179790 | $a b a(a a)$ | None |
| 10179925 | $b(R b)(b a)$ | Every input from two, recurrence below |
| 10180350 | $b a(K b)(K a)$ | 0 ↦ 0, 3 ↦ 3 |
| 10181559 | $b a(K^2 b)a$ | None |
| 10181693 | $a b a a a$ | None |
| 10183816 | $a(\lambda b.a(a I b))$ | None |
| 10305038 | $b a(R b)$ | None |
| 10305040 | $b a(b(K b))$ | 1 ↦ 1 |
| 10313077 | $a(b(R b))$ | None |

All equations below use forward reductions or equality by β conversion for a normal form comparison. A strict demand means that exposing a weak head requires exposing the marked operator first. In a divergence cycle begin with a genuine head contraction. Subsequent forward simplifications and selecting demanded operators cannot increase a putative finite weak-head cost, by [the spine lemma](115-spine.md). Therefore a cycle of strict demands suffices even with arbitrary trailing arguments. We treat positive n unless otherwise indicated. The small exceptions are checked in [fixed599.py](../fixed599.py).

## Turning unused binders into a counter

For **10179720** expand $H H M$ twice. This gives $(M H)(K M)(K^4 M)$. Put $X_0=K M$ and $X_{i+1}=H X_i$. The answer is $X_n(K^4 M)$. Here is all the algebra required for reducing large levels.

$$
\begin{aligned}
 X_{i+1}z &= X_i(z X_i)(K^2 z),\\
 X_1 z &= K^2 z,\\
 X_2 z &= K(z X_1),\\
 X_3 z &= z X_2 X_1 .
\end{aligned}
$$

Every $X_i$ from level three demands z, by induction. A positive wrapper count means the next argument is discarded and the count drops by one. This produces the following finite reduction table, directly checked by the script. It records r when the output is $K^r M$.

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| r | 0 | 6 | 4 | 2 | 0 | 4 | 14 | 8 | 2 | 4 | 20 | 0 | 4 | 2 | 4 | 30 |

The first four entries use $X_0,\dots,X_3$ directly. At positive n a numerical operator fixes any wrapped value and acts on $X_i$ by forming an n-fold composition. Nothing larger than this extra kind of state is needed in the table. An unknown operation raises an exception.

The turning point is the cycle

$$
 X_7(K^7 X_7)
 \to^* X_3(K^3 X_7)(K^6 X_7)(K^7 X_7)(K^8 X_7)(K^9 X_7)
 \to^* X_7(K^7 X_7)(K^8 X_7)(K^9 X_7).
$$

The call comes back with two more operands. To see the connection to all large n, three finite identities from the same recurrence suffice.

$$
 X_{11}X_{10}=K^2 X_{10},\qquad X_{12} X_{11}=K^2 X_{10},
 \qquad X_{10} X_8=K^8 X_7.
$$

These identities use only positive levels. In particular they hold independently of n. Now $X_{12} X_{12}$ demands $X_{11}(K^2 X_{10})$ by the second identity. This demands $X_{10}(K X_{10})$, then $X_9 X_{10}$, then $X_8(K^8 X_7)$ by the last identity. The next demand is the cycle. Every $X_i X_i$ with $i>12$ demands $X_i X_{i-1}$, which demands $X_{i-1} X_{i-1}$. Thus the diagonal diverges at every level from twelve.

For $n\ge16$ write $j=n-5$. Stripping the four initial wrappers gives a demand for $X_{j+1}M$, then $X_j(M X_j)$, then

$$
 (M X_j) X_{j-1}=X_j^{[n]}X_{j-1}.
$$

For $j\ge13$ the very first call forces the diagonal at $j-1$. For $j=11$ the second call is $X_{11}(K^2 X_{10})$. At $j=12$ the first call gives $K^2 X_{10}$ and the seventeen calls together give $K^2 X_{10}$, as checked by the finite recurrence. The surrounding $X_{11}$ now forces the cycle. This proves the claimed exact cutoff.

The checker evaluates operands eagerly only to construct finite forward reductions. If it encounters the cycle under a wrapper constructor or inside an iteration without a strictness proof, it refuses the argument. This matters because a divergent subcalculation may be discarded here.

### Synthesizing the loop for arbitrary padding

Replace two by any $d\ge2$ in $H a b=a(b a)(K^d b)$. The full program gives $(M H)(K^{d-1}M)(K^{2d} M)$. Each application of H to $K^s M$ at $s\ge2$ removes one wrapper. So for $n\ge d-2$ the answer is $Y_{n-d+2}(K^{2d} M)$ where $Y_0=K M$ and $Y_{i+1}=H Y_i$. Induction gives

$$
 Y_i z=K^{d+1-i}(z Y_{i-1}\cdots Y_1)\qquad(1\le i\le d+1).
$$

From level $d+1$ onward every operator is strict. For $i\ge2d+2$ and $k\ge i-1$, expand $Y_i(K^k Z)$ down to level $d+1$. The result starts with $K^{k-i+1}Z$, followed by operands $K^s Z$ for consecutive s from $k-i+2+2d$ to $k+d$. Whenever there are enough operands, the first one that reaches Z has exponent $2k-2i+3+2d$. **Solve for that exponent to equal k.** This gives $k=2i-2d-3$, which satisfies the constraints and leaves exactly d further operands. Taking $Z=Y_i$ produces a strict return for every such i and d.

The function **diagonal** in the checker searches for a level h whose diagonal demands one of these loops. Successful reductions use just positive levels, so they hold independently of M. As before all higher diagonals then diverge. For $n\ge h+3d$, stripping $2d$ wrappers forces $Y_j^{[n]}Y_{j-1}$ with $j=n-3d+1\ge h+1$, proving divergence. The checker finds $(d,h)$ pairs $(2,12),(4,16),(9,29),(10,28),(15,65),(19,78),(25,101)$. These yield tail bounds. Only the original two-wrapper case has the sharper cutoff proof above.

## A numerical hierarchy, with an extra tower on each return

The [wide bound](285-word-budget.md) for **10179925** can be made much sharper. Put $X_i=H^{[i]} M$. At $n\ge2$,

$$
H H M=M(R M)(M H)=X_n[M]_{n-1},\qquad
 X_{i+1} C_t=C_t(R C_t)(C_t X_i)=(X_i^{[t]}C_t)[C_t]_{t-1}.
$$

Indeed $C_t(R C_t)$ supplies t copies of $C_t$ to its operand. Let $E_t(u)=t^u$. The first call from $X_0$ exponentiates a numeral. Inductively all further calls on numerals of index at least n do likewise or return the result of iterating other calls. Writing $X_i C_t=C_{x_i(t)}$, we get

$$
 x_0(t)=t^n,\qquad
 x_{i+1}(t)=E_t^{[t-1]}(x_i^{[t]}(t)),\qquad
 \text{score}(n)=E_n^{[n-2]}(x_n(n)).
$$

For $t\ge n\ge4$ we have $F_1(t)\le x_0(t)< F_4(t)$ and $E_t(u)<F_4(u)$ whenever $u\ge t$. Thus $F_{i+1}(t)\le x_i(t)\le F_{2i+4}(t)$. The upper step charges at most $2t$ calls at the preceding level, which two successor rows cover. The first call at the successor row reaches an input at least t, so two such calls suffice. In particular at n the score lies strictly between $F_\omega(n)$ and $F_{2n+6}(n)$, itself below $F_\omega^{[2]}(n)$ eventually. Taking the maximum through n preserves these bounds. This embeds a genuine Ackermann-scale calculation into a program with a duplicated operator.

## Three small recurrences

In each case set $X_{i+1}=H X_i$.

**10179541.** Start at $X_0=M$. We have $X_i I=I$ by induction from $M I=I$. Put $Y=H I$, so $Y z=z I z I$. Then

$$H H M=X_n Y=Y X_{n-1} Y I=I Y I=Y I=I.$$

**10180350.** Start at $X_0=K M$. The answer is $X_n(K H)$. Define $P_i=X_i(K^2 X_i)$. Then $P_0=M$, and

$$
 X_i(K a)=P_j(K X_{i-1})\quad(a=X_j,\ i>0),\qquad
 P_{i+1}=X_{i+1}(K X_i)=P_i(K X_i).
$$

The first equality uses $X_i(K a)=a(K^2 a)(K X_{i-1})$. Thus from $P_{3r}=M$ the next two states are $K X_{3r}$ and $X_{3r}$. To return to M at the third, at $r=0$ use $X_0=K M$. Otherwise

$$
 X_{3r}(K X_{3r+2})=P_{3r+2}(K X_{3r-1})
 =X_{3r}(K X_{3r-1})=P_{3r-1}(K X_{3r-1})=P_{3r}.
$$

The final result $X_n(K H)=P_{n-1}(K^3 H)$ is $K^3 H$ at residue one and $X_{n-2}$ at residue two. At multiples of three it is $X_{n-3}(K^3 H)$, giving M at three and H thereafter. Positive X levels normalize to one binder before a variable head, $X_0$ is constant, and H has the wrong head for a numeral.

**10181559.** Start at $X_0=K^2 M$. We want $X_n H$. For $i>0$ put $A_i=X_i X_i$ and $B_i=X_i X_{i-1}$, with $A_0=K M$. Then

$$
 X_i H=B_i,\qquad B_i=A_{i-1}(K^2 X_{i-1})X_{i-1},\qquad
 A_i=B_i(K^2 X_i)X_{i-1}.
$$

Indeed $H X_{i-1}(K^2 H)=H X_{i-1}$. These equations yield $B_1=X_0$, $A_1=M$, then $B_i=K X_{i-1}$ and $A_i=M$ for $i\ge2$. The answer always has an unused leading binder.

## Two numerical prefixes that conceal the wrong head

For **10177271** put $X_i=H^{[i]}M$. Then $X_{i+1}z=X_i(X_i z X_i X_i)$. Each $X_i$ maps positive numerals to positive numerals, by simultaneous induction with the diagonal $X_i X_i$ being numerical. For the mapping claim use $N X_i X_i=X_i^{[t]}X_i$ when $N=C_t$. For the diagonal, $X_1 X_i=M(M X_i M M)$ is numerical by the new mapping claim at i. Continue up $X_j X_i$ for $j=2,\ldots,i$ using only the mapping and diagonal at $j-1$.

Hence $H M H H=M(M H M M)H=M(X_n M)H$ reduces to a composition power $A=\lambda z.H^{[p]}z$ for some positive p. The overall answer $H A$ is $\lambda b.A(A b A A)$. For fresh b, $D_i=H^{[i]} b$ satisfies $D_{i+1}z=D_i(D_i z D_i D_i)$, so $D_i z$ has head b with one operand by induction. Now $A b A A=D_p A A$ already has head b with two operands. Each application of H to a term with that head produces an abstraction whose body after supplying one fresh argument still has head b with at least two operands. Thus the original answer cannot be numerical.

For **10181693** again put $X_i=H^{[i]} M$. Now $X_i z$ for $i>0$ starts with $M z M M M$, followed by three copies of $X_j$ for each $j=1,\ldots,i-1$ in increasing order. Write N for positive numerals and P for positive composition powers of $X_1$.

The first level maps N to N and its diagonal is numerical, since $X_1 X_1=M X_1 M M M$. Thus P on either N or P gives N. For each $i\ge2$,

* $X_i$ on either N or P gives P,
* $X_1 X_i$ gives N and $X_i X_i$ gives P.

For the induction, the initial $M z M M M$ gives N when z is N or P. The three copies of $X_1$ then give P, since the first two give a numeral. Each subsequent triple for $1<j<i$ starts with $P X_j$, numerical by $X_1 X_j$ and the mapping on N. The next two copies of $X_j$ give P, since the diagonal is P and $X_j$ preserves P. This proves the first assertion. Consequently $M X_i M M M$ is numerical, and the same triples prove the diagonal. Thus $X_n M M$ is numerical.

The source reduces to $H M H H H = X_n M M H H$. The numerical prefix leaves $H^{[p]} H$ for some $p>0$. Already $H H b=b H b b b H H H$ for fresh b. Each higher level just appends more operands. There is only one initial binder.

## Divergence from literal and generated self-applications

**10179790.** $H H$ reduces to $\lambda b.b H b(b b)(H H)$, embedding itself. All binders in the program and positive inputs use their arguments. The [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization) rules out a full normal form, since one can choose an infinite reduction. At zero the whole expression reduces to $H H$.

**10183816.** Write $G_a b=a(a I b)$, so $H a=a G_a$. Then $H I$ reduces to I and $G_H$ reduces to H, by contracting under the binder. Thus $H H\to H G_H\to^* H H$. The first step is at the head, so every input diverges before weak head.

**10305040.** Put $F=H H$. At positive n the program gives $F^{[n]}(K M)$ since $M(K M)=K M$. The first two steps give $N=M M=C_q$ then $X_q$ with $X_i=H^{[i]}(K N)$. Indeed $F y=y H(y(K y))$, so $F N=N H(K N)$.

For $i>0$, $X_i z=z X_{i-1}(z(K z))$. Consequently $X_i(K a)=a a$. Write $D_i=X_i X_i$. We have

$$
 D_1=(N N)D_1,\qquad
 D_i=(D_{i-1}D_{i-1})D_i\quad(i\ge2).
$$

For the first identity $X_1 X_0=N N$ follows from $X_0=K N$. In the second $X_i X_{i-1}=D_{i-1}D_{i-1}$. The first equation forces another $D_1$ **with an operand** whenever one is supplied, since the numeral $N N$ has positive index. This proves divergence before weak head with an operand. Therefore $D_i$ diverges even without one for $i\ge2$.

Now $F X_q$ demands $X_q H=X_q(H(K H))$. Put $T=H(K H)$. For $q>1$,

$$
 X_q T=T X_{q-1}(T(K T))= X_{q-1}(K H)D_{q-1}(T(K T))
 = H H D_{q-1}(T(K T)).
$$

This forces $D_{q-1}$ with operands. Every further F is strict, so all inputs from three diverge before weak head.

## Reversals of an operator

**10305038.** Now $F=H H$ satisfies $F y=y H(R y)$. The program gives $F^{[n]}(R M)$. At $n\ge2$ the first step yields a positive numeral because

$$
 F(R M)=M(R M)(R^3 M)=M(R^2 M)[M]_{n-1}.
$$

Here $R^j$ denotes j nested reversals. The first M operand gives $M[R M]_n$. Two appends of $R M$ to a positive numeral give another numeral, since the first result appends copies of M and the second supplies those copies to $R M$. At odd n one unpaired append leaves a list of M's which the next M operand turns into a numeral. All later M operands preserve numericality.

Let $N=C_q$ be that first result, with $q\ge2$. The second is $F N=T_q$, where $T_j=H^{[j]}(R N)$. These terms normalize. At positive j they have just one initial binder, $T_j z=z T_{j-1}(R z)$. The third step gives

$$
 F T_q=T_q H(R T_q)=H N[R^2 H]_q(R T_q).
$$

Indeed $T_j H=T_{j-1} H(R^2 H)$ and $T_0 H=H N$. The first append gives $H N(R^2 H)=N(R H)(R^3 H)=H(R^2 H)[H]_{q-1}$. Thus H faces two operands of the form $R^a H,R^b H$, allowing exponent zero. This condition persists forever. One H step yields $(R^b H)(R^a H)(R^{b+1} H)$. Cancel pairs by $(R u)(R v)=u v$ until the head is H, performing one last reversal if necessary. There are again two operands of that form. This proves divergence before weak head for every n from three.

**10313077.** Put $Y=M(R M)$. The answer $H H H M$ reduces to $Y(R Y) H=M Y[M]_{n-1}H$ since $H(R H)z=z(R z) H$. At $n\ge2$ the prefix is numerical. Indeed $M Y$ appends $n^2$ copies of M to its first operand. A positive numeral applied to H gives $\lambda z y.z(G^{[p]}y)$ with $G u=u(R u)$ and $p>0$, using $H z y=z(G y)$. On a variable y every positive iterate of G is normalizable and has head y with at least one operand. Hence no numeral results.

## Reproduction and limits

Run **python3 -B fixed599.py** at the project root. It reconstructs the twelve BLC sources from the table, checks their ranks against the archived queues, compares small input normal forms and replays the finite wrapper reductions. The script checks the explicit cycle as a demand target. Its expansion and the arbitrary-level inductions are handwritten. The remaining records are certified by their individual arguments, without a Lean formalization.
