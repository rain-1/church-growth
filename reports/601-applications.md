# 601. Twelve ways to feed an operator its own history

At 36 bits a cluster of [unranked programs](../results/round597/open.csv) has the form $P\,m=m\,S\,m$. All twelve have running numerical records eventually below $L=F_{\omega\cdot2}$. The most striking is **9375368**. Starting from a numeral of even index s, three steps update that index by roughly $s^2/2$ repetitions of $t\mapsto t^t$. Starting instead from any odd index at least three, the second step already diverges before weak head.

[Recognizer and replay](../applications601.py) · [The three-step calculation](#a-self-power-clock-or-an-infinite-call) · [The multiplication table](#a-hierarchy-whose-diagonals-are-all-numerical)

Count the closed BLC source in bits, supplying $C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction under lambdas, without η. Only a literal $C_j$ earns j. Keep the maximum through cutoff N, starting at $-1$. Write $K a b=a$, $R a b=b a$. In source syntax $K a$, $K^2 a$ and $R a$ abbreviate $\lambda b.a$, $\lambda b c.a$ and $\lambda b.b\,a$ respectively. The uppercase M in three updates is the original $C_n$.

| Rank | $S a$ | Conclusion for $n\ge2$ |
|---:|---|---|
| 9374561 | $a(\lambda b c.a(b(K c)))$ | Always finishes, never scores |
| 9374673 | $a(\lambda b c.c\,a(K b))$ | Always finishes, never scores |
| 9374730 | $a(\lambda b c.c(K b)a)$ | Always finishes, never scores |
| 9374771 | $a(\lambda b c.c(K a)b)$ | If it scores, the index is n |
| 9375366 | $a(\lambda b.b\,a(R b))$ | Always finishes, record below L eventually |
| 9375368 | $a(\lambda b.b\,a(b(K b)))$ | Hits precisely at multiples of six, diverges on odds |
| 9375565 | $a(\lambda b.b(b\,a)(K b))$ | Always finishes, scores n on a periodic set |
| 9376101 | $a(a(\lambda b.b\,a(K b)))$ | Always finishes, scores n on a periodic set |
| 9376977 | $a(a\,M\,R)$ | Always finishes, record below L eventually |
| 9383518 | $a\,a(\lambda b.b(K b)a)$ | Always finishes, never scores |
| 9384096 | $a\,M(a\,R)$ | Always finishes, never scores |
| 9387137 | $a\,M\,a\,R$ | Always finishes, record below L eventually |

At zero all return $C_0$. At one all finish with a miss, checked by ordinary β reduction. By the bounds proved below all twelve lose to [both D and B](597-frontier.md). The following sections give independent calculations, with local notation in each one. An unapplied iteration $F^{[p]}$ denotes the abstraction waiting for its argument.

## A self-power clock or an infinite call

For 9375368 let $T_X b=b\,X\,(b(K b))$, $S X=X T_X$. Start a round at $M=C_s$ with $s\ge2$, and write

$$F=T_M,\qquad U=S M=F^{[s]},\qquad G=T_U.$$

For any positive numeral Y and arbitrary Z,

$$F Y=K Y,\qquad F(K Z)=Z Z.$$

Indeed $Y M$ is numerical, and positive iteration of a constant function gives that same constant. Thus a pair of steps from $C_t$ gives $C_{t^t}$. The second outer update uses

$$F G=G M(G(K G))=M U(K M)(G G)=F^{[s^2]}(K M)(G G).$$

When s is even, $F^{[s^2]}(K M)=K Y$ where $Y=C_{\delta^{[s^2/2]}(s)}$ and $\delta(t)=t^t$. The self-call $G G$ disappears. Hence

$$S^2 M=F^{[s-1]}Y=K C_{b(s)},\qquad S^3 M=C_{b(s)},\qquad
 b(s)=\delta^{[(s^2+s-2)/2]}(s).$$

The first state U has just one initial binder since $F z$ calls the fresh variable z at its head and only adds normalizing payloads. The second has a surplus unused binder. The new index is even and the round restarts. On a positive multiple of six n the exact answer is $C_{b^{[n/3]}(n)}$.

For odd s at least three, $F^{[s^2]}(K M)$ is a numeral. The erased call becomes essential. First $U M=K Y$ for a numeral Y. Then $F U=U M(U(K U))=Y$. Consequently $U U=F^{[s-1]}Y$ and $U(K U)=F^{[s-1]}(U U)$ are both numerical. Now

$$G G\to G U(G(K G))\to^* C_q(G G),\qquad G U=U U(U(K U))=C_q,\quad q>0.$$

With any operand z, this returns to the same call on a possibly different operand, since $C_q(G G)z=(G G)^{[q]}z$. A finite weak-head cost for such a call would strictly decrease on each return by [the spine lemma](115-spine.md). The next F after $F G$ supplies M to a positive power of that self-call. It therefore diverges. Every later F or S demands its argument as operator.

In [our hierarchy](167-landmarks.md), $F_2(t)=t2^t$ and $F_3(t)=F_2^{[t]}(t)$. For $t\ge4$, $F_2(t)<\delta(t)<F_2^{[2]}(t)$, by comparing binary logarithms. Hence $F_3(s)<b(s)<F_3^{[2]}(s)$ eventually, since $F_3(s)>s^2+s$. At the last multiple of six $n\le N$ the first round exceeds N on a tail, and at least one further round exceeds $F_3(N)$. For the upper bound even $2n/3$ calls of $F_3$ from N fall short of $F_4(N)$. Earlier hits and the finite initial segment fit too. Thus

$$F_3(N)<R_P(N)<F_4(N)\quad\text{eventually}.$$

## Two clocks that discard the entire gain

Write $M=C_s$, $s\ge2$, and $K^j M=K^{[j]}M$. For both examples the operation $F=T_M$ cycles on

$$M\ \longrightarrow\ K M\ \longrightarrow\ K^2 M\ \longrightarrow\ M.$$

This follows by the constant-function identity. The same three transitions hold for $T_X$ with arbitrary X when the first transition is known, and we will specify the cases where it is used. Each intermediate $T_X$ or positive power used as an answer below normalizes to one binder before a variable head, since it calls the fresh argument directly and builds normalizing payloads. The wrappers on M have extra binders. Thus only the visits to M score.

### 9375565

Take $T_X b=b(b X)(K b)$, $S X=X T_X$, $U=S M=F^{[s]}$, $G=T_U$, $H=T_G$. Then $G M=M(M U)(K M)=F^{[s^3]}(K M)$, equal to $K M$, $K^2 M$ or M for s congruent to zero, one or two modulo three respectively. We get

$$F G=G(G M)(K G)=
\begin{cases}
 K M & 3\mid s,\\
 K G & 3\nmid s.
\end{cases}$$

Indeed $G(K M)=K^2 M$, $G(K^2 M)=M$, and at residue two $G M=M$. In the first case $S U=F^{[s-1]}(K M)=M$. In the second, $F(K G)=G(K^2 G)=G$. Consequently $S U=F^{[s]}G$ is G for even s and $K G$ for odd s.

To see what follows G, calculate $H U=U(U G)(K U)=G(K U)=U(K^2 U)=F^{[s-1]}U$, using $F^{[2s]}G=G$. Also $F U=U(U M)(K U)=F^{[2s]}M(K U)$ is $K M$ at residue one modulo three and M at residue two. The remaining $s-2$ steps in $H U$ therefore give M in both cases. Finally

$$S G=G H=H(H U)(K H)=H M(K H)=G^{[s^2]}(K M)(K H).$$

Now the cycle changes. G sends $K M$ to $K^2 M$ and $K^2 M$ to M. At residue one modulo three, M goes back to $K^2 M$. At residue two, M stays fixed. Thus $G^{[s^2]}(K M)$ equals $K^2 M$ exactly when s is odd and congruent to one modulo three. In that case $S G=K M$ and the next step returns M. In every other case with $3\nmid s$ we obtain $S G=K H$ and then H. The latter never comes back.

In fact $T_X(K Y)=Y(K^2Y)$ and $T_X(K^2Y)=Y$, so $T_X(K Y)=Y$ whenever Y itself is a $T_Z$. Put $J=T_H$. From $G H=K H$ we get $J G=G(G H)(K G)=G(K H)(K G)=H(K G)=G$, and hence $H J=J(J G)(K J)=G(K J)=J$. If $X=T_Z$, $Y=T_X$ and $X Y=Y$, then with $W=T_Y$ we obtain $W X=X(X Y)(K X)=Y(K X)=X$ and $Y W=W(W X)(K W)=X(K W)=W$. Thus from H onward the updates keep manufacturing new operators.

In summary, for $3\mid s$ the return period is two. For $3\nmid s$ it is five when $s\equiv1\bmod6$, and there is no return otherwise. Take $s=n$ and require n divisible by the period to obtain the score n.

### 9376101

Take $T_X b=b\,X(K b)$ and $S X=X(X T_X)$. Put $p=s^2$, $U=S M=F^{[p]}$, $G=T_U$, $H=T_G$. This time

$$S U=F^{[2p]}G,\qquad
 F G=G M(K G)=F^{[sp]}(K M)(K G).$$

By the three-step cycle the last expression gives M, $K M$, $K G$ for s congruent to zero, one, two modulo three respectively. In the first two cases $2p-1$ further F steps give $K^2 M$. Two more S steps remove its two wrappers, making the return period four.

In the last case $F(K G)=G(K^2 G)=G$, so $S U=G$. To compute $S G=G(G H)$ use

$$G H=H U(K H)=U G(K U)(K H).$$

For even s, $U G=G$. Thus $G(K U)=U(K^2U)=F^{[p-1]}U$. Since $F U=U M(K U)=M$, this gives $F^{[p-2]}M=K^2 M$. Therefore $G H=K M$ and $S G=G(K M)=K^2 M$. The period is five.

For odd s, $U G=K G$, whence $G H=G(K H)=H$. For this update too $T_X(K Y)=Y$ for $Y=T_Z$. If $X=T_Z$, $Y=T_X$ and $X Y=Y$, then with $W=T_Y$ we have $W X=X Y(K X)=Y(K X)=X$ and $Y W=W X(K W)=X(K W)=W$. Hence $S X=X(X Y)=Y$ and the law repeats. There is no return. Again, at $s=n$ the program scores n exactly when a period exists and divides n.

## A hierarchy whose diagonals are all numerical

Rank 9383518 uses $S X=X X(\lambda b.b(K b)X)$. Start at $X_0=M=C_s$ and write $T_i b=b(K b)X_{i-1}$ for $i>0$. If $X_{i-1} X_{i-1}=C_q$ then $X_i=S X_{i-1}=T_i^{[q]}$. The issue is whether this construction continues.

Allow any stored powers of count at least two at each positive level i, with arbitrary numerals of index at least two at level zero. Assume the preceding $X_j$ are stored in this way. The product of a numeral with a stored value preserves its level, multiplying a power count or exponentiating a numerical index. Each single $T_i$ fixes all numerals since $C_k(K C_k)=K C_k$. For $i,j>0$ the essential law is

$$
\operatorname{level}(T_i(T_j^{[q]}))=
\begin{cases}
i-1 & j\text{ odd},\\
0 & j\text{ even}.
\end{cases}
$$

To prove it note $T_j(K Z)=Z X_{j-1}$, so

$$T_i(T_j^{[q]})=\big(T_j^{[2q-1]}X_{j-1}\big)X_{i-1}.$$

Induct on $d=\max(i,j)$. First establish all cases with $i=d$ and $j<d$. All products in the displayed calculation then involve smaller levels. Next treat $j=d$ using the cases just proved to evaluate the inner iteration at levels below d.

* If j is odd then $j-1$ is even. The first call of $T_j$ sends $X_{j-1}$ to a numeral, which all later calls preserve. A numeral on $X_{i-1}$ gives level $i-1$.
* If j is even, $j-1$ is odd and all $2q-1$ calls preserve level $j-1$. The result is a stored power of $T_{j-1}$. On $X_{i-1}$ its first call gives either a numeral or level $j-2$, which is even. Its second call therefore gives a numeral. The count was at least two.

In both branches stored counts remain at least two. This includes the base at $d=1$, where $T_1$ fixes M. A stored power applied to itself thus returns a numeral. Even levels do so on the first action and odd levels take at most two actions. Since $X_0 X_0=C_{s^s}$ this sustains the entire hierarchy. Every positive iterate, however, has a single initial binder before the variable head, just by expanding the power on a fresh variable. No positive-length iteration scores.

## A single residue prevents a bad call

Rank 9375366 uses $T_X b=b X(R b)$ and $S X=X T_X$. A datum is a numeral of index at least two, or a nonempty appender $[u_1,\ldots,u_k]=\lambda z.z\,u_1\cdots u_k$ with data entries. As in [the appender lemma](287-append.md), these are closed under application. A numeral on a list repeats its entries, and a list supplies entries successively to its operand. For a list of height i acting on a datum of height j this uses products with a strictly smaller sorted pair of heights and finishes at height at most $\max(i-1,j)$. Here height is one plus the maximum entry height, with numerals at zero.

For a list X the update S gives data immediately, since $T_X u_1=u_1 X(R u_1)$ is a datum and the remaining operands are data. For $X=C_s$ write $F=T_X$, $U=F^{[s]}=S X$, $G=T_U$. The power U normalizes with a single leading binder. Both F and G send any datum back to data. For F this follows by closure. For G, a list supplies its first entry to U, so F works through it s times. For a numeral $C_k$,

$$G C_k=C_k U(R C_k)=F^{[sk]}(R C_k).$$

We must still account for the first step of $S U=F^{[s]}G$. It is

$$F G=G X(R G)=F^{[s^2]}(R X)(R G).$$

We need $V=F^{[s^2]}(R X)$ to be a **list of at least two entries**. Then $V(R G)=u_1 G\,u_2\cdots u_k$. A list $u_1$ supplies the first of its own entries to G, and a numeral $u_1$ repeats G on $u_2$. Either way the result is data.

Start with the singleton $R X=[X]$ of height one. Its image under F is a list of $s^s$ copies of $R X$ since $(R X)X=X X$. The orbit uses the [tower calculation](260-restarts.md#a-separate-three-state-loop), with this one exceptional initial count. For even s every subsequent step increases height by one. Indeed applying the height-two list to X appends the singleton an even number of times, returning a numeral by pairing. The singleton itself sends numerals to numerals. Inductively each such list Y sends numerals to numerals and $Y Y$ is numerical. This holds for the singleton. For Y consisting of k copies of Z, with k even, append the k copies to a numeral in pairs using $Z Z$ and preservation by Z. Also $Y Y$ is Z followed by $2k-1$ copies of Z. The first yields $Z Z$ and the rest pair off. Thus each subsequent list has positive even length. For odd $s\ge3$ the next step from height two gives a numeral. Acting on X, the height-two list appends the singleton an odd number of times. Each pair returns to a numeral and the final one gives a list of copies of X of length at least s. Appending these copies to the reversal of the height-two list first gives a numerical power of that list. Two further copies of X lower it to height zero, since an odd number of singleton appends to X leaves a list of copies of X. Remaining X operands preserve numericality. From this point the ordinary odd orbit is $0,1,2,0,\ldots$.

Thus in the odd case a numeral would require $s^2\equiv2\bmod3$, impossible. Every list produced after the initial singleton has length at least two. This proves that $S U$ returns to data and the argument can restart from **any** numerical seed.

For the growth bound use expanded data with unary counts. Ordinary application costs at most an eventual $F_{\omega+1}$ bound by [the sorted-pair estimate](294-words.md). The formulas above use fixed recipes for F, G, $F G$, then an outer counted iteration. All repetitions work on data. The few special states need only store their numerical seed. Each additional counted loop increases a fixed upper row $F_{\omega+c}$ by at most a fixed number of successors, since its count and input can first be bounded by that row. Thus the record lies eventually below L. This argument proves termination and a bound without finding the exact set of numerical hits.

## Three ways to discard wrappers

For 9374561, 9374673 and 9374730 write $S X=X T_X$, $M=C_s$, $A=T_M$, $U=A^{[s]}$, $B=T_U$. After two steps the state is $A^{[s]}B$. Here $s\ge2$ and we need at most $s-2$ more steps.

* **9374561.** Here $T_X b c=X(b(K c))$. For arbitrary b,c one has $U b c=M^{[s]}(b(K^s c))$. Hence $U(K^j c)=K^j c$ for $j\ge2$, since M fixes constant functions. The second state on c gives $M^{[s]}(B(K^s c))=K(U(K^{s-1} c))$. At $s=2$ this is $K^2(M^{[2]}c)$, a normalizing miss, and no further steps are required. For $s\ge3$ this is $K^s c$, so the state itself is the operation $K^{[s]}$. It misses. One more update gives $K^s T_{K^{[s]}}$ and each further update discards one wrapper. At least three wrappers survive whenever the third update is reached.
* **9374673.** Here $T_X b c=c X(K b)$. Write $W_i=A^{[i]}B$. For $i\ge2$,
  $$S W_i=T_{W_i}M(K W_{i-1})=W_{i-1}(K M)=M(K W_{i-2})=K W_{i-2}.$$
  One more step removes K. Hence each two steps consume exactly two levels.
* **9374730.** Now $T_X b c=c(K b)X$. With the same notation $S W_i=T_{W_i}(K W_{i-1})M=M(K^2 W_{i-1})W_i=K W_{i-1}$ for $i\ge1$. Each two steps consume just one level.

In the last two cases a surviving positive level is an appender with two entries. Even under one unused binder it cannot be a numeral. The initial U also normalizes and misses, by expanding on a fresh variable. All payloads in these computations normalize by explicit construction.

## A stack that can only return the input

Rank 9374771 appears very similar, with $T_X b c=c(K X)b$. Put $M=C_s$ with $s\ge2$ and $S X=X T_X$. The new operand at each stage contains the entire previous answer. We can bound **all** numerical answers at once, even without deciding termination on the tail.

Take the least mutually recursive syntax

$$
\begin{aligned}
\text{value }X&::= M\mid w\mid M w,\\
\text{word }w&::=K X\mid T_X\mid T_X w .
\end{aligned}
$$

Every value normalizes. Prove this together with the facts that no value is I and that M is the only possible numeral. Indeed a constant $K X$ ignores its argument and cannot be $C_0$ since X cannot be I. A bare $T_X$ has its second argument as head with two operands. An applied $T_X w$ is the appender $\lambda z.z(K X)w$. Finally $M w$ expands to $\lambda z.w^{[s]}z$. A constant w leaves that same constant, a bare $T_X$ gives an outer abstraction over a nonempty appender, and an appender gives a single lambda with a nonempty spine. In all cases the payloads normalize by induction.

For a value X take a pending stack of words, initially just $T_X$. Open a partial head $M w$ by putting w back on the stack. The rules are finite.

* $T_X w$ on z yields $z(K X)w$. A bare $T_X$ with its first operand w gives the word $T_X w$.
* $K X$ consumes one operand and gives X.
* $M w z$ gives $w^{[s]}z$. For $w=T_Y$ this is a word, for $w=K Y$ it reduces to Y, and for $w=T_Y v$ it appends the pair $K Y,v$ exactly s times to z.

Grouping $T_X$ with its operand and opening a partial M are bookkeeping. If M has fewer than two operands, or the head has no pending operand, stop at the resulting value. Every other transition has actual head work. An infinite path therefore excludes a weak head by [the head-step argument](115-spine.md). A finite path gives another value, restoring the invariant. Later S steps all demand their argument. Thus every numerical answer equals the original M. The computation can change vastly without affecting the bound.

## Three arrangements of reversal

For ranks 9376977, 9384096 and 9387137 fix $M=C_m$, $m\ge2$ in the update, which can differ from the starting numeral $C_s$. Put $X_j=R^{[j]}M$. An ordinary block is a numeral of index at least two or a positive composition power of $X_j$ for $j>0$. Also allow separately a suspension $U_p=R^{[p]}$, $p\ge1$.

Two ordinary blocks give an ordinary block by the [block application lemma](300-clocks.md#two-reversal-updates). In short, $X_j z=z X_{j-1}$, and for a right argument of lower height the product only uses lower levels. If that argument is at the maximal positive height, its first application to the lower $X_{j-1}$ is the case just settled. Repeated actions still stay lower. A numeral simply exponentiates an index or multiplies a power count. This induction costs a fixed number of successor rows per level, hence application fits under $F_{\omega+1}$ on expanded unary data by the same budget as above.

For positive j we additionally have $X_j R=X_j$ and $X_j U_p=X_{j+p-1}$. Thus a positive ordinary block on R or a suspension gives an ordinary block, after applying the remaining copies. A numerical block on R gives a suspension. Each suspension normalizes and misses, by expanding $R^{[p]}z$ on a fresh variable. Each positive ordinary block normalizes to a nonempty appender.

* **9376977**, $S a=a(a M R)$. From a numeral $C_t$ we get $U_{t m^t}$. A suspension $U_p$ gives $U_p(X_p R)=X_{2p}$. For a positive ordinary a, the inner $a M R$ is ordinary or suspended, and the outer a handles either.
* **9387137**, $S a=a M a R$. From $C_t$ we get $U_{t^{m^t}}$. A suspension $U_p$ gives $X_p U_p R=X_{2p-1}$. All ordinary a give ordinary or suspended answers by the preceding rules.
* **9384096**, $S a=a M(a R)$. The first step also gives $U_{s m^s}$. This time **every** $U_p$ goes to $U_m$. Indeed $X_p(R^{[p]}R)=M R$ by p cancellations of $(R u)(R v)=u v$. The second step has forgotten the original exponent entirely.

Ordinary applications, finite case splits and the counted iteration therefore fit under a fixed $F_{\omega+c}$, as desired.

## Generality and replay

[The recognizer](../applications601.py) checks whole expressions with body $Q_1(Q_2(\cdots(Q_d S)\cdots))V$, for $d\ge1$. Each Q and the seed V is an arbitrary nonempty application tree of the input. In the three reversal updates M can independently be such a tree. For $n\ge3$ each tree is a numeral of index at least n by $C_a C_b=C_{b^a}$. The clocks multiply to a repetition count h. All initial parameters have elementary bounds as functions of n for a fixed source. The calculations apply unchanged starting with the index s of V, replacing the outer number of steps by h.

For the three wrapper proofs the recognizer requires one clock and requires the seed to contain that clock tree. This ensures $h\le s$. For 9375368 the changing even seed stays even. The hit bound there for arbitrary clocks follows by counted iteration of the primitive recursive b. Only the displayed 36-bit source has been given the sharper comparison with $F_4$. The common conclusion of every match is a conditional eventual ceiling below L. The score on a finite prefix is absorbed by a constant.

Run **python3 -B applications601.py** at the repository root. The replay reconstructs all twelve sources, compares them with the archive and enumeration, checks zero and one and some additional small normal forms, tests positive and negative variants of the grammar, verifies open β identities, and rebuilds the height table for 9383518 through level 80. A separate graph reducer expands just the defining rules of the two periodic updates. It checks every predicted visit to the seed in their first 32 steps for each seed from 2 through 12. The tests cover finite instances. The all-input proofs are mathematical arguments, without Lean verification. In particular we leave open the precise termination domain of 9374771 and the exact numerical laws of the three programs given only a bound below L.
