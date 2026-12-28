# 399. Nineteen failures and one numeral under a binder

**Handwritten result.** The twenty open representatives in rows 25 through 45 of the [49-bit ledger](../results/residual49.tsv) have a common shape $\lambda a.\Delta F$, with $a$ unused and $\Delta=\lambda x.x x$. Number the data rows from one, omitting the header. Row 33 was settled in [396](396-residual.md). Of the twenty, **only row 44 normalizes**. Its answer has exactly $5\cdot2^{2048}+8$ bits. This is smaller than the size delivered by [Melo](385-melo.md). None of these twenty can improve that lower bound.

Use full β-normalization without η and count unshared BLC syntax trees. All twenty terms reach weak head immediately because of the outer binder. When discussing divergence of a body we work **inside** that binder.

## The reduced problem

Put $C_n=\lambda f x.f^{[n]}x$, $M=C_2$, $K u=\lambda z.u$ with z fresh. Application associates left. The following table specifies F separately in each row. Throughout, $R_x$ abbreviates the literal abstraction $\lambda y.$ followed by the entry in the right column, with x replaced by the indicated term. In particular $R_x$ introduces no new β-step around x.

| Row | $F x$ | $R_x y$ |
|---:|:---|:---|
| 25 | $x M R_x x$ | $y x$ |
| 26 | $x M x R_x$ | $x y$ |
| 27 | $x R_x M (x x)$ | $x$ |
| 28 | $x M R_x$ | $y x y$ |
| 29 | $x M R_x$ | $x y y$ |
| 30 | $x M R_x$ | $y(x y)$ |
| 31 | $x R_x x$ | $y M x$ |
| 32 | $x(x R_x x)M$ | $x$ |
| 34 | $x R_x$ | $y M x y$ |
| 35 | $x R_x$ | $x M y y$ |
| 36 | $x R_x$ | $y M(x y)$ |
| 37 | $x R_x$ | $y(y M)x$ |
| 38 | $x R_x$ | $x M(y y)$ |
| 39 | $x R_x$ | $y(y M x)$ |
| 40 | $x R_x$ | $y(x M y)$ |
| 41 | $x R_x$ | $x(y M y)$ |
| 42 | $x(x M R_x)$ | $x y$ |
| 43 | $x(x R_x x)$ | $x M$ |
| 44 | $x(x R_x(x M))$ | $x$ |
| 45 | $x(x R_x)$ | $y M x$ |

### Reading the arguments

All arrows below allow several **directed** β-contractions. A number means an even Church numeral of index at least two unless specified otherwise. Use $C_a C_b\to^* C_{b^a}$ for positive indices. A positive power $P^k$ denotes the unary operation $\lambda z.P^{[k]}z$, where brackets in $P^{[k]}z$ mean k nested applications. We use $P^1=P$ for a lambda. Powers compose by multiplying counts, by β-reduction under the binder. Thus $C_j P$ gives $P^j$ and $P^j z$ gives $P^{[j]}z$. These uses of powers do not require η-reduction.

The common proof principle is to assume a finite weak-head length for a demanded term. A forced head contraction strictly decreases that length. Other β-contractions can only decrease it weakly, by [the head-length lemma](115-spine.md). If a term appears at the head with extra operands, it must itself reach weak head within that length. The same holds for the input of a **strict** operation, one that exposes the input at the head, possibly with operands, after a fixed prefix. Every F in the table is strict. Hence so are its positive powers. Reaching a further demand of the same family after at least one forced step gives an impossible infinite descent. This also covers a demand under pending operands that change at every return.

## Initial calculations

**25.** $F M\to M M R_M M$ is four iterations of appending M starting from M, hence a positive numeral $C_b$. Thus $F F\to F M R_F F\to C_b R_F F$. Each iteration of $R_F$ appends F. The left spine begins with $F F$ again.

**26 and 42.** Contracting the single $\lambda y.x y$ in the definition of F gives respectively $x M x x$ and $x(x M x)$ as bodies. Both self-applications fail at weak head by [393](393-literal.md). The implication from β-normalizability to β-normalizability after η-contraction is proved in [396](396-residual.md). We use it only to reject these two cases.

**27.** Here $F(K F)\to F M F$ and $F M\to C_{16}$. On numerals $F C_n\to C_{n^{n^2}}$, since $C_n(K C_n) M$ gives $C_n$. Thus

$$
 F F\to F M F M(F F)\to C_b(F F)
$$

for some positive b, the result of sixteen applications of F to M. For every z, $(F F)z$ therefore demands $(F F)z'$ at strictly lower head cost. The body $F F$ itself reduces to $\lambda z.(F F)^{[b]}z$, precluding a full normal form.

**44.** This time $F(K F)\to F$ and $F C_n\to C_{n^n}$. Thus $F F\to F(F(F M))$. The successive indices are $4,256,256^{256}=2^{2048}$. The unused binder adds two bits to the numeral length $5n+6$. The index falls below even the tower of six twos used as a clock in 385.

## Four ways to force a recursive demand

For 28–30 let $H=R_M$, $Z=R_F$. Then $F M\to H^4$ and $F F\to H^{[4]}Z$.

**28.** H and Z are strict. For $P=H^4$ we have

$$
 H Z\to M F M Z\to F P Z\to (P M) R_P Z.
$$

Here $P M$ is a number since H preserves numbers. The positive iteration of $R_P$ demands $R_P Z\to P F P Z$. This demands $H F\to F M F\to H^{[4]}F$, a return to $H F$.

**29.** H acts by $y\mapsto y(y y)$ and Z by $y\mapsto F y y$. Both are strict. Thus $H Z\to Z(Z Z)$ demands $Z Z$. But

$$
 Z Z\to F Z Z\to Z M R_Z Z,\qquad Z M\to F M M\to H^{[4]}M .
$$

Again the latter is numeric. The strict iteration of $R_Z$ demands $R_Z Z\to Z Z Z$.

**30.** H and Z are strict. Consider the class generated by H, $R_p$ for p in the class, and positive composition powers. Every member is strict. Every pair $p q$ of members diverges at weak head. Indeed at a generator the body gives $q(M q)$ or $q(p' q)$ respectively, where $M q$ is a power and the second expression demands $p' q$ by strictness. A power as operator demands its first component application to q. Thus each case gives another pair at lower head cost (expand a genuine power with its abstraction).

Now $H Z\to Z^{[2]}(F(M Z))$. The latter input demands $(M Z) M\to Z(Z M)$, and $Z M\to M(F M)\to H^8=P$. Since H preserves numbers, $F P\to (P M)R_P$ is a positive power of $R_P$. Thus $Z P\to P(F P)$ demands a pair in the class.

**31.** Put $Z=R_F$. Direct expansion gives $F F\to F Z F$ and $F Z\to Z^{[4]} F Z$. Here $F M\to R_M^{[2]}M$ is numeric, and F takes numbers to numbers because $F C_n\to R_{C_n}^{[n]}C_n$ and $R_{C_n}$ preserves numbers. Thus $Z F\to F M F$ gives a positive power of F. So does $Z(F^k)\to (F^k M)F$. Consequently $F Z$ reduces to a positive iterate of F on Z and demands $F Z$ again.

## A power whose exponent need never be calculated

**32 and 43.** Put $P_k=F^k$. For row 32, $F(K z)\to z M$ and $F C_n\to C_{2^{n^n}}$. For 43, $F(K z)\to z$ and $F C_n\to C_{2^{n^2}}$. In both cases $F M\to C_{16}$ and $F F$ demands $F P_{16}$ after reducing the argument $F R_F F\to F M F$.

For every $k\ge1$, the expression $P_k R_{P_k}$ gives a number $C_b$. Its first inner F gives $P_k M$ in either case. The remaining $k-1$ iterations preserve numbers. Hence $F P_k$ reduces to

$$
 P_k(C_b P_k)\to F^{[k]}P_{kb},
$$

with an extra trailing M in 32. The new demand is $F P_{kb}$ at strictly lower cost. The exponent can grow arbitrarily quickly without affecting the proof.

**45.** A parity check recovers the same argument. Write $T_x=R_x$ in this row. F takes $C_n$ to $(T_{C_n})^{n^2}$. These powers preserve numbers. Conversely for $P=(T_{C_n})^j$ with $j\ge1$, $F P\to P(P T_P)$ is numeric since $T_{C_n} T_P\to T_P M C_n\to P^{[4]}C_n$. Hence every **even** positive power of F preserves numbers.

For any x we have $F T_x\to T_x^{[5]}x$ by expanding $T_{T_x} M x\to T_x^{[4]}x$. First use $x=F$. The expression $T_F F\to F M F$ is numeric since $F M\to(T_M)^4$ and $T_M F\to F M M$ is numeric. The next $T_F$ on $C_b$ yields $F^{2^b}$, and $T_F(F^k)\to(F^k M)F$ again gives an even power for even k. Thus $F F\to F(F T_F)$ demands $F P_k$ for some even $k\ge2$.

Now $F P_k\to F^{[2k]} T_{P_k}$. The first F on this argument gives $T_{P_k}^{[5]}P_k$. Each application takes an even power $P_j$ to $(P_j M) P_k$, another even power. This leaves $2k-1>0$ applications of F on a new even power.

## The eight rows with body $x R_x$

For 34–41 set $S_0=F$, $S_{i+1}=R_{S_i}$, $U=S_1$, $V=S_2$ and $H=R_M$. The common start is $F F\to F U\to U V$, with $F M\to H^2$.

**34.** Here $R_p y=y M p y$. Let $\mathcal C$ be generated by M, $R_p$ for $p\in\mathcal C$, and positive powers. Every member takes numbers to numbers, since $R_p C_n\to p^{[2^n]} C_n$. Every member p takes every $q\in\mathcal C$ to a positive power of q. Induct on p. For M use squaring of composition. For $R_b$ use $R_b q\to(q M)b q$, which iterates b on q. The induction hypothesis covers powers of q as well. Composition preserves the claim.

Every $S_j$ maps $\mathcal C$ into itself. For F use $F q\to q R_q$. For the successor, $(q M)S_j q$ iterates $S_j$ on q. Now for any positive power W of $S_j$, even the first power, every $p\in\mathcal C$ takes W to a positive power of W. Induct on p again. In the $R_b$ case,

$$
 R_b W\to(W M)b W.
$$

Here $W M\in\mathcal C$, so $(W M)b$ gives a positive power of b. Apply the induction hypothesis for b repeatedly to W. This proves the assertion, including its closure under composition.

Finally all $S_i$ are strict. Every $S_0 S_j$ gives $S_j S_{j+1}$, and every $S_{i+1} S_j$ gives $(S_j M)S_i S_j$, hence a positive iterate of $S_i$ on $S_j$. Each case demands a fresh pair. This proves failure for the entire two-index family.

**35.** $U V\to F M V V\to H^{[2]}V V$. Here $H y\to y^{[4]}y$ and $V y\to (U M)y y$, with $U M\to F M M M$ numeric since H takes numbers to numbers. Thus both H and V act as $y\mapsto y^{[k]}y$ for a fixed positive k each. Any application tree of at least two such operators has a further head contraction leaving at least two operators in the head tree.

**36.** $S_{i+1} M\to (S_i M)^4$, so every $S_i M$ gives a positive power of the strict $H y=y M(M y)$. For every i,j, $S_{i+1} S_j\to (S_j M)(S_i S_j)$ demands $S_i S_j$. And $F S_j$ gives $S_j S_{j+1}$. This closes the whole family.

**37.** Put $B_n=R_{C_n}$. Each $B_n$ preserves numbers. F takes a number $C_n$ to $P=B_n^n$, and takes that P back to a number. Indeed for $W=R_P$ we have $W M\to P^{16}$ and $B_n W\to W(W M) C_n$. With $L=P^{16}$, $W L\to L(L M)P$ is a power of P, so the final $C_n$ gives a number. The remaining $B_n$ applications preserve this. Thus even powers of F preserve numbers.

Whenever L preserves numbers, $U L\to L(L M)F$ yields an even power of F. This applies to M and to every even power just produced. Since $V M\to U^{16}$,

$$
 U V\to V(V M)F\to (U^{16})(U^{16} M) U F .
$$

The leading two factors give an even power of F. Its application to U demands $F U$ again.

**38.** $U V\to H^{[2]}(V V)$, where $H y\to C_4(y y)$. This H takes numbers to numbers, so $U M\to F M(M M)$ gives a number $C_b$. Hence $V V\to C_b(V V)$. For every z, $(V V)z$ demands another application of $V V$ to an argument, at lower head cost. If t fails on every supplied argument then so does $H t$, since $(H t)z\to(t t)^{[4]}z$. Moreover $H t$ has no full normal form because it exposes that expression under a fresh binder. Apply twice.

**39.** Again put $B_n=R_{C_n}$. It preserves numbers and F takes $C_n$ to $P=B_n^n$. With $W=R_P$, $W M\to P^8$ and $B_n W\to W(W M C_n)$. Here $W M C_n$ is numeric and $W C_b\to P^{b2^b}$. Thus the first $B_n$ in $F P\to P W$ produces a power L of P. The second gives a number since $B_n L\to L(L M C_n)$. There are at least two applications. Even powers of F therefore preserve numbers.

Now $H F\to F(F M M)$ has the form P, so $F M F\to H^{[2]}F$ is numeric. Consequently $U F\to F(F M F)$ has the form P. Next $U P\to P(P M F)$ gives a number because $P M F$ is an even power of F, and $B_n$ takes any number-preserving operation to a number. Then $U C_b\to F^{b2^b}$. So $U^{[3]} F$ gives an even power of F.

For any such power $L=F^k$, a demand on $F L$ never finishes. Set $T=R_L$. We have

$$
 F L\to F^{[k]}T,\qquad
 F T\to T R_T\to R_T(R_T M L)\to R_T(T^{[8]}L).
$$

Both $R_T$ and T are strict, so this demands $T L\to L(L M L)$. Since $L M$ is numeric, $L M L$ gives another even power of F. This gives a fresh demand on F applied to an even power.

Finally $U L\to L(L M F)$ also demands F applied to an even power. As $V M\to U^8$, the original $U V\to V(V M F)$ demands $U^{[8]}F$. Its fourth iteration already fails by the preceding calculation.

**40.** $H y=y(C_4 y)$ preserves numbers. Thus $U M\to M(F M M)$ gives a number $C_b$, and V acts as $V y\to y(C_b y)$. Therefore $U V\to V(H^{[2]}V)$ demands $H V$. For $J_m x=x(C_m x)$, take positive m,n and write $P_i=J_n^i$. We have $J_m J_n\to J_n P_m$ and $J_n P_i\to P_i P_{in}$, which demands $J_n P_{in}$. Strictness gives an infinite descent.

**41.** Define $B y=y M y$. Now $U y=F(B y)$ and $V y=F(B(B y))$. Thus $V M\to F C_k\to C_k R_{C_k}$ for some number $C_k=B(B M)$ up to β. Put $L=R_{C_k}$ so $L y\to C_k(B y)$. We obtain

$$
 B V\to V M V\to L^{[k]}V.
$$

For every z, $L y z\to(B y)^{[k]}z$ demands y applied to arguments starting with M and y. Hence $(B V)z$ strips successive L operations until $L V z'\to(B V)^{[k]}z'$ demands a new application of $B V$. The initial $U V\to F(B V)$ supplies such an argument.

## Replay and scope

Run `python3 -BO middle49.py` from the repository root. The [checker](../middle49.py) matches the twenty exact sources against the table and tests the finite β-reductions used in the arguments. The mathematical inductions and head-length comparisons are handwritten. These results concern the displayed representatives and transfer to their grouped copies by the reductions in 396.
