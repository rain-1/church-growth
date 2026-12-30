# 607. A numerical answer every sixth input after two consecutive failures

One 37-bit program returns one at one, diverges before weak head at two and three, then returns four at four. From input two onward it returns the input on exactly one residue class modulo six and diverges before weak head everywhere else. To see why, track three possible orbits of operators. At one stage the orbit has to visit the very term it is trying to compute.

This note places eleven [37-bit candidates](../results/round606/open37.csv) below $L=F_{\omega\cdot2}$ in [our hierarchy](167-landmarks.md). Give the source $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under lambdas, without η. Only a literal $C_j$ earns j. We take the running maximum through cutoff N, initially $-1$. A miss excludes a numeral. It need not settle normalization.

Write $D x=x x$, $I x=x$, $K x y=x$, $J x y=y$, $R x y=y x$. Use $K^d z$ for d nested constant wrappers. In the first six rows the source is $D H$, with $H a b$ given in the table. The next three use $D H$ with only one argument in H. The last two give the entire source. For the statements in the table the common cutoff $n\ge8$ suffices.

| Rank | Definition | Tail result |
|---:|---|---|
| 18671657 | $H a b=a(K b)(b b a)$ | Miss |
| 18672166 | $H a b=b a b(a(K b))$ | Weak-head divergence |
| 18675871 | $H a b=a(b(R b))a$ | Weak-head divergence |
| 18676042 | $H a b=b a(b(K b))a$ | Weak-head divergence |
| 18676409 | $H a b=b a(K b)b a$ | $M$ for $n\equiv4\bmod6$, weak-head divergence otherwise |
| 18678217 | $H a b=a(b a)(K b)b$ | Weak-head divergence |
| 18679944 | $H x=x(\lambda y.x(y J y))$ | Weak-head divergence |
| 18679946 | $H x=x(\lambda y.x(x(K y)y))$ | Weak-head divergence |
| 18680322 | $H x=x(\lambda y.x(K y)(x y))$ | Weak-head divergence |
| 18903553 | $(\lambda x.x x x)(\lambda a b.b(a a(K b)))$ | $M M=C_{n^n}$ |
| 19600264 | $(\lambda x.x(\lambda a b.b a b x))D$ | Weak-head divergence |

The BLC strings are in the [queue](../results/round606/open37.csv). [The checker](../fixed607.py) reconstructs each named term without reading it from the queue. A forward reduction to another term whose weak head requires a particular call is called a **demand** for that call. Whenever we derive divergence from a return, the first step is a head contraction. Subsequent forward reductions cannot increase a putative finite weak-head cost by the [spine lemma](115-spine.md). A demanded call therefore has strictly smaller cost, irrespective of extra operands. Infinite descent is impossible. A function is strict here when it demands its argument before returning a weak head.

## The residue four program

For **18676409** let $Z=K M$, $X_0=Z$, $X_i=H X_{i-1}$, $i>0$. The source on M gives $M H Z M H=X_n M H$. The rule is

$$X_i z=z X_{i-1}(K z)z X_{i-1}.$$

Every positive level is strict. It satisfies

$$X_i Z=M,\qquad X_i X_j=M\quad(i,j>0).$$

Indeed $X_i Z=M(K^2 M)Z X_{i-1}=M$. For the second calculation first handle $i=1$ using $X_j Z$. Otherwise induct on $i+j$ using $X_j X_{i-1}=M$. The remaining expression is $M(K X_j)X_j X_{i-1}=X_j X_{i-1}=M$.

Every $X_i H$ with $i>0$ diverges. Its expansion demands $H(K^2 H)(K H)$ which reproduces itself with one extra operand $K^2 H$. Thus it is enough to know when $X_n M$ is a power of a positive level.

### Three orbits from Z

Let $q=n^n$. The relevant orbit types are

| Type of $X_i$ | Orbit from Z | Meaning of P |
|---|---|---|
| A | $Z,M,Z,\ldots$ | None |
| B | $Z,M,P,M,P,\ldots$ | $P=X_{i-1}^{[p]}$ |
| C | $Z,M,P,Z,M,\ldots$ | $P=X_{i-1}^{[p]}$ |

A power here is the function waiting for an operand. The first level has type A by $X_1 M=M Z Z M Z=Z$. For $i\ge2$,

$$X_i M=(X_{i-1}^{[n]}Z) M X_{i-1}.$$

If the parenthesized result is Z or M, we therefore obtain P with exponent n or q respectively. To get the next step from P, put $Q=P X_{i-1}=X_{i-1}^{[p-1]} M=X_{i-1}^{[p]} Z$. Then

$$X_i P=Q(K P)P X_{i-1}.$$

If $Q=M$, this gives $P X_{i-1}=M$. If $Q=Z$, it gives $M P X_{i-1}=X_{i-1}^{[np]} Z$.

* On odd n, level two has type B with $p=q$. Every B level gives the same B type since q is odd and $X_{i-1}^{[q]}Z=M$.
* For $6\mid n$, level two has type C with $p=n$, using A and the evenness of n. Every C level gives the same C type since both n and $n^2$ are multiples of three.
* For $n\equiv4\bmod6$, level two again has type C with $p=n$. From C we obtain B with $p=q$ since $n,q\equiv1\bmod3$. From B we obtain A. Indeed if $X_j$ has type B with preceding C, then
  $$X_{j+1} M=X_{j-1}^{[q]} M X_j=X_{j-2}^{[n]} X_j=X_{j-2}^{[n]} Z=Z.$$
  The second equality uses the C orbit, the third uses the product of two positive levels, and the last uses the preceding A. This proves the cycle A, C, B by induction. At height n the result is A and $Z H=M$.

### The failed orbit

For $n\equiv2\bmod6$, level two still has type C, $P_1=X_1^{[n]}$. At level three we get $X_3 M=P_1 M X_2=M X_2=P_2$ with $P_2=X_2^{[n]}$. Now $P_2 X_2=P_1$ and hence

$$X_3 P_2=P_1(K P_2) P_2 X_2.$$

The first $X_1(K P_2)$ demands $P_2(K^2 P_2)$. This requires $X_2(K^2 P_2)=P_2(K^2 P_2)X_1$ again. Consequently $X_3^{[n]}Z$ diverges already at its third call. This gives divergence of $X_4 M$ and of all later $X_i M$ since their parenthesized expressions require at least two iterations. These four cases prove the table. In particular **weak-head divergence at two does not preclude recovery**. At two, $X_2 M H$ already demands $X_1 H$.

## Two older levels behind each demand

For **18676042** put $F=H H$, $Z=K M$, $X_i=H^{[i]} Z$, $Y_i=H^{[i]} M$, $U=H(K H)$. We need $F M=X_n H$. The four elementary identities are

$$
 H a z=z a(z(K z))a,\quad
 H a(K z)=z z a,\quad
 H a H=U a(U(K U))a a,\quad
 U(H b)=F b((H b)(K(H b)))(K H).
$$

Thus for either sequence, a call at height $i\ge2$ on H demands the call at height $i-2$ on H. We still need to handle the two exceptional bases in the X sequence.

First $U U$ diverges. It demands $U(K H)=F H$. But $F H=F U H$ and $F U$ demands $U H=U U(K H)$. Hence $U(K U)=U U(K H)$ diverges. Since $U M=U$ we get divergence of $Y_1 H$, hence of all odd Y levels on H.

Write $q=n^n$. From $U Z=K H$ one gets $X_1 H=Z$. Also $X_1 Z=Z$, $X_1 X_1=Z$ and $X_1(K X_1)=M$. In the middle identity the first Z discards the recursive operand, leaving $M Z$. Thus $U X_1=F Z M(K H)=Y_q(K H)=F Y_{q-1}$. On even inputs this demands an odd Y level on H. It proves divergence of $X_2 H$ as needed for even heights.

Finally $U X_2$ demands $F X_1(X_2(K X_2))$. Here $F X_1=M H$, so this demands $X_2(K X_2)=X_2 X_2 X_1$. Since $X_2 X_1=M X_1$,

$$X_2 X_2=(M X_1)(X_2 X_2 X_1)X_1.$$

This returns to the diagonal because $X_1$ is strict. This proves divergence of $X_3 H$ and all higher odd heights.

## A decreasing wrapper budget

For the three unary sources take $H x=x(T x)$ and $V_i=T^{[i]}H$. Every product of two $V_i$ diverges before weak head. In particular already $H H$ diverges, before seeing the input.

**18679944.** Here $T x y=x(y J y)$. Since $J J J=J$ and $H J=I$, every $V_i J=I$. Thus $V_i V_j$ for $i>0$ reduces to $V_{i-1} V_j$ and $H V_j$ gives $V_j V_{j+1}$. These steps repeat forever.

**18680322.** Here $T x y=x(K y)(x y)$. The identity $H(K y)=y$ gives $V_1 y=y(H y)$. Inductively $V_i y=y^{[i]}(H y)$ since $V_i(K y)=y$. All these operators are strict, starting with H. Hence $H V_j$ gives $V_j V_{j+1}$, which demands $H V_{j+1}$.

**18679946.** Here $T x y=x(x(K y)y)$. The earlier identity $H(K y)=y$ still holds, but the new rule for $V_i(K y)$ looks much more complicated. It suffices to control the number of constant wrappers it might produce.

Use the applicative syntax on atoms $V_i$ and unary constructors K. Assign an upper bound d for the number of unused arguments at the front by

$$d(V_i)=0,\qquad d(K z)=1+d(z),\qquad d(u v)=\max(0,d(u)-1,d(v)-1).$$

Each head transition preserves or decreases this bound. Indeed $(K z)y$ gives z, $H z$ gives $z V_1$, and

$$V_{i+1} z=V_i\big(V_i(K z)z\big).$$

The inner $V_i(K z)$ costs at most $d(z)$, so after supplying z the cost drops to at most $\max(0,d(z)-1)$. The bound is monotone in subterms. All $V_i$ are strict by induction.

Suppose $u v$ reaches weak head with $d(u)=d(v)=0$. Choose a witness of least head cost. Exposing u must give a $V_i$, since a constant wrapper would cost at least one. If it is H the next call is $v V_1$ with both bounds zero again. Otherwise the transition above forces the inner product $(V_{i-1}(K v)) v$ with both bounds zero again. Either way we contradict minimal cost. This proves divergence without predicting which wrappers are actually erased.

## Three short returns

**18672166.** Put $X_i=H^{[i]}M$ and $Y=H(K M)$. We need $X_n Y$. Every positive level is strict by

$$X_{i+1}z=z X_i z(X_i(K z)),\qquad Y z=z(K M)z M.$$

For any positive numeral N we have $X_i(K N)=N$ for $i>0$, since $N(K N)=K N$. Also $X_1 N=K N$ by arithmetic. Thus $X_2 N$ is numerical, since $X_1$ alternates N and $K N$ before the final operand N. Every higher level preserves numerals by induction. Now $Y X_{n-1}=M X_{n-1} M$ is numerical for $n\ge3$. Consequently $X_n Y$ demands $X_{n-1}(K Y)$ by a positive iteration of Y. This requires $Y(K Y)=Y(K Y)M$, an infinite demand.

**18675871.** Put $B=M(R M)$. Then $H H M=H B H=B(H(R H))B$. Since B appends n copies of M to its operand, this demands $H(R H)=(R H)(R^2 H)(R H)=H(R H)(R H)$, an infinite return. Here $R^2 H=R(R H)$.

**18678217.** Put $X_i=H^{[i]} M$. The answer is $X_n(K^2 M)(K M)M$, by expanding $H H M=H(M H)(K M)M$. For every $i\ge0$,

$$X_{i+1}z=X_i(z X_i)(K z)z.$$

All positive levels are strict since M with two operands demands the first. Furthermore $X_1 M=M$, $X_1 X_1=X_1$ and

$$X_1(K^2 X_1)=M(K X_1)(K^3 X_1)(K^2 X_1)=X_1(K^2 X_1).$$

Now $X_2 X_1=X_1(K X_1)X_1$ demands the loop by expanding $X_1(K X_1)=M X_1(K^2 X_1)(K X_1)$. Every diagonal $X_i X_i$ from level two demands $X_i X_{i-1}$, which at levels above two demands the preceding diagonal. Thus $X_i M$ diverges for $i\ge3$ since $X_{i-1}(M X_{i-1})$ demands $X_{i-1}^{[n]}X_{i-2}$. Two successive constant wrappers then postpone the divergence by two levels.

## What survives after erasure?

**18671657.** Let $q=n^n$, $X_0=M M H=H^{[q]}$ and $X_i=H^{[i]} X_0$. Then

$$H H M=H(K M)(M M H)=M(X_q(K M)),\qquad X_{i+1}z=X_i(K z)(z z X_i).$$

Expand all q levels of $X_q(K M)$. At the front we get $H^{[q]}(K^{q+1} M)=K M$ because $H(K^d z)=K^{d-1}z$ for $d\ge2$. The following operands are $K^{q-2}M,K^{q-3}M,\ldots,M$, then $M X_{q-1}$. The first removes the wrapper. The next produces $K^{q-3}M$ and the remaining $q-3$ constant or numerical operands expose M again. Thus our whole answer is $M(M(M X_{q-1}))$, a positive power of $X_{q-1}$.

On a fresh z, expanding $X_{q-1} z$ instead leaves $H^{[q]}(K^{q-1} z)=H^{[2]}(K z)$ at the front, with at least one operand b. This head gives

$$H^{[2]}(K z)b=z(b(K z))(b b (H(K z))).$$

These same contractions work for any z. Thus the power on a fresh variable has that variable as head with at least two operands. It cannot be the action of a Church numeral.

**18903553.** For $H a b=b(a a(K b))$, the identity $H H(K z)=z$ gives $H H H z=H H z=z z$ for every z. This explains the entire growth law.

**19600264.** With $W a b=b a b D$ we have $D W D=W W D=D W D D$. This is an infinite head return even without an input.

## Scope and replay

Run **python3 -B fixed607.py** at the repository root. The code checks the ranks, BLC sources, controls for the syntax tests, and finite β identities for the wrapper cancellation, composition iteration and numerical law. It also checks the first four positive inputs of 18676409 and the first five of 18678217 with an independent [graph reducer](../negative42.py). The parity inductions and head arguments are handwritten. No time limit or observed growth is used to classify a source.

The recognizer allows any nontrivial application tree of a single one of the three unary operators. Each H is strict, so a divergent subtree already suffices. For the six binary updates and the triple application it allows a separate input tree made from copies of M by application. On inputs from two these give positive numeral indices at least n with primitive recursive bounds, by $C_s C_t=C_{t^s}$. A hit scoring the argument, or its self-power, still has a primitive recursive bound. The four binary cases with weak-head divergence on the entire tail also admit arbitrary trailing operands. In particular 18676409 cannot use that extension because it returns a numeral on one residue. A finite initial segment contributes at most a constant to the record, so every accepted program eventually loses even to $F_\omega$. The proof does not decide the small exceptional inputs in general.
