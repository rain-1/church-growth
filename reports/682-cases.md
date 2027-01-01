# 682. What a single extra argument can do

[Sources and forward reducts](../results/size678/pending.csv) · [Conclusions](../results/size678/comparison.csv) · [Automatic pass](../results/size678/automatic.csv)

Here are the hand arguments for [the 33-bit search](678-census.md) apart from [H₁](681-ladder.md). Numbers are one-based positions among the 367 pending sources. Use the **whole** normal-order β-normal form on $M=C_n=\lambda fz.f^{[n]}z$, no η, measured in unshared BLC bits. Take $n\ge6$ unless otherwise specified. All identifiers here are local. Brackets in superscripts count iteration. Write $a[b]_j$ for j successive right operands b. Use
$$
 I x=x,\quad K x y=x,\quad D x=x x,\quad R x y=y x,\quad Z=C_0.
$$
Write $K^j v$ for j unused binders and $R^j v$ for j nested reversals. In an iteration X is the old state and $Y=X'$ the next one. An unseeded power is opened on a fresh q, restoring the binder after readout. A rigid is a variable-headed term with normalized operands. Applying a divergent term to a fresh variable can witness failure under a binder. Arbitrary additional closed arguments would not justify that conclusion.

Except where a higher bound or exclusion is specified, the conclusions are **primitive recursive size bounds with normalization**. The elementary constructions below use substitution into rigid spines, copying, constant binders and arithmetic in loops of primitive recursive length. Size estimates count every copy. At the end allow a quadratic factor for de Bruijn indices. In the few proofs composing previous actions on variable-sized arguments, a bound $L(1+s)^d$ on nodes for input size s has primitive recursively computable new coefficients under multiplication, composition and counted repetition. For example composing with $B(1+s)^e$ gives coefficient $L(1+B)^d$ and degree de. Thus updating such coefficients by induction also stays primitive recursive.

## How a divergent square survives a constant

Rows 49–70 in this section start at a rigid q. Work inside the output binder. Put $p=X(K X)$ and $U=X X$ as needed. In a divergence argument a rigid head with even one nonnormalizable operand prevents full normalization. Once such a head is exposed, further operands cannot repair it.

* **49.** $Y b=b\,b\,(b p)$. Then $Y(K Y)=Y Y$ and $Y Y=Y Y(Y p)$. The repeated head call diverges. The next level exposes the failed probe under a variable head.
* **57.** $Y b=b(K b)(b U)$. Thus $Y(K Y)=Y Y$ and $Y Y=Y Y(Y U)$, with the same consequence. **60** has $Y b=b U(b(K b))$. Again $Y(K Y)=Y Y$. Now $Y Y=Y U(Y Y)$. At the first step $U=q q$ is rigid, so $Y U$ has rigid head. The recursive argument precludes a finite normal form.
* **59, 62.** Respectively $Y b=p(b b b)$ and $Y b=b p(b b)$. The new p is respectively $p(Y(K Y))$ and $Y Y=Y p(Y Y)$. At the first step p and $Y p$ have rigid heads. A failed p with such a head persists by these same equalities and is visible in the next body.
* **66, 69, 70, 76, 95.** The bodies are $b(b p)b$, $b(p b)b$, or $b p b b$. In all three $Y(K Y)$ repeats itself at head, in the last with an extra operand. Rows 76 and 95 simply run the same update $n^2$ or $n^n$ times.
* **54–56.** Write $Y b=U E(b)$ where $E(b)$ is $b(R b)$, $b(\lambda c.b c)$ or $b(K b)b$. For 54 the new square contains $Y(R Y)$ under U and $Y(R Y)=U(Y(R Y))$, since $(R Y)(R(R Y))=Y(R Y)$. For 55 use $\lambda c.Y c=_\beta Y$ since Y is a lambda, giving $Y Y=U(Y Y)$. For 56 the square contains $Y(K Y)$ in operator position and $Y(K Y)=U(Y(K Y))$. Initially U is rigid. Subsequently the failed square remains under that rigid head, so the next body always fails.
* **63–64.** $Y b=p(b b)$ with $p=X(R X)$ or $X(\lambda c.X c)$. The first new probe reduces to $p(Y Y)$ and $Y Y=p(Y Y)$. The second new probe is β-equal to $Y Y$. Again the initial p is rigid and the failure persists.

In each recursive rigid equation the right side is a proper nesting. If a normal form existed its size would strictly exceed itself. These are full-normalization exclusions, even though several of the outputs begin with lambdas.

**6.** The first square of $K L$ is $L=\lambda c d.c c$. Its square W reduces to $K W$ and $W W$ reduces back to W. No later square has a finite normal form.

## The productive probes

* **51, 53, 75.** Store $p=X A$ for $A=M,D,I$ respectively. Let H consist of rigid terms and positive composition powers of rigids, retaining the composition binder. Every H sends normal operands to rigids. Maintain p in H and X sending H to rigids. In 51 the body is $b b(M p)$ and the new probe is $M M(M p)$. In 53 it is $b M p$ and the new probe is $D M p=M M p$. In 75 it is $b M p$ and the new probe is $M p$. The invariant follows since positive numerals repeat compositions. Row 75 takes $n^2$ updates.
* **52, 61.** The bodies are $b X(X(R b))$ and $X(R b)(b X)$. Every state takes $R^j v$ to a rigid for v rigid and $j\ge0$. At zero use q. At the next level $b X$ is either rigid directly or $X(R^{j-1}v)$, and $X(R b)$ uses $j+1$. The argument index changes by one while the state index always falls. Reading at a fresh variable needs only a binary tree of bounded depth per state, including the stored normal forms of X.
* **72.** Put $p=X(K K)$. Then $Y b=b[p]_n$ and $Y(K K)=p[p]_{n-3}$, rigid starting from q.
* **46, 47.** In 46, $Y b=K(b U)$ and $Y Y=K^2(U U)$, starting with rigid U. Squaring a positive stack of constants just peels one layer. In 47 the state ignores its argument. Its first payload is the n-fold composition of $c\mapsto q(c(K c))$, read on a variable by rigid applications. After that each step wraps the payload once, by $M(K v)=K v$.
* **29, 30, 45.** In 29 and 30 unroll the pair of parameters from fresh b,c, replacing them by $(c X,K c)$ or $(c I,K c)$. The second parameter just accumulates binders. Any X needed as an operand has a lower index, so its normal form is already available. In 45 precompose with $b\mapsto K(b(R b))$. On a rigid this gives one wrapper around a rigid, and on that class it peels one wrapper and restores it.
* **25.** $Y b=K(X^{[n]}(b b))$. Every state preserves arbitrary stacks of unused binders over rigid terms, since a square either peels or attaches a rigid operand. The size estimate uses the coefficient rule above.
* **71.** Put $T b c=X(b(K c))$. Induction gives $(T^{[r]}b)c=X^{[r]}(b(K^r c))$. Thus $(X_{i+1}^{[s]}b)c=X_i^{[ns]}(b(K^{ns} c))$. To read $X_n$ open b and c fresh, and repeat with a further fresh operand at each lower index. The starting argument remains rigid, the exponent grows to at most $n^n$, and the bottom operator is q.

## The last operand can completely change the type

* **11, 90, 286, 297, 304, 334.** For $Y b=K(b X)$ or $K^2(b X)$, reading on a rigid requires only the stored X. Applying Y again to its output leaves that output fixed in the one-wrapper case, since supplying X peels a wrapper and the new binder replaces it. Use just one call in 304. On M the result wraps $M X$, read by this action on a variable. The seed X is q, M or Z, with their powers directly readable. An outer M preserves a constant, an extra operand peels one wrapper. In 286 iterate the one-wrapper action on M itself.
* **12, 83.** $Y b=X(b b)$ precomposes with a square. From q on M this squares numerals n times and attaches the answer to q. From Z the first update gives $K I$, which persists under this update and the outer M.
* **13, 93, 299, 311, 317, 321, 323.** Here $Y b=E(b,X)$, where E is $b b X$, $b(b b X)$, $b b(b X)$, $b(b b) X$ or $b b b X$. Each state at positive level sends rigids to rigids by attaching the stored older state. At M each expression produces a composition power of X with a count computed by multiplication and exponentiation on n. Read the resulting power on a fresh variable. An outer M just multiplies its length. **14** instead has $Y b=b X b$ from q. The first state takes M to $q^{[n]}M\,M$, rigid. Each successive state does so too, since $Y M=(X^{[n]} M) M$ and X preserves rigids.
* **85, 305.** $Y b=R(b X)$ from M. In reading $M X_n$, after d steps from a fresh variable the result is $R^d v$ with v rigid, for $0\le d\le n$. Indeed $X_j(R u)=R(X_{j-1}u)$ for positive j, and $X_{j-d} v=R(v X_{j-d-1})$ when $j>d$. Each stored $X_i$ itself reads on a fresh variable. Row 305 returns $R(M X_{n-1})$. The very last call of the power now reaches $X_0 v=M v$ inside the reversals. This too reads directly by repeating a rigid.
* **307, 308.** Here $Y b c=b X c$ or $Y b=b(K(b X))$. On M we get $M X$ (already an abstraction) or $K(M X)$. In the first case successive applications to a fresh q give $\lambda c.q[X]_r c$ after r positive steps with this Y. In the second the intermediate values are rigid. Both read the whole power.

## Erasing and cycling

* **108, 109, 175, 176, 367.** The relevant subterm is $M(K M)v$ or $M Z v$, giving M or I even if v is a self-loop. In 367 first supply the free numeral to the simplified program.
* **170, 184, 279.** $M K D[D]_{n-1}=K D$ and $M K[K]_{n-1}D=K$. But iterating $X\mapsto X K D$ starts at $K^n D$ after one update. On **even** n peel pairs down to $K^2 D$, then to D. On **odd** n we reach $K D$ and the next step gives $D D$. This last case diverges on every sufficiently large odd input and remains divergent thereafter.
* **172, 173, 186.** For 172, $Y=R(X X)$ and $Y Y=(X X)(X X)$. Starting with $K K$ the squares alternate K and $K K$. Row 173 has $Y b=X b X$. The cycle is $K K,K(K(K K)),K(K K)$ and back. In 186, $Y b=X(K b)X$ sends Z to $K Z$, then $K Z$ to $K I$, then $K I$ to $K(K I)$ and back to $K I$.
* **177, 215, 303.** After peeling any initial constants, use $M R R=R^n R$. Further right operands R leave this fixed. An I peels one R. In 303, $I[R]_n=R R$ and the last M gives $M R$.
* **185.** Here $Y=X(K(R X))$ from K. The first three states are $K(K(R K)),K(R K),R K$. From $X=R v$ the next state is $R X$.
* **192, 194, 195, 203, 341.** From $K M$, 192 first gives $K(M K)$ and then $K(K^n K)$. Further operands K inside the update $Y b=X b K$ peel one each. Row 194 alternates $K M$ and $K^2 M$ by $Y b=X(b b)X$. In 195 and 203 the seed $K M$ is fixed by $Y b=X b X b$ and $Y=M(\lambda b.X(b b))$. In 341 after simplification put $P=M M$. The update $Y b=X(b b)(K X)$ raises $K P$ to $K^3 P$ and lowers any height at least two by one.
* **197–199, 201.** Supply n copies of T to $K M$, so the first three states are M, $M T$, $T^{[n]} T$. In 197 and 199, $T b=K(R b)$ or $R(K b)$ respectively. Write $Y_j=T^{[j]}T$. In 197 successive right operands T alternate $Y_n$ and $R Y_{n-1}$. In 199 they send $T v$ to $T(K v)$. In 198, $T b=K(\lambda d.b d)$, so after the third step we have $K^n T$ by β on abstractions. In 201, $T b c=b(K c)$ gives $T^{[n]} b\,c=b(K^n c)$. The third state is $\lambda c d.K^{n-1}c$, and the fourth is $K^n T$. All the remaining operands just peel.
* **207, 217.** In 207 the first two updates from I with $Y b c=X c(K c)$ yield $c(K c)$ and c as bodies. Thereafter one unused binder is added around c per step. In 217, $Y b c=X c K$ from M gives body $c^{[n]}K$, then $K^n K$, fixed.
* **208, 209.** Feed n copies of T to I, where $T b c=c(c b)$ or $c(b c)$. In both cases the result is $T^{[n-1]}T$. Indeed $(T b)T=T(T b)$ or $T(b T)$, giving the induction on the tower. Opening each level on a fresh variable yields just a rigid containing the old level.
* **219.** $Y b=b(p b)$ with $p=X(K X)$ gives $Y(K Y)=Y$. At M the initial p is $K M$. The first state sends a rigid b to $b M$. Thereafter $Y b=b(X b)$ preserves rigidity.
* **242.** See the exact two-step return below.
* **280, 283, 284, 295, 348.** In 280 iterate $X\mapsto X R I$. The first state is $R^n I$ and each further update strips one R. For 283, $Y=X(K R)X$ first gives R, then $R(K R)$, then grows by $Y=R X$. In 284 use the [three-step calculation in 285](285-word-budget.md#two-short-exceptions-outside-the-algebras) for $Y=X(\lambda b.b K)X$ giving a cycle on K and $\lambda b.b K$. In 295 the first square of $K R$ is R and $R R$ is fixed under squaring. Its action on M gives $M R$. For 348 use the [exact full-size formula](289-period-three.md#independent-finite-check).
* **88, 333.** Set $J b=b K$. Then $M J J=J[K]_n=K[K]_n$. The states K, $K K$, $K J$, J are closed under right application of J, with cycle $K,K J,J,K K$. The last M in 333 is direct. In 88 the outer M gives an n-fold power. On a fresh variable, K adds wrappers, $K K$ and $K J$ are constants, and J appends copies of K.
* **340, 358.** In 340 use the reduct, $Y b=X(K b)(b X)$ from $K M$. The first two maps are $M(b X_0)$ and $b^{[n+1]} X_1$. From then on $X(K b)=b$, so $Y b=b(b X)$ and the outer power reads on a rigid. In 358 write $T m=m(m(K K)m)$. Then $T(K K)=K$, $T T=T(K T)=T$, and $T M=M K$.

## When the loop needs its first argument

Use the elementary law that a weak-head diverger remains one on any extra arguments. A compulsory return after positive head work, possibly with added arguments, excludes a finite head computation. Where reductions in operands intervene, use the standard head-cost argument of [517](517-demand.md). Forward β reduction cannot increase the number of head contractions needed to reach a lambda. A head contraction itself decreases it strictly.

* **121.** Put $T a=a I(K a)$ and $P=T^{[n]}$. The simplified score term is $P P$. On multiples of three $P I=I$ by the cycle $I,K I,K^2 I$. Thus $T P=P I(K P)=K P$ and $T(K P)=P(K^2 P)=T^{[n-1]}P$. Since T demands its operand, this forces another $T(K P)$ after positive head work. Hence infinitely many failures.
* **191.** $Y b=b(U b)$, $U=X X$, from $K M$. The first state is $T b=b(M b)$. Write $P_r=T^{[r]}$. Then $T T=T^{[n]}P_{n^2}$ and $T P_r=T^{[r]}P_{nr}$. Every T demands its operand, giving an infinite path. Once U diverges at head, $Y Y=Y(U Y)$ demands it. The next output body fails on a fresh variable.
* **193, 196.** The first states from $K M$ are $T b=M(b b)$ and $T b=M b b$. In 193 the square W satisfies $W=M W$. On any operand this forces the same call with an operand. In 196 the square gives $T^{[n]}T$, forcing itself because T demands its operand. Thus the next map on **any** b fails at head by $Y b=U(b b)$ or $U b b$, and each later one inherits that property.
* **218.** $Y b=b(U(K b))$ from M first gives $T b=b(K b)$. Its square reduces to T. Hence the second map is D and its square diverges. If U diverges at head, $Y Y=Y(U(K Y))$ demands it, and $Y b$ fails under a fresh b.
* **222, 241.** [122](122-guard.md) proves the third map in 222 diverges on **any** operand, and each higher map inherits this. Open on a variable. The [weighted gap proof](291-swap.md) handles 241 directly for every $n\ge4$.
* **223.** $Y b=p(b b)$, $p=X(K X)$. The first two states from M are $K M$ and $T b=M(b b)$. The third is $S b=T^{[n]}(b b)$. Thus $W=S S=T^{[n]}W$ and $T W=M(W W)$. With one trailing operand, each outer T demands its input with at least one operand, giving an infinite path from W on any operand. Now $S(K S)=T^{[n]}S$ has the same property since $T S=M W$. The next map diverges on any operand and the property persists.
* **224.** $Y b=U b(K b)$. Put $P=n^n$. The first map $T b=b^{[P]}(K b)$ is strict and $T(K b)=b$. Thus $T T=T^{[P-1]}T$ forces itself. Later squares demand the previous square.
* **236, 255, 270, 272, 278.** Put $B b=K(b b)$ and $C b=K(b(b b))$. Both fix every constant function by β, so their positive powers are themselves. Row 236 applies successive C operands to M, reaching C then $C C=K(C(C C))=_\beta K(C C)$. Its self-containing body prevents a finite normal form and the state persists. In all four other rows the first state is B and the second $B B=K(B B)$, also persistent. In 255 check the changing operand explicitly. At M it is $\lambda b.M(K(b b))=B$, and at B it is $\lambda b.B(K(b b))=B$.
* **357.** $T m=m(\lambda a.m(m(K a)))$. After a head step $T T=T(\lambda a.T(T(K a)))$. Since $T(K a)=a$, the argument reduces to $\lambda a.T a$ and then to T by β inside the binder. This returns the original term after a head contraction, also with the input waiting.

## The higher bounds

These arguments establish normalization with size eventually **below $A(A(n))$**, for $A(n)=F_n(n)$ as in [681](681-ladder.md).

**10.** This is the [29-bit I](653-exchange.md) with one unused outer binder added to its closed answer. Add two bits.

**300, 312, 319, 326, 327, 338, 342, 350, 352, 353, 354, 355.** These programs deserve attention because the free input becomes the number of levels of an arithmetic hierarchy. In the following table X starts at M unless specified. The left column names the exact rows after the forward β reductions in the ledger. A displayed b is the **current argument**, which may differ from M.

| Rows | $Y b$ | How the result is used |
|---|---|---|
| 300 | $b X b$ | Seed Z. The first map acts as identity on positive numerals, since $Z^{[x]}C_x=I$. Read $X_n M$. |
| 312, 319, 326, 327 | $b(b X b),\ b X(b b),\ b b X b,\ b X b b$ | $X_n M$ |
| 338 | $b(b X b b)$ | $M(X_n M)$ |
| 342 | $b X b(b b)$ | $X_n(M M)$ |
| 350 | $b(b X b)b$ | $M X_n M$ |
| 352 | $b X(b b)b$ | Seed $M M$, read $X_n M$ |
| 353 | $b(b X)b b$ | $X_{n^2} M$ |
| 354 | $b b X b b$ | $X_{n^n} M$ |
| 355 | $b X b b b$ | $X_n M M$ |

On $b=C_x$ of index at least two, a numeral applied to X composes X that many times. Another numeral on that composition multiplies the count. Applied to a numeral, a composition returns a numeral by the old-map induction. Two numerals exponentiate. These rules read every entry in the table, proving that each update is a numerical map. The preliminary Z case is separate. There is no implicit supposition that the final result normalizes on opening an arbitrary operator.

More quantitatively, suppose the previous index map has bound $F_j(y)$ at arguments $y\ge n$, with $j\ge5$. All numerical seeds here act by at most $F_5$ on this range. All intermediate numerical arguments remain at least n. A fixed number of multiplications and exponentiations on the current maximum costs a fixed number of successor rows. A counted loop using a previous row bound and count at most the current bound costs one more successor row starting from that bound. Composing a fixed number of bounds takes only a further fixed number of rows by monotonicity. Thus a common constant c suffices to cover each update by row $j+c$, uniformly in j. Including the final actions and printing the numeral, the last row is at most $c'(1+n^n)$ for fixed $c'$. This is below $A(n)$ eventually, as is the starting input. This proves the claimed comparison. The proof does not give a primitive recursive bound on the resulting values.

**231, 235.** Use the marked words of [657](657-readout.md). In 235 [290](290-shift.md) constructs each new instruction at height at most two above the old one by composing with an appender. This works for the entire state. There are n updates, so the [fixed-height cost estimate](673-seeds.md) puts full readout below $A(p(n))$ for some polynomial p.

In 231 put $T_X b=R(b X)$ and $Y=X T_X$, from M. Then $X_1 b=R(M^{[n-1]}(b M))$ by $T_M(R u)=R(M u)$. Therefore $X_1 M$ is R of a numeral of primitive recursive index, and $X_2=R(M^{[n-1]}(X_1 M))$. The latter payload is an appender with a primitive recursive number of numerical entries, since a numeral repeats an appender's list. From here on $X=R v$ implies $Y=R(v X)$. Hereditary words are closed under application and every R adds at most one height. Apply [675](675-path.md) or the fixed-height estimate with this primitive recursive initial size and a linear height bound.

**230, 239.** These two give the stronger primitive recursive conclusion. Use [the padding and triple calculations](287-append.md#the-other-short-reductions). For 230 the stored $U=M T_M$ with $T_M b=K^2(b M)$ reads as $\lambda y.K^{n+1}(y M)$. On a rigid, iterating U just adds $n+1$ wrappers after consuming one on every subsequent step. This reads the payload $M U$ of the surviving constant stack. For 239 each complete block uses counted numerical arithmetic as there. The two intermediate shapes $a b[V]_p$ and $b V U[V]_{p-1}$ under their binders read directly from the numeral V of index p and the first intermediate U.

## Verification boundary

Run `python3 -B race681.py 5` and `python3 -B -m unittest test_size678`. The driver checks the source keys and disjointness of the hand rows. The tests independently reduce small examples and check selected algebraic identities. These are handwritten inductions, not machine-checked proof objects. The [remaining questions](../results/size678/rivals.csv) are separate. A missing comparison gives no lower bound.

## A return missed by the odd residue search

In **242** put $T_A b c=b A c$ and $Y=X T_X$ from M. The finite evaluator found a primitive recursive bound on evens. The key to getting the odd answers too is to keep the **last binder**. Starting anywhere at $V=C_p$, $p\ge2$, the next state is exactly
$$
 U=V T_V=\lambda b c.b[V]_p c.
$$
This follows by induction on p applications of $T_V$ with the payload V fixed. Hence
$$
 U T_U=\lambda c.T_U[V]_p c
       =_\beta \lambda c.(V U)V[V]_{p-2} c .
$$
Each U action on an abstraction appends p copies of V and leaves a final binder. Starting at V every intermediate application to V is a numeral, so its expansion under that binder is β-equal to itself. Thus $(V U)V=U^{[p]}V=V[V]_{p^2}$ and the new state is $V[V]_{p^2+p-2}$. This is a numeral whose index is computed by $p^2+p-2$ iterations of $x\mapsto p^x$ from p. Iterate the two-step arithmetic update $\lfloor n/2\rfloor$ times. For odd n print U with its actual p copies and its extra binder. All copying is primitive recursive. Bare b in the displayed U never licenses an η contraction.
