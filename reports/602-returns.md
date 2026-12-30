# 602. A fast computation hiding behind one unused binder

Nine 36-bit programs in the [unrestricted queue](../results/round597/open.csv) illustrate three reasons an enormous computation can still have a small numerical record. Its result can be hidden under a binder, it can return an operator on a fresh variable, or the successful numerical calculation itself can start an infinite reduction. Every record here is eventually below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md).

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration. Use full normal-order β reduction including under binders, without η. Only a literal $C_j$ earns j. Keep the highest j through cutoff N, initially $-1$. Write $D x=x x$, $K x y=x$, $Z=K M$, $V a b=b a b$, $B a b=b(a b)$. The table abbreviates the exact [source bodies](../returns602.py) under the input binder. A miss means exclusion of a numeral. The tail starts at six for a common cutoff.

| Rank | Body | Tail conclusion |
|---:|---|---|
| 7198000 | $D(\lambda a.a M(V a))$ | No full normal form |
| 8230710 | $M(\lambda a b.a a b b)(K Z)$ | No full normal form |
| 8556117 | $M(\lambda a.a(\lambda b c.a c b))Z$ | No full normal form |
| 8557637 | $M(\lambda a.a a(B a))Z$ | Normalizing miss |
| 8557650 | $M(\lambda a.a a(V a))Z$ | Normalizing miss |
| 8605027 | $M(\lambda a.a(V a))M Z$ | Z |
| 9361640 | $M(\lambda a b c.M a c b)M$ | Miss |
| 9394174 | $M(\lambda a.a B M)M$ | Weak-head divergence |
| 9680782 | $M(\lambda a.a(K(B a)))M M$ | $C_{n^{n^n}}$ |

## A variable that receives a whole function

For **9361640** set $X_0=M$ and $X_{i+1}b c=X_i^{[n]}c\,b$. Put $q=n^n$. Then

$$X_1 b c=c^{[q]}b,\qquad X_2 b c=b^{[q]}(X_1^{[n-1]}c).$$

Call a term good for a variable f if on every argument it reduces to a nonempty unary chain of f's ending in an abstraction. The second formula says $X_2 f$ is good and $X_2$ preserves goodness. The crucial identity is

$$X_{i+2} b c=X_i(X_i^{[n-1]} b)(X_{i+1}^{[n-1]} c).$$

Thus every positive even level both turns f into a good term and preserves goodness. Testing the result on fresh f and x, an even level gives that chain ending in a lambda. At odd levels above one, $X_{i+1} f x=X_i^{[n]}x\, f$ instead gives a nonempty chain headed by x. Neither can reduce to $f^{[k]}x$ for any k. This needs no assumption about normalization inside the final abstraction.

## Two self-squares and a constant probe

For **8557637** the first step yields $M(B Z)$, the appender $\lambda b.b\,M\cdots M$ with n copies. Consider the property of sending **every map from positive numerals to positive numerals** to a positive numeral. The appender has it. So does $B A$ if A has it, since $B A h=h(A h)$. Because every positive numeral is itself such a map, A also maps positive numerals to positive numerals. Thus $A A$ gives a numeral and the next step gives a positive composition power of $B A$. It has the same property. On a fresh variable each constructor and each positive power leaves a neutral term with normalizing children. The power itself has just one leading binder. This proves normalization and a miss throughout.

For **8557650** use the [height comparison in note 238](238-columns.md#now-let-the-operand-repeat). Starting at Z and building arbitrary positive powers of $V A$ over the previous A gives $A A=M$ at every height. Each new value is $(V A)^{[n]}$. It again normalizes with only one initial binder.

In **8605027** the initial M fixes Z and $V A$ fixes Z whenever A does, since $(V A) Z=M Z=Z$. If A belongs to the [right-base class](116-right.md), $A(V A)$ is a positive power of $V A$. Hence every state fixes Z. The same proof allows arbitrary products of pure numeral clocks and a separate pure numeral seed. Here pure means built solely by applying copies of M.

## When numeral production starts a loop

For **7198000** put $F a=a M(V a)$ and $A=V M$. For any X mapping positive numerals to positive numerals, $V X$ has the same property by iteration. Also $F X$ is a positive power of $V X$. But

$$(V X)F=F X F=(X M)(V X) F$$

contains another $(V X) F$ after expanding the positive numeral. The source $F F=A^{[n^n]}(V F)$ contains $A(V F)=(V F)M(V F)=F^{[n]}M(V F)$. Put $Y=F^{[n-1]}M$. Expanding $F Y$ exposes $(V Y)(V F)=(V F)Y(V F)=Y F Y(V F)$. Since $n\ge2$, Y is a positive power of $V X$ for a numerical map X. Thus we reach the loop. All binders in these terms use their arguments. The [nonerasing lemma](224-relay.md#why-an-eager-execution-can-refute-full-normalization) converts the infinite subreduction into failure of full normalization.

For **8230710** start at $K Z$ with update $X' b=X X b b$. The first update gives M and the second gives $J b=b^{[q]}b$. The third contains $J J$, which regenerates itself inside $J^{[q]}J$. The erasing seed has already disappeared. All further updates retain this infinite subreduction in nonerasing syntax.

For **8556117** the first step drops Z to M. The remaining $n-1$ steps include the fourth application of the [swap in note 291](291-swap.md). That subterm has an infinite reduction for $n\ge4$. Again the initial eraser has disappeared, and all later terms are nonerasing.

For **9394174** let $X_0=M$, $X_{i+1}=X_i B M$. Put $A=B^{[n]}M$ and $J=B^{[n]}(M B)$. Then

$$X_1=A,\qquad X_2=M^{[n]}A=A^{[q]},\qquad A B=J.$$

Consequently $X_3$ demands $A J=J^{[n]}(M J)$ since A and J demand their arguments. Use the grammar $u::=J\mid B u\mid M u\mid u\,u$. Every application of two members diverges before weak head. On reaching a head with an operand v, the three possibilities are

$$J v=v^{[n]}(B^{[n]}v),\qquad B u v=v(u v),\qquad M u v=u^{[n]}v.$$

Each contracts at the head and restores an application in the grammar. This includes $A J$ after the displayed expansion. Every later step demands the previous one.

## The one surviving numerical law

For **9680782** write $X_{i+1}=X_i(K(B X_i))$, $X_0=M$. A positive numeral fixes a constant function under composition, so $X_1=K(B M)$ and $X_2=B M$. Now $(B Y)(K U)=U$ for arbitrary Y and U. Thus $X_i=B^{[i-1]} M$ for $i\ge2$. The answer is

$$X_n M=M^{[n-1]}(M M)=C_{n^{n^n}}.$$

In general with clock h, seed $C_s$ and probe $C_t$, all at least two, the index is $(t^s)^{t^{h-1}}$. Pure numeral trees for seed, clock factors and probe therefore give a primitive recursive bound. This is the second family checked by the recognizer here.

Run **python3 -B returns602.py** to check all twelve source identities for notes 602–605 against the archive and **python3 -B -m unittest test_returns602** for finite controls. These proofs apply on tails. A fixed finite prefix contributes at most an unknown constant. No timeout, weak-head success or arbitrary large normal form counts as a numerical hit.
