# 582. A recursive jump whose cost obeys the Fibonacci recurrence

[Branch search and proof checks](../search582.py) · [The 75-bit tree](575-root.md) · [A different 79-bit jump](578-branch.md)

A hundred repetitions can change the order in which arguments are applied, while keeping the next operator unchanged. This distinction matters for internal selection. Here a small program makes unboundedly many choices between two recursive calls and returns a weak head with **exponentially many leading lambdas**. After those lambdas the very first argument left by the recursion still gets control.

~~~text
P n     = n G n n
G g x   = x (g (x S K)) (g (λa.a x))
L x     = x S K              D x a = a x
S x y z = x z (y z)          K x y = x

0001010110000001011001110010110000000010111101001110100000110011100001101101010
~~~

Use the literal 79-bit source with a free Church input $N=C_n=\lambda f x.f^{[n]}x$. Use call by name for weak heads and full normal order for normalization. All equations use β alone. A leading lambda count k followed by divergence means that after exposing those binders the open body has **no weak head**.

| Input | Result |
|---|---|
| 0, 1 | Identity I |
| 2 | $\lambda a.a\,(D N)\,(D N)\,(D N)\,(D N)$, with the abbreviations normalized |
| 12 | 1,515 leading lambdas followed by divergence |
| Multiples of six from 18 | Exactly $b(n)$ leading lambdas followed by divergence |
| All other inputs | No weak head |

For $H_6=13,H_7=31,H_{i+2}=H_i+H_{i+1}$, the exact count is
$$
b(n)=
\begin{cases}
3(H_{n+1}-1)-n/2+4 & n\equiv0\pmod{12},\\
5(H_{n+1}-1)-n/2+3 & n\equiv6\pmod{12}.
\end{cases}
$$
This gives 45,464 at 18, 489,598 at 24 and 14,642,778 at 30. Only inputs zero through two fully normalize.

## Finding the branch

Keep the two recursive calls $g(Lx),g(Dx)$, optionally add one free x, and try every order and bracketing. This gives two 75-bit and twelve 79-bit terms. During head computation mark each recursive call by its path of L and D edges, and score the largest number of changes of letter on any demanded path. The probe contracts elementary S, K, I, D and numeral calls and recursive expansions with a 10,000-step budget. It folds $L^2N$ to I for $n\ge7$.

At inputs 20, 32 and 44 our branch reached 7, 11 and 15 changes. The other thirteen reached at most four on each run. These are **bounded observations**. They suggested looking for a periodic descent law. The proof below uses no assumption about what happens after a timeout.

## The first choice

Write
$$
T_0(x)=N x,\qquad T_{h+1}(x)=x\,T_h(Lx)\,T_h(Dx).
$$
Induction on h gives $P N=T_n(N)$. Put $v=L N$. For any a,b let $F_0(a,b)=a,F_1(a,b)=b,F_{i+2}=F_i F_{i+1}$. The S rule gives $v\,a\,b=F_n(a,b)$. From $F_7(S,K)=F_8(S,K)=I$ we get $L^2N=I$ when $n\ge7$.

The outer N applies $T_{n-1}(v)$ to a single remaining argument. Thus the head starts with
$$
F_n(T_{n-2}(I),T_{n-2}(D v)).
$$
The first operand wins for even n, the second for odd n, with $\lfloor n/2\rfloor$ further arguments from unwinding this recurrence.

For all $n\ge9$ we can exclude the second operand $T_{n-2}(D v)$ **even for an arbitrary leaf operator** in place of N. The earlier calculation in this paragraph interchanged v and x in $L(D v)$. The corrected reduction and certificates below give the same root classification.

Set $p=L(D v)=S v K$, so $p x=v x(K x)$ and $L p=v S(K S)K$. Then $T_{n-2}(D v)$ demands $T_{n-3}(p)$. With $X=T_{n-4}(L p)$ that tree begins
$$
p X = v X(K X)=F_n(X,K X).
$$
Already $F_2=X(K X)$ and $F_3=X$ up to β. Every subsequent term therefore demands X. Since $n-4>0$, X in turn demands its seed $L p$.

Put $q_i=F_i(S,K S)$, so $L p=q_n K$. The [flow prover](562-front.md) excludes $q_9 K$, $q_{10} K$, $q_{11}$ and $q_{12}$ at depth one, in 623, 2,121, 2,152 and 2,121 queue events. The replay normalizes $q_5$ and $q_6$ before building the last six terms. Nonexistence of a weak head for $q_{11}$ and $q_{12}$ propagates by the recurrence. This proves divergence of the second operand, hence of the whole root at odd inputs from nine. Inputs zero through eight are checked directly by normalization or flow.

## A descent that uses both directions

Put $Z=C_0$, $M x y=x y x$. The cycle of L is $I,Z,K,S,M,I$. Since $L(D Z)=K$, the following is an open reduction for $h\ge6$.
$$
\begin{aligned}
T_h(I)
 &= T_{h-2}(D Z)\ T_{h-1}(D I)\\
 &= T_{h-4}(S)\ Z\ T_{h-3}(D^2 Z)\ T_{h-1}(D I)\\
 &= T_{h-6}(I)\ T_{h-6}(D M)\ T_{h-6}(I)\ Z\\
 &\quad (T_{h-5}(D S)\ Z)\ T_{h-3}(D^2 Z)\ T_{h-1}(D I).
\end{aligned}
$$
The demanded path repeats **LDLLLL**. Every six levels add exactly six arguments.

For even $n\ge8$, the final height is 0, 2 or 4. We need some short identities. Set
~~~text
C = λx y.x y          W x = x(K x)           A x = x(K x)x
d = D I               B f x y = f(x y)
~~~
We have $L d=W$, $L W=L B=B$, $L(D M)=A$, $L A=C$, $L(D C)=W$. For $z=I,C$,
$$
T_1(D z)= N W z\ (N(D^2 z))=N(D^2 z).
$$
Indeed W alternates z and $K z$ for these choices and even n restores z. For $z=C$, the remaining $C(N(D^2 z))$ reduces to $N(D^2 z)$ up to β conversion because $N(D^2 z)$ already reduces to an abstraction. Hence $T_2(z)=T_1(Z)T_1(D z)$ reduces to $N(D^2 z)$ followed by n copies of Z. This is I because $Z(D z)^n=D z$, $(D z) Z=I$ and the remaining $n-2$ copies of Z cancel in pairs. Here and below $x\,u^k$ means k trailing copies of u.

At height zero, $T_0(I)=I$, so the next two operands give $N(D M) I$. This reaches the loop $M M M$. At height two, $T_2(I)=I$ leaves $T_2(D M)=T_1(A) M T_1(D^2 M)$. Here $T_1(A)=A(N C)(N(D A))=N(D A)$ since $N C=C$ and $A C=C$. This gives M applied to n copies of A, forcing the loop $A A\to A(K A) A\to^* A(K A) A$.

## The first operand waiting at height four

For $n\equiv0\bmod6$ from twelve, the descent stops at $T_4(I)$ with $e=3n/2-5$ outside arguments. These comprise $n-6$ from the descent, $n/2$ from the first Fibonacci expansion and one from the outer iteration. The first is $T_4(D M)$. We show this first operand diverges.

Since $T_2(C)=I$, $T_3(A)=A I T_2(D A)=T_2(D A)$. Therefore $T_4(D M)$ demands $T_1(f)$ with $f=L(D A)$, $f x=x(K x)x(K x)$. Put $y=L f$, so $y x=S(W x)$. Now $T_1(f)$ demands $f R$ for $R=N y$. Let $t=K R$ and $t_i=y^{[i]}t$. Unrolling $y g u v=g(K g)v(u v)$ gives
$$
t_i u v=R v\ t_1\ t_2\ \cdots\ t_{i-1}\ (u v).
$$
Initially $f R=t_n R t$. Hence the next head is $R t=t_n$ followed by $t_1,t_2$. Every subsequent pass begins $R t_2=t_{n+2}$ with the same two arguments. This is an infinite head computation.

## The large operator

At height four the expansion is
$$
T_4(I)=N S Z\ V\ U=F_{n+1}(V,U),\qquad V=T_1(D^2 Z),\quad U=T_3(d).
$$
The last equality uses $S^{[n]} Z\,V\,U=Z\,F_n(V,U)\,F_{n+1}(V,U)$. We get $V=D Z$ since $L(D^2 Z)$ sends $D Z$ to $K(D Z)$ and fixes this value.

To compute U write $X=S(D d)$ and $Y a=a d X$. The following three identities explain its shape.

* $T_1(D W)=D W$. The left operation $L(D W)$ fixes W. The resulting term $W(N(D^2 W))$ gives a left-associated string of $2n-1$ copies of $D W$. These alternate $D W,W$.
* $T_2(D d)=X$. Put $p=L(D d)$, so $p x=x I(K x)$ and $L p=K S$. Then $T_1(p)=p(K S)(N(D p))=K S$. Also $L(D^2 d)$ sends $D d$ to $K(D d)$ and fixes this last value, giving $T_1(D^2 d)=D d$. The claim follows.
* Write $B_i$ for i left-associated copies of B. With $J=T_1(B)=B(N B)(N(D B))$ we have $J(K J)=N B(J B^{n-1})$ and $J B^{n-1}=N B B_{n+1} B^{n-2}$ by expansion.

Hence $U=J(K J)(D W) I X$. Use $(N B f)a_1\cdots a_{n+1}=f(a_1\cdots a_{n+1})$ twice, with $(D W)I X=Y$. The result is
$$
U a_1\cdots a_n=B_{n+1}\big(B_{n-2}(Y a_1\cdots a_{n-2})a_{n-1}a_n\big).
$$
This formula can also be reduced under the binders since the B iterations supply them. Direct reduction gives $B_6=B_{10}$, hence period four. The complete rule consumes m arguments and returns
$$
a_1\ d\ X\ a_2\cdots a_{n-2}
$$
followed by the repacked final operands below. Letters p through v denote those operands in order.

| n mod 4 | m | Repacked suffix | Loss relative to Y |
|---|---:|---|---:|
| 0 | $n+5$ | $(p q),(r s),t,(u v)$ | 3 |
| 2 | $n+4$ | $((p q)r)((s t)u)$ as one argument | 5 |

In particular the first $n-2$ slots are unaffected by the repacking. The first m binders exist since after the first n the displayed $B_{n+1}$ has five or four remaining binders. This fact matters for a short stack.

## A short computation can measure a long one

Temporarily use Y in place of U. Run the recurrence on $F_0=D Z,F_1=Y$, keeping the stack empty initially and stopping at I with no arguments. The [checker](../search582.py) finds

| Start | Result | Y calls | Peak stack before a Y call | Last two such depths |
|---|---|---:|---:|---|
| $F_6$ | I | 13 | 6 | 3, 5 |
| $F_7$ | I | 31 | 8 | 4, 6 |

This tiny calculation uses $X a b=b d(a b)$ and $d a=a I$. It never reads an external argument. Thus for $i\ge6$ the trace for $F_{i+2}=F_i F_{i+1}$ runs the first trace one stack slot higher, then the second at its usual height. It returns I. The number of calls is exactly $H_{i+2}$. The internal stack at each Y call for $F_{n+1}$ is at most $8+(n-6)/2$ for even n by the same recurrence. Its last two depths are 4,6.

For $n\ge18$ this peak is at most $n-2$. Restore U. Every saturated U therefore executes the very same internal step, repacking only the **external** suffix. Each such step removes $\ell=3$ or 5 external slots. If $s_i$ is the internal depth at the i-th call, numbered from zero, the initial outside length needed for that step is $m+\ell i-s_i$. The maximum is the last step. Its depth is 6, the preceding depth is 4, and earlier depths are at least one with a gap of at least two calls.

Consequently $m+\ell(H_{n+1}-1)-6$ outside slots are necessary and sufficient. The excess over e is exactly $b(n)$. Supply that many fresh variables under the leading binders. The final I hands control to the repacked outside stack. All repacking is by application in the original order, so its leftmost head is still the divergent $T_4(D M)$. With one fewer variable the final U is short by one, proving the exact count.

At twelve the peak bound is too loose. Run the real U rule directly on $F_{13}$ with the 13 outside arguments marked. With 1,514 extra variables a U call is short by one. With 1,515 the first outside marker becomes the head with ten arguments. The first operand proof applies again.

## Replay and implications

Run **python3 -B search582.py**. The finite reductions, flow certificates and marked-stack calculations accompany handwritten inductions. The search makes no exclusion claim for other bracketings. The repeated internal choice here is periodic, and its exponential control cost preserves the first external operand. A selector for arbitrary programs will need richer information than the length of this repeated route.
