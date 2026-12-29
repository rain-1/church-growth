# 440. The last application and the first nested case

**$A_1$ normalizes.** This is the first nontrivial member of the sequence leading to the 49-bit wrapper 136. Two results make the proof work. First, the final application accepts arguments outside the family used during iteration. Second, the condition for using a block can itself serve as the type passed between two runs of boxes. This gives another proof of the odd split of [431](431-combs.md) without tracing each scan.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for existence of a full β-normal form without η. [427](427-composition.md) proves weak-head termination. The full answer **remains open**. The target is $A_{16,777,216}$.

## Two different ways to nest

Use [439](439-reset.md), with even $m\ge4$, $K=2^m$, $D(g)=B g$ and $C(v)x=v(D^m x)$. In the following equations, composition is ordinary right-to-left composition.

$$
\begin{aligned}
 X(v)&=C(D(C(v))),\\
 T(v)&=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))),\\
 p(v)&=D^{m+1}(Y(v)).
\end{aligned}
$$

Let $U=(D B)^{[m/2]}$ as a composition, $Z=B^{[m+1]}\circ U\circ B\circ U$ and $P=Z\circ Z$. Then $P v=p(v)$ by direct reduction, using $C(v)=U v$. For any rigid N define

$$
 \begin{aligned}
 G_N(v)&=N\circ(D(Y(v)))^{[K]},\\
 A_N(v)&=p(v)\circ (D^{m-1}(N\circ P))^{[2]} .
 \end{aligned}
$$

The G operation places a rigid head in front of a repetition. The A operation places a repetition after the boxed block. In [431](431-combs.md) the program requires $A_0$ rigid and $A_{j+1}=A_N(A_j)$. Each occurrence of N may have its own normalizable operands.

Recall that V is the union of the endomorphism sets of all carriers between the rigids R and the normalizers H. Write $\operatorname{Good}(v)$ for $C(v)\in V\to R$. The theorem is

$$
 \operatorname{Good}(v)\ \Longrightarrow\
 \operatorname{Good}(G_N(v))\quad\text{and}\quad A_N(v)\in H .
$$

Since every rigid is Good, one may take **any finite number of G steps**, followed by p or one A step. In particular $A_1$ normalizes uniformly in the initial rigid and in N.

## Spend the final application differently

Fix a Good parameter v. Suppress it in X, T and Y. Write $Q(s)=s\to L$, $F(s)=s\to R$, and $J(s)=F^{m-2}(s)$. Define

$$
 S_* = V\to L,\qquad S_+ = Q(J(S_*\to S_O)).
$$

Since $U_O\subseteq V$, $S_*\subseteq S_O$. Also $S_+\subseteq S_O$ by the same arrow comparison used for nonempty lists. Both are legal targets of X by the reset lemma. For $S_*$ this uses $L\subseteq V$ and for $S_+$ it uses that J ends in an arrow into R.

Let $x_i=Y^{[i]}z$ for any rigid z. The last application has a stronger conclusion than mere normalization,

$$
 x_{2K}\in E(S_*)\to H .
$$

Indeed if y preserves $S_*$, then $T y$ preserves $S_+$ by the first transport calculation in 439 with $S_*$ replacing $S_b$. In the second calculation choose the already proved batch for $x_{2K-1}$, with input $(O,r)$ and output $(e,w)$. The three successive operations on an operand of the result use

$$
 J(S_+\to S_r)\ \longrightarrow\ J(S_+\to S_r)\
 \longrightarrow\ J(S_O\to S_r)\ \longrightarrow\ J(S_e\to S_w).
$$

They are the lifted powers of $T y$, X and $x_{2K-1}$, respectively. This types $x_{2K} y$ in $S_{w::e}\to Q(J(S_+\to S_r))$. This carrier suffices for normalization. We never need to put it back into the list order.

## The guard

Let $t\in V$. To prove $G_N(v)(D^m t)$ rigid it suffices to normalize

$$
 u=(D(Y))^{[K]}(D^m t).
$$

Test u on a fresh rigid z and the result on a fresh rigid q. By precomposition,

$$
 u\,z\,q=(D^m t)\,(Y^{[2K]}z)\,q
 = x_{2K}\big((D^{m-1}t)^{[2]}q\big).
$$

It suffices to prove $y=(D^{m-1}t)^{[2]}q$ preserves $S_*$. For $w\in S_*$,

$$
 y w=q((D^{m-2}t)^{[4]} w).
$$

Test the operand of q on a fresh rigid a. The result is $w((D^{m-3}t)^{[8]}a)$. The argument of w belongs to V. To see it, choose any carrier s preserved by $D^{m-4}t$, which exists by repeated lifting from $t\in V$. For $b\in s$,

$$
 ((D^{m-3}t)^{[8]}a)b=a((D^{m-4}t)^{[16]} b)\in R\subseteq s .
$$

So w returns L, the operand of q normalizes, and $y w\in R\subseteq S_*$. The final-application lemma finishes the proof. Notice that q, z and a are only used as rigid probes. No restriction on their existing normalizable arguments was needed.

## One type between two odd lifts

Put $I=\{v\in H\mid\operatorname{Good}(v)\}$. This is a carrier since all rigids are Good. With $g=N\circ P$ and $b=D^2(Y(v))$, the two maps we need are

$$
 g^{[K]}\colon I\to R,\qquad b^{[K/2]}\colon R\to I .
$$

For the first, $P v=p(v)$ normalizes for every member of I by 439. N returns a rigid, which belongs to I again.

For the second, take a rigid n and $u=b^{[K/2]}n$. For every t,

$$
 u t=n((D(Y(v)))^{[K]}t).
$$

Thus the guard argument proves Good for u directly, since it used only this application equation. To see that u normalizes, test it on a fresh t. Its operand on a fresh z gives $t(Y(v)^{[2K]}z)$, normalizable by 439. This proves membership in I. We used no η conversion to identify u with a composition.

Now lift both maps through $m-1$ boxes. This reverses each direction. The right-hand factor in $A_N(v)$ sends $F^{m-1}(R)$ to $F^{m-1}(I)$ since $2\cdot 2^{m-1}=K$. The left-hand factor is $D^{m-1}(b)=p(v)$ and sends $F^{m-1}(I)$ back to $F^{m-1}(R)$ since $2^{m-1}=K/2$. Composition proves that $A_N(v)$ preserves $F^{m-1}(R)$. In particular it normalizes. It can even be iterated arbitrarily many times by **ordinary composition** on this carrier.

## Exactly where this stops

$A_2$ needs $A_N(A_1)$, a substitution of $A_1$ inside the next Y. Knowing that $A_1$ preserves a carrier gives no such substitution principle. In fact **$A_N(v)$ cannot be Good**. For every t, $A_N(v)(D^m t)$ reduces at its head to an application $D(g)u$, with $g=D^m(Y(v))$. This exposes a lambda. Any full normal form retains that lambda and therefore cannot be rigid. The condition for the guard proof is genuinely false here.

There is a stronger obstruction. Write $f=C(A_N(v))$, $g=N\circ P$ and $Y=Y(v)$. Two precompositions give

$$
 f\,t\,z=(D^m t)\big((D^{m-2}g)^{[4]}((D^m Y)^{[2]}z)\big).
$$

The right side again exposes a lambda. Even $f(f y)z$ cannot be rigid, however carefully we choose y and z. Substituting this into the X equation of 439 shows that $X(A_N(v))\,x\,y$ cannot belong to $L=A\to R$ for **any** x and y. Testing on one fresh z in A is enough to rule it out.

This makes the next target quite concrete. Keep the finite-tree comparison and the proof by transport, but change the result type L in $S_s=U_s\to L$. It must admit the extra lambda above. Merely looking for longer schedules with the present L cannot prove the required reset. This obstruction is a statement about the types, with no implication of divergence.

## What Lean checked

[ForestReset](../Church/ForestReset.lean) proves the schedule. [ForestSem](../Church/ForestSem.lean) proves the transport, final application, guard and boxed conclusions. [ForestAlgebra](../Church/ForestAlgebra.lean) constructs both fixed points, supplies the carrier interpretation, derives the block equations and proves the bridge for the exact word P.

The final theorems quantify over an algebra with application, composition, B and two predicates. Its assumptions are the two evaluation equations for composition and B, inclusion of rigids in normalizers, closure of rigids under application to normalizers and the fresh-argument test. Open terms modulo β-conversion satisfy these assumptions by the argument of 439. That instantiation and the passage from the literal BLC source to the sequence of [431](431-combs.md) remain handwritten. The Lean proof starts in the abstract algebra. It gives no verdict on the whole BLC term, nor any normal-form size comparison with Melo.

~~~sh
python3 -BO reset49.py
python3 -BO -m unittest test_reset49 test_ladder49 test_semantic
lake build Church.ForestAlgebra
printf '%s\n' 'import Church.ForestAlgebra' 'open Church.ForestReset' \
  '#check Algebra.stepNormal' '#print axioms Algebra.firstStep24' \
  '#print axioms Algebra.guardedChain' '#print axioms Algebra.at24' \
  | lake env lean --stdin
~~~

The source checks include the literal 49 bits, the entrance to the two 24-layer runs, and three successive guard constructions at heights 4, 6 and 8. The general theorems use $m=2h+2$ with the Lean argument named p for h, so 11 gives height 24. The three axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
